-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVPhysicalCompactBall
import TiltedIsing.Impl.RG.UVCompactSmoothedPairBound
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsUniformExhaustion

/-! # Uniform cutoff convergence of the ordinary Ward restart -/

public section

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

/-- The normalized ordinary UV log converges in every retained coordinate
uniformly on a coupling disc shared by the compact chart family. -/
theorem packet8WardUVWeight_ordinary_coord_tendstoUniformlyOn_compact
    {lo hi d₀ : ℝ} (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ R : ℝ≥0, 0 < R ∧ ∀ (D : AdaptedInfraredCutoffData),
      packet7InitialRadius D / 2 ∈ Icc lo hi → d₀ ≤ (packet7C3Parameters D).discriminant →
      let P := packet7C3Parameters D
      let c := packet7InitialRadius D
      ∀ {L : ℝ}, 0 < L → 1 ≤ (c/2)*L →
        (∀ᶠ N : ℤ in atTop, ∀ g ∈ ball (0 : ℂ) (R : ℝ),
          scalarPart (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) ∧
        ∀ S : Finset (Fin (4*irDim c L)),
          TendstoUniformlyOn (fun (N : ℤ) (g : ℂ) => (basis _).coord S
            (logNormalized (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N)))
            (fun g => (basis _).coord S
              (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L))
            atTop (ball 0 (R : ℝ)) := by
  classical
  obtain ⟨R, hR, H⟩ := packet9UV_physicalRescaledBall_on_compact hlo hd₀ ε hε hsmall
    (packet9UV_compactSmoothedPairBound (Icc lo hi) isCompact_Icc
      (fun _ h => hlo.trans_le h.1) ε hε hsmall)
  refine ⟨R, hR, ?_⟩
  intro D hWidth hDisc P c L hL hSide
  let E := ℂ × (Fin 1 → ℂ)
  let x (g : ℂ) : E := (g, 0)
  let U := ball (0 : ℂ) (R : ℝ)
  have hx (g : ℂ) (hg : g ∈ U) : x g ∈ eball (0 : E) (R : ℝ≥0∞) := by
    apply mem_eball_zero_iff.mpr
    dsimp only [x]
    rw [enorm_eq_nnnorm, ENNReal.coe_lt_coe, Prod.nnnorm_def, nnnorm_zero, max_eq_left zero_le]
    exact NNReal.coe_lt_coe.mp (mem_ball_zero_iff.mp hg)
  obtain ⟨δ, _, B, hVac, hSeries⟩ := H D hWidth hDisc hL hSide
    (fun _ : Fin 1 => (1 : ℤˣ)) (fun _ => (0, 0))
  have hVac' : ∀ᶠ N : ℤ in atTop, ∀ g ∈ U,
      scalarPart (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N) ≠ 0 := by
    filter_upwards [hVac] with N hN g hg
    simpa only [x, smul_zero, gmt20SignedUVWeight_zero] using hN _ (hx g hg)
  refine ⟨hVac', fun S => ?_⟩
  let F N g := (basis _).coord S
    (logNormalized (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N))
  have hRestart (g : ℂ) : (basis _).coord S
      (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L) =
        limUnder atTop (fun N => F N g) := by
    unfold gmt20NativeUVRestart
    rw [map_sum, Finset.sum_eq_single S]
    · simp [F, Module.Basis.coord_apply]
    · intro T _ hTS
      simp [Module.Basis.coord_apply, Ne.symm hTS]
    · simp
  suffices h : ∃ f, TendstoUniformlyOn F f atTop U by
    obtain ⟨f, hf⟩ := h
    exact hf.congr_right fun g hg => ((hRestart g).trans (hf.tendsto_at hg).limUnder_eq).symm
  by_cases hS : S = ∅
  · refine ⟨fun _ => 0, (tendsto_const_nhds.tendstoUniformlyOn_const U).congr ?_⟩
    exact hVac'.mono fun N hN g hg => by
      subst S
      exact (scalarPart_logNormalized (hN g hg)).symm
  obtain ⟨hB, pN, p, hbound, hp, hNseries, _⟩ := hSeries S
  have hlim (n : ℕ) : ‖p n‖₊ ≤ B S n :=
    le_of_tendsto ((continuous_nnnorm.tendsto _).comp (hp n))
      (hbound.mono fun _ h => h n)
  let q (N : ℤ) : FormalMultilinearSeries ℂ E ℂ :=
    if ∀ n, ‖pN N n‖₊ ≤ B S n then pN N else p
  have hq : q =ᶠ[atTop] pN := hbound.mono fun N hN => ite_eq_left hN
  have hqB (N : ℤ) (n : ℕ) : ‖q N n‖₊ ≤ B S n := by
    by_cases h : ∀ j, ‖pN N j‖₊ ≤ B S j
    · simpa only [q, ite_eq_left h] using h n
    · simpa only [q, ite_eq_right h] using hlim n
  have hx_le (g : ℂ) (hg : g ∈ U) : ‖x g‖ ≤ (R : ℝ) := by
    have := mem_eball_zero_iff.mp (hx g hg)
    rw [enorm_eq_nnnorm, ENNReal.coe_lt_coe] at this
    exact_mod_cast this.le
  have hnorm (f : FormalMultilinearSeries ℂ E ℂ) (n : ℕ) (g : ℂ) (hg : g ∈ U) :
      ‖f n (fun _ => x g)‖ ≤ ‖f n‖ * (R : ℝ)^n :=
    (f n).le_opNorm_mul_pow_of_le (pi_norm_le_iff_of_nonneg R.coe_nonneg |>.mpr
      fun _ => hx_le g hg)
  have hConv := Packet3.tendstoUniformlyOn_tsum_of_row_bounds (s := U)
    (F := fun N n g => q N n (fun _ => x g)) (f := fun n g => p n (fun _ => x g))
    (NNReal.summable_coe.mpr hB)
    (fun N n g hg => (hnorm _ _ _ hg).trans (by exact_mod_cast mul_le_mul_of_nonneg_right (hqB N n) (show (0 : ℝ≥0) ≤ R^n from zero_le)))
    (fun n g hg => (hnorm _ _ _ hg).trans (by exact_mod_cast mul_le_mul_of_nonneg_right (hlim n) (show (0 : ℝ≥0) ≤ R^n from zero_le)))
    (fun n => by
      rw [Metric.tendstoUniformlyOn_iff]
      intro η hη
      have hcoef := Metric.tendsto_nhds.mp ((hp n).congr' (hq.mono fun N hN => congrFun hN.symm n))
        (η / ((R : ℝ)^n + 1)) (by positivity)
      filter_upwards [hcoef] with N hN g hg
      rw [dist_eq_norm, norm_sub_rev] at hN
      rw [dist_eq_norm]
      calc
        ‖p n (fun _ => x g) - q N n (fun _ => x g)‖ =
            ‖(p - q N) n (fun _ => x g)‖ := rfl
        _ ≤ ‖(p - q N) n‖ * (R : ℝ)^n := hnorm _ _ _ hg
        _ < η := by
          have hh := (lt_div_iff₀ (by positivity : 0 < (R : ℝ)^n + 1)).mp hN
          change ‖(p - q N) n‖ * ((R : ℝ)^n + 1) < η at hh
          nlinarith only [hh, norm_nonneg ((p - q N) n)])
  refine ⟨_, hConv.congr ?_⟩
  filter_upwards [hq, hNseries] with N hqN hN g hg
  have hs := (hN.hasSum (hx g hg)).tsum_eq
  simpa only [hqN, zero_add, ite_eq_right hS, x, smul_zero, gmt20SignedUVWeight_zero] using hs

end TiltedIsing.Impl.RG.Weak51
