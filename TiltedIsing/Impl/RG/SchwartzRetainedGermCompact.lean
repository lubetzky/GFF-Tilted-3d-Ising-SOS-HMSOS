-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVSchwartzGermCompact
public import TiltedIsing.Impl.RG.TerminalShellAnalyticEventual
public import TiltedIsing.Impl.RG.TracedFourSourceFromUV
import all TiltedIsing.Impl.RG.TracedFourSourceFromUniformUV

/-! # The eventual terminal shell germ for arbitrary Schwartz sources -/

public section

open Filter Set Topology
open scoped SchwartzMap NNReal ENNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters Packet7R1

/-- At the prescribed coupling, the actual retained UV coordinates are
analytic for all calibrated Schwartz lists at every admissible period. -/
theorem packet9UV_schwartz_retainedGerm_on_compact_of_smoothedPairing
    {lo hi d₀ : ℝ} (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hSmooth : Packet9UVCompactSmoothedPairBound (Icc lo hi)
      (fun _ h => hlo.trans_le h.1)) :
    ∃ R : ℝ≥0, 0 < R ∧ ∀ (D : AdaptedInfraredCutoffData),
    packet7InitialRadius D / 2 ∈ Icc lo hi → d₀ ≤ (packet7C3Parameters D).discriminant →
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    ∀ {L : ℝ}, 0 < L → 1 ≤ (c/2)*L →
    ∀ {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (cal : ℤˣ → ℂ)
      (g : ℂ), ‖g‖₊ < R → ∀ S : Finset (Fin (4*irDim c L)),
      AnalyticAt ℂ (fun t => (basis _).coord S
        (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g
          (packet9BareProfileFourier J cal) L t)) 0 := by
  classical
  obtain ⟨R, hR, H⟩ :=
    packet9UV_schwartz_retainedJointGerm_on_compact_of_smoothedPairing hlo hd₀ ε hε hsmall hSmooth
  refine ⟨R, hR, ?_⟩
  intro D hWidth hDisc c P L hL hT m J cal g hg S
  obtain ⟨δ, hδ, hVac, hBall⟩ := H D hWidth hDisc hL hT J cal
  let E := ℂ × (Fin m → ℂ)
  let F := packet9BareProfileFourier J cal
  let x : E := (g, 0)
  let T : (Fin m → ℂ) →L[ℂ] E :=
    (0 : (Fin m → ℂ) →L[ℂ] ℂ).prod ((δ : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _)
  let a (t : Fin m → ℂ) := x + T t
  have ha : AnalyticAt ℂ a 0 := analyticAt_const.add (T.analyticAt 0)
  have ha0 : a 0 = x := by simp [a]
  have hax : a 0 ∈ Metric.eball (0 : E) (R : ℝ≥0∞) := by
    rw [ha0, mem_eball_zero_iff, enorm_eq_nnnorm, ENNReal.coe_lt_coe]
    change ‖(g, (0 : Fin m → ℂ))‖₊ < R
    rwa [Prod.nnnorm_def, nnnorm_zero, max_eq_left zero_le]
  have ha₁ (t : Fin m → ℂ) : (a t).1 = g := add_zero g
  have ha₂ (t : Fin m → ℂ) : (δ : ℂ) • (a t).2 = t := by
    change (δ : ℂ) • ((0 : Fin m → ℂ) + (δ : ℂ)⁻¹ • t) = t
    rw [zero_add, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hδ.ne'), one_smul]
  let W N (t : Fin m → ℂ) := gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g F L N t
  have hCoord (t : Fin m → ℂ) :
      (basis _).coord S (gmt20SignedUVPotential P packet7C3UVProfile c packet7Gaussian g F L t) =
        limUnder (atTop : Filter ℤ) (fun N => (basis _).coord S (logNormalized (W N t))) := by
    unfold gmt20SignedUVPotential
    rw [map_sum, Finset.sum_eq_single S]
    · simp [Module.Basis.coord_apply, W]
    · intro Q _ hQ
      simp [Module.Basis.coord_apply, Ne.symm hQ]
    · simp
  by_cases hS : S = ∅
  · apply (analyticAt_const (v := (0 : ℂ))).congr
    filter_upwards [ha.continuousAt.eventually_mem (Metric.isOpen_eball.mem_nhds hax)] with t ht
    rw [hCoord, hS]
    exact ((tendsto_const_nhds : Tendsto (fun _ : ℤ => (0 : ℂ)) atTop (𝓝 0)).congr'
      (hVac.mono fun N hN => by
        have h := hN (a t) ht
        dsimp only at h
        rw [ha₁, ha₂] at h
        exact (scalarPart_logNormalized h).symm)).limUnder_eq.symm
  · obtain ⟨p, hp⟩ := hBall S (Finset.nonempty_iff_ne_empty.mpr hS)
    apply ((hp.analyticAt_of_mem hax).comp ha).congr
    exact Eventually.of_forall fun t => by
      simp only [Function.comp_apply, ha₁, ha₂]
      simpa only [W, F, c, P] using (hCoord t).symm

end TiltedIsing.Impl.RG.Weak51
