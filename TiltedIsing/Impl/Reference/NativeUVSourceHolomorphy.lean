-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVRawLimit
import all TiltedIsing.Impl.Reference.C3QuarticRestartHolomorphy
import all TiltedIsing.Impl.Reference.SelectedUVStart
import TiltedIsing.Impl.Reference.NativeUVPositiveRead
import TiltedIsing.Impl.Reference.NativeUVRawOrders
import TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumGuard
import TiltedIsing.Impl.Reference.C3WardSelectedUVGuard
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Holomorphy of the finite-period zero-transfer UV insertion -/

public section

open Filter Set Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Every linear read of the actual marked UV restart is holomorphic on one
selected coupling disc, with the period threshold chosen before the coupling. -/
theorem selectedNativeUVSource_readout_analyticOnNhd_on_disc
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ i : W.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D

      ∀ᶠ L : ℝ in atTop, ∀ w : ℤˣ,
        (∀ g ∈ ball (0 : ℂ) d, ∃ H, NativeUVInteractionLimit (packet7C3Parameters D)
          packet7C3UVProfile packet7Gaussian g c L w H) ∧
        ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
          AnalyticOnNhd ℂ (fun g => read (gmt20NativeSourcePotential
            (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g w w 0 L))
            (ball 0 d) := by
  classical
  let K := Icc (s.val / (4 * (1 + b * s.val))) (1 / 2)
  have hpos : K ⊆ Ioi 0 := fun _ hw =>
    (div_pos s.property (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg P.hb.le s.property.le)))).trans_le hw.1
  obtain ⟨ε, hε, hVacuum⟩ := nativeUVC3TopVacuum_ne_zero_on_compact K isCompact_Icc hpos
  obtain ⟨γ, hγ, hSeries⟩ := nativeUVRawOrder_shiftedPositiveSeries_cutoff_on_compact
    K isCompact_Icc hpos
  let R := s.val^2 * min (ε/2) γ
  have hs₂ : 0 < s.val^2 := pow_pos s.property 2
  have hR : 0 < R := mul_pos hs₂ (lt_min (half_pos hε) hγ)
  refine ⟨R/2, half_pos hR, ?_⟩
  intro i D c
  let Q := packet7C3Parameters D
  let t := c/2
  have hWidth : t ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  obtain ⟨ht, k, hk, top, htop⟩ := packet7C3_selectedTopCarrier D
  have hzin (g : ℂ) (hg : g ∈ ball (0 : ℂ) R) :
      ‖g / (Q.discriminant : ℂ)‖ < min (ε/2) γ :=
    (norm_selected_div_discriminant_le P i g).trans_lt ((div_lt_iff₀ hs₂).mpr
      ((mem_ball_zero_iff.mp hg).trans_le (mul_comm _ _).le))
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1/t)] with L hL hLarge
  have hside : 1 ≤ t*L := ((div_le_iff₀ ht).mp hLarge).trans_eq (mul_comm _ _)
  letI : Fact (0 < t*L) := ⟨mul_pos ht hL⟩
  intro w
  let J : ℝ × ℝ → ℂ := fun p => if p = 0 then 1 else 0
  have hJ : HasCompactSupport J :=
    exists_compact_iff_hasCompactSupport.mp
      ⟨{0}, isCompact_singleton, fun p hp => ite_eq_right hp⟩
  let a := packet7C3WardPeriodizedFourier D L J
  let C (g : ℂ) (u : Finset (Fin (4*irDim c L))) (N : ℤ) (r : ℕ) :=
    nativeUVRawOrder D g L N (r+1) (fun _ : Fin 1 => w) (fun _ => a) u
  let v g u r := limUnder atTop (fun N : ℤ => C g u N r)
  let F := localQuadratic c L (fun z => if z = w then 1 else 0) (fun _ => (0, 0))
  let A := (L : ℂ)^2
  let V (g : ℂ) := gmt20NativeSourcePotential Q packet7C3UVProfile c packet7Gaussian g w w 0 L
  have hVac (g : ℂ) (hg : g ∈ ball (0 : ℂ) R) (N : ℤ) (hN : k+2 ≤ N)
      (x : ℂ) (hx : x ∈ closedBall 0 (3/2 : ℝ)) :
      scalarPart (gmt20NativeUVWeight Q packet7C3UVProfile c packet7Gaussian (x*g) L N) ≠ 0 := by
    let M := (N-k-1).toNat
    have hM : (M : ℤ) = N-k-1 := Int.toNat_of_nonneg (by omega)
    have hM' : 1 ≤ M := by omega
    have he : N = (M : ℤ)+k+1 := by omega
    rw [he, packet7C3WardUVVacuum_eq_transported D L hL k ht hk top M hM' (htop L hL M)]
    apply hVacuum ⟨t,hWidth⟩ (t*L) (mul_pos ht hL) hside top M
    change ‖(x*g) / (Q.discriminant : ℂ)‖ ≤ ε
    rw [mul_div_assoc, norm_mul]
    have hNorm := (hzin g hg).le.trans (min_le_left _ _)
    nlinarith only [mul_le_mul (mem_closedBall_zero_iff.mp hx) hNorm (norm_nonneg _)
      (by positivity : (0 : ℝ) ≤ 3/2), hε]
  have hVacOne (g : ℂ) (hg : g ∈ ball (0 : ℂ) R) (N : ℤ) (hN : k+2 ≤ N) :
      scalarPart (gmt20NativeUVWeight Q packet7C3UVProfile c packet7Gaussian g L N) ≠ 0 := by
    simpa only [one_mul] using hVac g hg N hN 1 (by norm_num [mem_closedBall_zero_iff])
  have hScale : ∀ᶠ N : ℤ in atTop, c ≤ (2 : ℝ)^N := by
    obtain ⟨n, hn⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop c)
    filter_upwards [eventually_ge_atTop (n : ℤ)] with m hm
    apply (hn n le_rfl).trans
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) hm
  have hOrders (g : ℂ) (hg : g ∈ ball (0 : ℂ) R)
      (u : Finset (Fin (4*irDim c L))) (hu : 2 ≤ u.card) :
      (∀ r, Tendsto (fun N : ℤ => C g u N r) atTop (𝓝 (v g u r))) ∧
      Summable (v g u) ∧
      Tendsto (fun N => (basis _).repr (nativeUVInteractionInsertion Q packet7C3UVProfile
        packet7Gaussian g c L w N) u) atTop (𝓝 (A * (∑' r, v g u r))) := by
    obtain ⟨B, hB, hdom, coeff, hcoeff⟩ := hSeries D hWidth L hL hside 1 (by decide : 0 < 1+1)
      (fun _ : Fin 1 => w) (fun _ => J) (fun _ => hJ) u hu g
      ((hzin g hg).trans_le (min_le_right _ _))
    have hv (r : ℕ) : Tendsto (fun N : ℤ => C g u N r) atTop (𝓝 (v g u r)) := by
      rw [show v g u r = coeff r from (hcoeff r).limUnder_eq]
      exact hcoeff r
    refine ⟨hv, (hB.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun r => le_of_tendsto (hv r).norm (hdom.mono fun _ h => h r))).of_norm, ?_⟩
    have hlim := tendsto_tsum_of_dominated_convergence hB hv hdom
    refine (hlim.const_mul A).congr' ?_
    filter_upwards [hScale, eventually_ge_atTop (k+2)] with N hN hN₀
    let M := (N-k-1).toNat
    have hM : (M : ℤ) = N-k-1 := Int.toNat_of_nonneg (by omega)
    have hM' : 1 ≤ M := by omega
    have he : (M : ℤ)+k+1 = N := by omega
    have hsum := nativeUVRawOrder_positive_hasSum_of_vacuum D g L hL w u
      (Finset.card_pos.mp (by omega)) k ht hk hside top (htop L hL) M hM'
      (he ▸ hN) (fun x hx => hVac g hg _ (he.symm ▸ hN₀) x hx)
    rw [he] at hsum
    rw [show (∑' r, C g u N r) = _ from hsum.tsum_eq,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL.ne')), one_mul]
  have hActual (g : ℂ) (hg : g ∈ ball (0 : ℂ) R) :
      ∃ H, NativeUVInteractionLimit Q packet7C3UVProfile packet7Gaussian g c L w H := by
    apply nativeUVInteractionLimit_of_positiveCoordinates D g L w
      ((eventually_ge_atTop (k+2)).mono fun N hN => hVacOne g hg N hN)
    exact fun u hu => ⟨_, (hOrders g hg u hu).2.2⟩
  refine ⟨fun g hg => hActual g (ball_subset_ball (half_le_self hR.le) hg), ?_⟩
  intro read
  obtain ⟨ht', k', top', S, hPair⟩ :=
    nativeUVRawOrder_periodized_eq_restoredPairings D L hL (fun _ : Fin 1 => J) (fun _ => hJ)
  let g₀ : ℂ := (R/2 : ℝ)
  have hg₀ : g₀ ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr
    ((Complex.norm_of_nonneg (half_pos hR).le).trans_lt (half_lt_self hR))
  have hg₀ne : g₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hR).ne'
  have hCoeff (u : Finset (Fin (4*irDim c L))) :
      AnalyticOnNhd ℂ (fun g => (basis _).coord u (V g)) (ball 0 (R/2)) := by
    by_cases hu : 2 ≤ u.card
    · have hrescale (g : ℂ) (hg : g ∈ ball (0 : ℂ) R) (r : ℕ) :
          v g u r = (g/g₀)^(r+1) * v g₀ u r := by
        apply tendsto_nhds_unique ((hOrders g hg u hu).1 r)
        refine (((hOrders g₀ hg₀ u hu).1 r).const_mul ((g/g₀)^(r+1))).congr' ?_
        filter_upwards [eventually_ge_atTop (k'+2)] with N hN
        let M := (N-k'-1).toNat
        have hM : (M : ℤ) = N-k'-1 := Int.toNat_of_nonneg (by omega)
        have hM' : 1 ≤ M := by omega
        have he : (M : ℤ)+k'+1 = N := by omega
        letI : Nonempty (Fin (r+1+1)) := ⟨⟨0, by omega⟩⟩
        let j : Fin u.card ⊕ Fin 1 := .inr 0
        dsimp only [C, a]
        rw [← he, hPair hside g (fun _ => w) (r+1) M hM' u j,
          hPair hside g₀ (fun _ => w) (r+1) M hM' u j]
        have hpow : (g / ((packet7C3Parameters D).discriminant : ℂ))^(r+1) =
            (g/g₀)^(r+1) * (g₀ / ((packet7C3Parameters D).discriminant : ℂ))^(r+1) := by
          rw [← mul_pow, ← mul_div_assoc, div_mul_cancel₀ _ hg₀ne]
        rw [hpow]
        ring
      have hSeriesAnalytic : AnalyticOnNhd ℂ (fun g => ∑' r, v g u r) (ball 0 (R/2)) := by
        apply restartHolomorphy_of_hasSum hR (d := g₀) (fun r => v g₀ u r)
        intro g hg
        exact ((hOrders g hg u hu).2.1.hasSum).congr_fun (fun r => (hrescale g hg r).symm)
      refine (((analyticOnNhd_const (v := A)).mul hSeriesAnalytic).add
        (analyticOnNhd_const (v := (Q.Z : ℂ)⁻¹ * (basis _).coord u F))).congr
        isOpen_ball fun g hg => ?_
      have hg' := ball_subset_ball (half_le_self hR.le) hg
      obtain ⟨H, hH⟩ := hActual g hg'
      have he := tendsto_nhds_unique (hH.coefficients u) (hOrders g hg' u hu).2.2
      rw [show V g = _ from nativeSourceRestart_eq_free_add_of_uvInteractionLimit Q
        packet7C3UVProfile packet7Gaussian g (show 0 < c by linarith only [ht]) hL w hH,
        map_add, map_smul, smul_eq_mul, Module.Basis.coord_apply (b := basis _ ) u H, he]
      simp only [Pi.add_apply, F]
      exact add_comm _ _
    · refine (analyticOnNhd_const (v := ((Q.Z : ℂ)⁻¹ * (basis _).coord u F))).congr
        isOpen_ball fun g hg => ?_
      obtain ⟨H,hH⟩ := hActual g (ball_subset_ball (half_le_self hR.le) hg)
      have he : (basis _).repr H u = 0 := tendsto_nhds_unique (hH.coefficients u)
        (tendsto_const_nhds.congr fun N =>
          (nativeUVInteraction_coord_eq_zero_of_card_lt_two Q packet7C3UVProfile
            packet7Gaussian g c L w N u (by omega)).symm)
      rw [show V g = _ from nativeSourceRestart_eq_free_add_of_uvInteractionLimit Q
        packet7C3UVProfile packet7Gaussian g (show 0 < c by linarith only [ht]) hL w hH,
        map_add, map_smul, smul_eq_mul, Module.Basis.coord_apply (b := basis _ ) u H, he, add_zero]
  have ha : AnalyticOnNhd ℂ (fun g => ∑ u : Finset (Fin (4*irDim c L)),
      (basis _).coord u (V g) * read (basis _ u)) (ball 0 (R/2)) :=
    Finset.univ.analyticOnNhd_fun_sum fun u _ => (hCoeff u).mul analyticOnNhd_const
  refine ha.congr isOpen_ball fun g _ => ?_
  symm
  change read (V g) = _
  calc
    _ = read (∑ u, (basis (irDim c L)).repr (V g) u • basis _ u) :=
      congrArg read ((basis (irDim c L)).sum_repr (V g)).symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]

end TiltedIsing.Impl.Reference.Packet7R1
