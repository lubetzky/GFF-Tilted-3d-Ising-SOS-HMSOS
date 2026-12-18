-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVWardBridge
public import TiltedIsing.Impl.Reference.NativeUVRawResummation
public import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import TiltedIsing.Impl.Reference.NativeInitialSymmetry
import TiltedIsing.Impl.Reference.C3WardFreeCalibration
import TiltedIsing.Impl.Reference.C3WardSelectedUVGuard
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumGuard
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # The uncalibrated native UV interaction has a signed cutoff limit -/

public section

open Filter Set
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- At nonzero vacuum the uncalibrated zero-transfer mark is the free term plus
the actual interaction insertion, with the inverse area from the Fourier test. -/
theorem nativeUVRawMark_zeroTransfer_of_vacuum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (N : ℤ) (w : ℤˣ)
    (hN : packet7InitialRadius D ≤ (2 : ℝ)^N)
    (hW : scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let test := packet7C3WardPeriodizedFourier D L (fun p => if p = 0 then 1 else 0)
    (nativeUVRawWeight D g L N w w test test).normalizedMarks.1 =
      ((L : ℂ)^2)⁻¹ • (localQuadratic c L
        (fun v => if v = w then 1 else 0) (fun _ => (0, 0)) +
        nativeUVInteractionInsertion P packet7C3UVProfile packet7Gaussian g c L w N) := by
  intro P c test
  let t := ((L : ℂ)^2)⁻¹
  let a : ℤ × ℤ → ℂ := fun k => if k = 0 then 1 else 0
  have ht : test = t • a := by
    rw [show test = _ from packet7C3WardPeriodizedFourier_zeroTransfer D L hL]
    funext k
    simp only [Pi.smul_apply, a, smul_eq_mul]
    split_ifs <;> simp [t]
  have hlin : packet7C3WardTestedDensity D 0 L N w test =
      t • packet7C3WardTestedDensity D 0 L N w a := by
    rw [ht]
    simp only [packet7C3WardTestedDensity, Pi.smul_apply, smul_eq_mul, mul_smul,
      Finset.smul_sum, smul_comm t]
  have hd := packet7C3WardTestedDensity_constant D 0 L hL N w
  simp only [packet7C3WardInitialDensity_zero, inv_one, one_smul] at hd
  -- The constant Haar test is obtained by choosing its unnormalized Fourier
  -- transform to have value L² at zero. The present test has value 1 there.
  let b := gmt20NativeUVRadius N
  let F := (gmt20NativeRestrictModes b c L).toLinearMap.comp
    (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N))
  let U := expTrunc (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N))
  let W := gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N
  change gmt20NativeLogInsertion W
    (F (U * substitute (packet7C3WardTestedDensity D 0 L N w test))) = _
  rw [hlin, hd]
  simp only [map_smul, mul_smul_comm]
  rw [← logInsertionLinear_apply, map_smul, logInsertionLinear_apply]
  have hsplit := nativeUVInsertion_eq_local_add_interaction_of_vacuum P packet7C3UVProfile
    packet7Gaussian g (packet7InitialRadius_pos D) hL hN w hW
  change gmt20NativeLogInsertion W (F (U *
    substitute (gmt20NativeUVInsertion P packet7C3UVProfile L N w w))) =
    (P.Z : ℂ)⁻¹ • localQuadratic c L (fun v => if v = w then 1 else 0) (fun _ => (0, 0)) +
      nativeUVInteractionInsertion P packet7C3UVProfile packet7Gaussian g c L w N at hsplit
  rw [hsplit]
  simp only [t, P, packet7C3_bareField_eq_one, Complex.ofReal_one, inv_one, one_smul]

/-- The raw interaction disc is uniform over a compact set of positive chart
widths and a positive lower bound on the chart discriminant. -/
theorem nativeUVInteractionLimit_eventually_on_compact (K : Set ℝ) (hK : IsCompact K)
    (hpos : K ⊆ Ioi 0) (δ₀ : ℝ) (hδ₀ : 0 < δ₀) :
    ∃ r > 0, ∀ D : AdaptedInfraredCutoffData, packet7InitialRadius D / 2 ∈ K →
      δ₀ ≤ ‖((packet7C3Parameters D).discriminant : ℂ)‖ →
      ∀ g ∈ Metric.ball (0 : ℂ) r, ∀ w : ℤˣ, ∀ᶠ L : ℝ in atTop, ∃ H,
      NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian g
        (packet7InitialRadius D) L w H := by
  obtain ⟨ε, hε, hVacuum⟩ := nativeUVC3TopVacuum_ne_zero_on_compact K hK hpos
  obtain ⟨γ, hγ, hSeries⟩ := nativeUVRawOrder_shiftedPositiveSeries_cutoff_on_compact K hK hpos
  let r := min (δ₀*ε/2) (δ₀*γ)
  have hr : 0 < r := lt_min (half_pos (mul_pos hδ₀ hε)) (mul_pos hδ₀ hγ)
  refine ⟨r, hr, fun D hWidth hδ => ?_⟩
  let s := packet7InitialRadius D / 2
  let P := packet7C3Parameters D
  obtain ⟨hs, k, hk, top, htop⟩ := packet7C3_selectedTopCarrier D
  let δ := ‖(P.discriminant : ℂ)‖
  have hδpos : 0 < δ := hδ₀.trans_le hδ
  let N₀ := k + 2
  intro g hg w
  have hg' := mem_ball_zero_iff.mp hg
  have hgV : ‖g‖ < δ₀*ε/2 := hg'.trans_le (min_le_left _ _)
  have hz : ‖g / (P.discriminant : ℂ)‖ < γ := by
    rw [norm_div]
    refine (div_lt_iff₀ hδpos).mpr ((hg'.trans_le (min_le_right _ _)).trans_le ?_)
    rw [mul_comm δ₀]
    exact mul_le_mul_of_nonneg_left hδ hγ.le
  filter_upwards [eventually_ge_atTop s⁻¹, eventually_gt_atTop (0 : ℝ)] with L hLs hL
  have hside : 1 ≤ s*L := by
    rw [inv_eq_one_div] at hLs
    simpa only [mul_comm] using (div_le_iff₀ hs).mp hLs
  have hVac (N : ℤ) (hN : N₀ ≤ N) (x : ℂ) (hx : x ∈ Metric.closedBall 0 (3/2 : ℝ)) :
      scalarPart (gmt20NativeUVWeight P packet7C3UVProfile (packet7InitialRadius D)
        packet7Gaussian (x*g) L N) ≠ 0 := by
    have hSmall : ‖(x*g) / (P.discriminant : ℂ)‖ ≤ ε := by
      rw [norm_div, norm_mul]
      apply (div_le_iff₀ hδpos).mpr
      have hx' := mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hx) (norm_nonneg g)
      have hδε : δ₀ * ε ≤ δ * ε := mul_le_mul_of_nonneg_right hδ hε.le
      rw [mul_comm ε]
      linarith only [hx', hgV, hδε, mul_pos hδ₀ hε]
    let positivePeriod : Fact (0 < s*L) := ⟨mul_pos hs hL⟩
    let M := (N-k-1).toNat
    have hM : (M : ℤ) = N-k-1 := Int.toNat_of_nonneg (by dsimp [N₀] at hN; omega)
    have hM' : 1 ≤ M := by dsimp [N₀] at hN; omega
    have he : N = (M : ℤ)+k+1 := by omega
    rw [he, packet7C3WardUVVacuum_eq_transported D L hL k hs hk top M hM' (htop L hL M)]
    exact hVacuum ⟨s,hWidth⟩ (s*L) (mul_pos hs hL) hside top M _ hSmall
  have hVacOne (N : ℤ) (hN : N₀ ≤ N) :
      scalarPart (gmt20NativeUVWeight P packet7C3UVProfile (packet7InitialRadius D)
        packet7Gaussian g L N) ≠ 0 := by
    simpa only [one_mul] using hVac N hN 1 (by norm_num [mem_closedBall_zero_iff])
  apply nativeUVInteractionLimit_of_positiveCoordinates D g L w
    ((eventually_ge_atTop N₀).mono hVacOne)
  intro S hS
  let J : ℝ × ℝ → ℂ := fun p => if p = 0 then 1 else 0
  have hJ : HasCompactSupport J := by
    apply exists_compact_iff_hasCompactSupport.mp
    exact ⟨{0}, isCompact_singleton, fun p hp => ite_eq_right hp⟩
  let a := packet7C3WardPeriodizedFourier D L J
  let C N n := nativeUVRawOrder D g L N n (fun _ : Fin 1 => w) (fun _ => a) S
  obtain ⟨B, hB, hdom, v, hv⟩ := hSeries D hWidth L hL hside 0 (by decide : 0 < 0+1)
    (fun _ : Fin 1 => w) (fun _ => J) (fun _ => hJ) S hS g hz
  simp only [Nat.add_zero] at hdom hv
  have hlim : Tendsto (fun N : ℤ => ∑' n, C N n) atTop (𝓝 (∑' n, v n)) :=
    tendsto_tsum_of_dominated_convergence hB hv hdom
  have hscale : ∀ᶠ N : ℤ in atTop, packet7InitialRadius D ≤ (2 : ℝ)^N := by
    obtain ⟨n, hn⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop
        (packet7InitialRadius D))
    filter_upwards [eventually_ge_atTop (n : ℤ)] with N hN
    apply (hn n le_rfl).trans
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) hN
  let F := localQuadratic (packet7InitialRadius D) L (fun v => if v = w then 1 else 0)
    (fun _ => (0, 0))
  let A := (L : ℂ)^2
  refine ⟨A * (∑' n, v n) - (basis _).coord S F,
    ((hlim.const_mul A).sub tendsto_const_nhds).congr' ?_⟩
  filter_upwards [hscale, eventually_ge_atTop N₀] with N hN hN₀
  have hW : scalarPart (nativeUVRawWeight D g L N w w a a).ordinary ≠ 0 := hVacOne N hN₀
  have hS' : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsum := nativeUVRawWeight_single_coord_hasSum_of_summable D g L N
    (fun _ => w) (fun _ => a) S hS' 0 hW
    (nativeUVRawPartition_summable_of_vacuum D g L N (fun _ => w) (fun _ => a) (hVac N hN₀) 0)
  simp only [ite_true] at hsum
  rw [show (∑' n, C N n) = _ from hsum.tsum_eq,
    nativeUVRawMark_zeroTransfer_of_vacuum D g L hL N w hN (hVacOne N hN₀)]
  simp only [map_smul, map_add, smul_eq_mul, Module.Basis.coord_apply]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL.ne')), one_mul]
  exact add_sub_cancel_left _ _

/-- On a chart-level coupling disc and eventually in the period, the native
UV interaction has a signed cutoff limit with its own vacuum. -/
theorem nativeUVInteractionLimit_eventually (D : AdaptedInfraredCutoffData) :
    ∃ r > 0, ∀ g ∈ Metric.ball (0 : ℂ) r, ∀ w : ℤˣ, ∀ᶠ L : ℝ in atTop, ∃ H,
      NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian g
        (packet7InitialRadius D) L w H := by
  let s := packet7InitialRadius D / 2
  let Δ := (packet7C3Parameters D).discriminant
  have hs : 0 < s := half_pos (packet7InitialRadius_pos D)
  have hδ : 0 < ‖(Δ : ℂ)‖ :=
    norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr (packet7C3Parameters D).discriminant_pos.ne')
  obtain ⟨r, hr, h⟩ := nativeUVInteractionLimit_eventually_on_compact {s} isCompact_singleton
    (singleton_subset_iff.mpr hs) ‖(Δ : ℂ)‖ hδ
  exact ⟨r, hr, h D rfl le_rfl⟩

/-- One coupling disc supplies the UV interaction limits on all charts
of the selected member. -/
theorem selectedNativeUVInteractionLimit_eventually
    {W : CoefficientRgCompactLiquidWeightSet}
    {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ r > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      g ∈ Metric.ball (0 : ℂ) r → ∀ w : ℤˣ, ∀ᶠ L : ℝ in atTop, ∃ H,
      let D := packet7C3SelectedChart P i
      NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian g
        (packet7InitialRadius D) L w H := by
  let x := s.val / (4 * (1 + b * s.val))
  have hx : 0 < x := by unfold x; positivity [s.property, P.hb]
  let K := Set.Icc x (1/2)
  have hpos : K ⊆ Set.Ioi 0 := fun _ hz => hx.trans_le hz.1
  obtain ⟨r, hr, H⟩ := nativeUVInteractionLimit_eventually_on_compact K isCompact_Icc hpos
    (s.val^2) (by positivity [s.property])
  refine ⟨r, hr, fun i => ?_⟩
  let D := packet7C3SelectedChart P i
  have hδ : s.val^2 ≤ ‖((packet7C3Parameters D).discriminant : ℂ)‖ := by
    calc
      _ ≤ (packet7C3Parameters D).sqrtDisc^2 :=
        pow_le_pow_left₀ s.property.le (packet7C3SelectedChart_sqrtDisc_ge P i) 2
      _ = (packet7C3Parameters D).discriminant := (packet7C3Parameters D).sqrtDisc_sq
      _ = _ := ((Complex.norm_real _).trans
        (Real.norm_of_nonneg (packet7C3Parameters D).discriminant_pos.le)).symm
  exact H D (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2 hδ

end TiltedIsing.Impl.Reference.Packet7R1
