-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.UVRestart
public import TiltedIsing.Impl.Reference.C3WardLabelledWeight
import TiltedIsing.Impl.Reference.C3WardUVDiscGuard
import TiltedIsing.Impl.Reference.C3WardNormalizedCutoff
import TiltedIsing.Impl.Reference.NativeInitialSymmetry
import all TiltedIsing.Impl.Reference.ReceivingParity
import Mathlib.Tactic

/-! # Zero-transfer comparison of the raw UV insertion with the tested Ward mark -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The periodized test with Fourier transform supported at zero selects exactly the
zero-transfer mode, with the inverse Haar area in the normalization of the test. -/
theorem packet7C3WardPeriodizedFourier_zeroTransfer (D : AdaptedInfraredCutoffData)
    (L : ℝ) (hL : 0 < L) :
    packet7C3WardPeriodizedFourier D L (fun p => if p = 0 then 1 else 0) =
      fun k => if k = 0 then ((L : ℂ)^2)⁻¹ else 0 := by
  funext k
  have hchart (q : ℝ × ℝ) :
      (packet7C3Parameters D).chart q = 0 ↔ q = 0 := by
    constructor
    · intro h
      have h' := congrArg (packet7C3Parameters D).chartInv h
      rw [GMT20Parameters.chartInv_chart] at h'
      exact h'.trans (by change (packet7C3Parameters D).chartInv (0, 0) = (0, 0); simp [GMT20Parameters.chartInv])
    · rintro rfl
      simp [GMT20Parameters.chart]
  have hscale : 2 * Real.pi / L ≠ 0 := ne_of_gt (by positivity)
  have hmode : packet7C3WardPeriodicMode L k = 0 ↔ k = 0 := by
    rw [packet7C3WardPeriodicMode, smul_eq_zero]
    simp only [hscale, false_or, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
      Int.cast_eq_zero]
  simp only [packet7C3WardPeriodizedFourier, hchart, hmode]
  split_ifs <;> simp

/-- The zero-transfer Ward mark is the sum of the free and interacting insertions
multiplied by the inverse area and the inverse calibration. -/
theorem packet7C3WardNormalizedMark_zeroTransfer_of_vacuum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (N : ℤ) (w : ℤˣ)
    (hN : packet7InitialRadius D ≤ (2 : ℝ)^N)
    (hW : scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let test := packet7C3WardPeriodizedFourier D L (fun p => if p = 0 then 1 else 0)
    (packet7C3WardUVWeight D g L N w w test test).normalizedMarks.1 =
      ((L : ℂ)^2)⁻¹ • (packet7C3WardInitialDensity D g w)⁻¹ • (localQuadratic c L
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
  have hlin : packet7C3WardTestedDensity D g L N w test =
      t • packet7C3WardTestedDensity D g L N w a := by
    rw [ht]
    simp only [packet7C3WardTestedDensity, Pi.smul_apply, smul_eq_mul, mul_smul,
      Finset.smul_sum, smul_comm t]
  have hd := packet7C3WardTestedDensity_constant D g L hL N w
  -- The constant Haar test is obtained by choosing its unnormalized Fourier
  -- transform to have value L² at zero. The present test has value 1 there.
  let b := gmt20NativeUVRadius N
  let F := (gmt20NativeRestrictModes b c L).toLinearMap.comp
    (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N))
  let U := expTrunc (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N))
  let W := gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N
  change gmt20NativeLogInsertion W
    (F (U * substitute (packet7C3WardTestedDensity D g L N w test))) = _
  rw [hlin, hd]
  simp only [map_smul, mul_smul_comm]
  rw [← logInsertionLinear_apply, map_smul, map_smul, logInsertionLinear_apply]
  have hsplit := nativeUVInsertion_eq_local_add_interaction_of_vacuum P packet7C3UVProfile
    packet7Gaussian g (packet7InitialRadius_pos D) hL hN w hW
  change gmt20NativeLogInsertion W (F (U *
    substitute (gmt20NativeUVInsertion P packet7C3UVProfile L N w w))) =
    (P.Z : ℂ)⁻¹ • localQuadratic c L (fun v => if v = w then 1 else 0) (fun _ => (0, 0)) +
      nativeUVInteractionInsertion P packet7C3UVProfile packet7Gaussian g c L w N at hsplit
  rw [hsplit]
  simp only [t, P, packet7C3_bareField_eq_one, Complex.ofReal_one, inv_one, one_smul]

/-- The vacuum guard for the raw interaction uses the same UV denominator as the
ordinary Ward weight on the selected chart. -/
theorem nativeUVInteraction_vacuum_eventually (D : AdaptedInfraredCutoffData) :
    ∃ r > 0, ∀ g ∈ Metric.ball (0 : ℂ) r, ∀ᶠ L : ℝ in atTop, ∀ᶠ N : ℤ in atTop,
      scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0 := by
  obtain ⟨r, hr, L₀, N₀, h⟩ := packet7C3WardUVVacuum_ne_zero_on_disc D
  refine ⟨r, hr, fun g hg => ?_⟩
  filter_upwards [eventually_ge_atTop L₀] with L hL
  filter_upwards [eventually_ge_atTop N₀] with N hN
  exact h L hL N hN g hg

/-- The interacting insertion has no scalar or single-field coefficient at finite cutoff. -/
theorem nativeUVInteraction_coord_eq_zero_of_card_lt_two
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (v : GMT20NativePotential)
    (g : ℂ) (c L : ℝ) (w : ℤˣ) (N : ℤ) (S : Finset (Fin (4 * irDim c L)))
    (hS : S.card < 2) :
    (basis _).repr (nativeUVInteractionInsertion P χ v g c L w N) S = 0 := by
  classical
  let Y := nativeUVInteractionInsertion P χ v g c L w N
  by_cases h0 : S = ∅
  · subst S
    change scalarPart Y = 0
    simp only [Y, nativeUVInteractionInsertion, gmt20NativeLogInsertion, map_sub,
      scalarPart_algebraMap, sub_self]
  have hcard : S.card = 1 := by
    have : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
    omega
  let b := gmt20NativeUVRadius N
  let F := (gmt20NativeRestrictModes b c L).toLinearMap.comp
    (partialWick (gmt20NativeUVCovariance P χ c L N))
  let X := substitute (gmt20NativeUVVertex P χ v g L N)
  let U := expTrunc X
  let J := substitute (gmt20NativeUVInsertion P χ L N w w)
  have hU : parityMap _ (U - 1) = U - 1 := by
    have hX : parityMap _ X = X := by
      unfold X substitute
      rw [parityMap_exteriorMap, parityMap_nativeUVVertex]
    rw [map_sub, map_one, parityMap_expTrunc hX]
  have hJ : parityMap _ J = J := by
    unfold J substitute
    rw [parityMap_exteriorMap]
    simp only [gmt20NativeUVInsertion, map_sum, map_smul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by
      split_ifs <;> simp [parityMap_phiMode]
  have hF (A : Alg (irDim b L)) : parityMap _ (F A) = F (parityMap _ A) := by
    simp only [F, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    unfold gmt20NativeRestrictModes
    rw [parityMap_exteriorMap, parityMap_partialWick]
  have hY : parityMap _ Y = Y := by
    apply parityMap_nativeLogInsertion (parityMap_nativeUVWeight P χ c v g L N)
    change parityMap _ (F ((U - 1) * J) - F (U - 1) * F J) = _
    have hp : parityMap _ (F ((U - 1) * J)) = F ((U - 1) * J) := by
      rw [hF, map_mul, hU, hJ]
    have hprod : parityMap _ (F (U - 1) * F J) = F (U - 1) * F J := by
      rw [map_mul, hF (U - 1), hU, hF J, hJ]
    rw [map_sub, hp, hprod]
  have hb := congrArg ((basis (irDim c L)).repr · S) hY
  have hrepr (V : Alg (irDim c L)) :
      (basis _).repr (parityMap _ V) S = (-1 : ℂ)^S.card * (basis _).repr V S := by
    conv_lhs => rw [← (basis _).sum_repr V]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      smul_eq_mul, parityMap_basis, Module.Basis.repr_self, Finsupp.single_apply]
    rw [Finset.sum_eq_single S]
    · simp [mul_comm]
    · intro u _ hu
      simp [hu]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [hrepr, hcard, pow_one, neg_one_mul] at hb
  linear_combination -hb / 2

/-- For the selected chart the vacuum guard and convergence on the positive-degree
coordinates suffice to construct the raw UV interaction limit. -/
theorem nativeUVInteractionLimit_of_positiveCoordinates
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (w : ℤˣ) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight P packet7C3UVProfile c
      packet7Gaussian g L N) ≠ 0) →
    (∀ S, 2 ≤ S.card → ∃ a, Tendsto
      (fun N => (basis _).repr (nativeUVInteractionInsertion P packet7C3UVProfile
        packet7Gaussian g c L w N) S) atTop (𝓝 a)) →
    ∃ H, NativeUVInteractionLimit P packet7C3UVProfile packet7Gaussian g c L w H := by
  classical
  intro P c hW h
  have hAll (S : Finset (Fin (4 * irDim c L))) : ∃ a, Tendsto
      (fun N => (basis _).repr (nativeUVInteractionInsertion P packet7C3UVProfile
        packet7Gaussian g c L w N) S) atTop (𝓝 a) := by
    by_cases hS : 2 ≤ S.card
    · exact h S hS
    · exact ⟨0, tendsto_const_nhds.congr fun N =>
        (nativeUVInteraction_coord_eq_zero_of_card_lt_two P packet7C3UVProfile packet7Gaussian
          g c L w N S (by omega)).symm⟩
  choose a ha using hAll
  let H := ∑ S, a S • basis (irDim c L) S
  refine ⟨H, hW, fun S => ?_⟩
  have he : (basis _).repr H S = a S := by
    simp [H, Module.Basis.repr_self, Finsupp.single_apply,
      Finset.sum_ite_eq']
  simpa only [he] using ha S

/-- The summed normalized UV marks remove the raw cutoff wherever their initial
density calibration is already known to be nonzero. -/
theorem nativeUVInteractionLimit_of_initialDensity_ne_zero (D : AdaptedInfraredCutoffData) :
    ∃ r > 0, ∀ (g : ℂ) (_ : g ∈ Metric.ball (0 : ℂ) r) (w : ℤˣ),
      packet7C3WardInitialDensity D g w ≠ 0 → ∀ᶠ L : ℝ in atTop, ∃ H,
        NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian g
          (packet7InitialRadius D) L w H := by
  obtain ⟨rV, hrV, hV⟩ := nativeUVInteraction_vacuum_eventually D
  obtain ⟨rW, hrW, L₀, hW⟩ := packet7C3WardUVWeight_normalizedMarks_coord_tendsto D
  refine ⟨min rV rW, lt_min hrV hrW, fun g hg w hn => ?_⟩
  have hgV := Metric.ball_subset_ball (min_le_left rV rW) hg
  have hgW := Metric.ball_subset_ball (min_le_right rV rW) hg
  filter_upwards [hV g hgV, eventually_ge_atTop L₀, eventually_gt_atTop (0 : ℝ)] with L hVL hL₀ hL
  apply nativeUVInteractionLimit_of_positiveCoordinates D g L w hVL
  intro S hS
  let J : ℝ × ℝ → ℂ := fun p => if p = 0 then 1 else 0
  have hJ : HasCompactSupport J := by
    apply exists_compact_iff_hasCompactSupport.mp
    exact ⟨{0}, isCompact_singleton, fun p hp => ite_eq_right hp⟩
  obtain ⟨d, hd⟩ := (hW L hL₀ (fun _ => w) (fun _ => J) (fun _ => hJ) S hS g hgW).1 0
  let B := localQuadratic (packet7InitialRadius D) L (fun v => if v = w then 1 else 0)
    (fun _ => (0, 0))
  let C := (L : ℂ)^2 * packet7C3WardInitialDensity D g w
  refine ⟨C * d - (basis _).coord S B, ((hd.const_mul C).sub tendsto_const_nhds).congr' ?_⟩
  have hN : ∀ᶠ N : ℤ in atTop, packet7InitialRadius D ≤ (2 : ℝ)^N := by
    obtain ⟨n, hn⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop
        (packet7InitialRadius D))
    filter_upwards [eventually_ge_atTop (n : ℤ)] with N hN
    apply (hn n le_rfl).trans
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) hN
  filter_upwards [hN, hVL] with N hN hVN
  simp only [Fin.isValue, ite_true]
  rw [packet7C3WardNormalizedMark_zeroTransfer_of_vacuum D g L hL N w hN hVN]
  simp only [map_smul, map_add, smul_eq_mul, Module.Basis.coord_apply]
  rw [← mul_assoc, ← mul_assoc, show C * ((L : ℂ)^2)⁻¹ *
      (packet7C3WardInitialDensity D g w)⁻¹ = 1 by
    dsimp only [C]
    field_simp [Complex.ofReal_ne_zero.mpr hL.ne', hn]]
  change 1 * ((basis _).repr B S + _) - (basis _).repr B S = _
  simp only [one_mul, add_sub_cancel_left]

/-- At zero coupling there are no interacting coefficients and the UV vacuum is one,
so the raw cutoff limit is zero at every period. -/
theorem nativeUVInteractionLimit_zero
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (v : GMT20NativePotential)
    (c L : ℝ) (w : ℤˣ) : NativeUVInteractionLimit P χ v 0 c L w 0 := by
  constructor
  · exact Eventually.of_forall fun N => by
      simp [gmt20NativeUVWeight, gmt20NativeUVVertex, expTrunc_zero, partialWick_one, scalarPart_one]
  · intro S
    have h (N : ℤ) : nativeUVInteractionInsertion P χ v 0 c L w N = 0 := by
      simp only [nativeUVInteractionInsertion, gmt20NativeUVVertex, zero_div, zero_smul,
        map_zero, expTrunc_zero, sub_self, zero_mul, mul_zero, sub_zero,
        LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← logInsertionLinear_apply]
    simp only [h, tendsto_const_nhds]

end TiltedIsing.Impl.Reference.Packet7R1
