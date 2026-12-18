-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterCoordinates
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterTupleTaylor
import Mathlib.Tactic

/-! # Sum the labelled connected outer coefficients at each retained support -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge

/-- For a nonempty labelled subword, the marked connected orders on the
fixed input window sum to the marked outer window coordinate. The
restriction is on each original patch support, and the factor for
repeated labels is the one from the ordered source Taylor readout. -/
theorem vacuumPlanarSpatial_outerMarked_hasSum_coord_of_doubleSummable
    [LinearOrder FieldOccurrence] {I : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (S : Finset FieldOccurrence) (W : Finset HexVertex) (d : ℕ)
    (hS : S ⊆ firstTreeWindowSupport sites d) {R : ℝ} (hR : 0 < R)
    (hsum : ∀ J, MovingFirstStepSourceDoubleSummable Q K L M sites z R J)
    {J : Finset CoefficientRgEdge} {n : ℕ} (hn : n ≠ 0) (e : Fin n → J) :
    let m := coefficientRgSourceTupleMultiIndex e
    let k (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :=
      if ∀ v, firstTreePatchSupport (firstSourceCombinedData L M (i.2 v)).2.2 ⊆ W then
        coefficientRgSourceTaylorReadout
            (fun A : CoefficientRgFiniteSource J =>
              ∏ v, movingFirstSourceCoefficient Q K.weights J A (i.2 v)) e *
          movingSourceUnitSignedWindowCoefficient L M K z sites d i S
      else 0
    HasSum (fun r => ∑' a : Fin (r+1) → FirstSourceCombinedInput, k ⟨r,a⟩)
      (vacuumPlanarTaylorMultiplicity e * movingFirstStepMarkedWindowCoefficient Q K L M sites z S m W) := by
  classical
  intro m k
  have hm : m ≠ 0 := by
    intro h
    have he := congrArg (fun m : FirstBulkSourceMultiIndex => m.toMultiset.card) h
    simp [m, coefficientRgSourceTupleMultiIndex, Multiset.toFinsupp_toMultiset, hn] at he
  let d₀ := firstTreeSupportWindowSize sites S
  let X i := (monomialBasis d₀).coord (firstTreeWindowLabels sites d₀ S)
    (movingFirstSourceUnitTerm L M K z (firstTreeWindowSite sites d₀) i)
  let A : m.support → ℂ := fun _ => ((R / 2 : ℝ) : ℂ)
  let u := mvMonomialValue (movingSourceExtend m.support A) m
  have hA (e : m.support) : ‖A e‖ < R := by
    rw [show A e = ((R/2 : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hR)]
    exact half_lt_self hR
  have hu : u ≠ 0 := by
    unfold u mvMonomialValue Finsupp.prod
    apply Finset.prod_ne_zero_iff.mpr
    intro e he
    change movingSourceExtend m.support A e ^ m e ≠ 0
    rw [show movingSourceExtend m.support A e = A ⟨e, he⟩ by
      simp only [movingSourceExtend, dite_eq_left he]]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (half_pos hR).ne')
  have hp := firstTreeWindowSupport_physical sites d S hS
  have hbase := (((hsum m.support) A hA S hp).prod_symm.prod_factor m).mul_right u⁻¹
  have hterm : Summable (fun i => movingSourceTupleTaylor Q K.weights m i * X i) := by
    apply hbase.congr
    intro i
    change movingSourceDoubleTerm Q K L M sites z m.support A S (i, m) * u⁻¹ = _
    simp only [movingSourceDoubleTerm, hm, ite_false]
    change movingSourceTupleTaylor Q K.weights m i * u * X i * u⁻¹ =
      movingSourceTupleTaylor Q K.weights m i * X i
    rw [mul_right_comm _ (X i) (u⁻¹), mul_assoc (movingSourceTupleTaylor Q K.weights m i),
      mul_inv_cancel₀ hu, mul_one]
  have hsigned (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :
      movingSourceUnitSignedWindowCoefficient L M K z sites d i S =
        initialEndpoint_supportSign sites S * X i := by
    rw [← movingSourceUnitSignedWindowCoefficient_independent L M K z sites sites d₀ d i S
      (firstTreePhysicalSupport_subset_window sites S hp) hS]
    unfold movingSourceUnitSignedWindowCoefficient
    have he := initialEndpoint_windowInteraction_coordinate sites d₀
      (movingFirstSourceUnitTerm L M K z (firstTreeWindowSite sites d₀) i)
      (firstTreeWindowLabels sites d₀ S)
    rw [firstTreeWindowLabels_image sites d₀ S (firstTreePhysicalSupport_subset_window sites S hp)] at he
    exact he.trans (mul_comm _ _)
  let row (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :=
    if ∀ v, firstTreePatchSupport (firstSourceCombinedData L M (i.2 v)).2.2 ⊆ W then
      movingSourceTupleTaylor Q K.weights m i *
        movingSourceUnitSignedWindowCoefficient L M K z sites d i S
    else 0
  have hrow : Summable row := by
    apply Summable.of_norm_bounded (hterm.norm.mul_left ‖initialEndpoint_supportSign sites S‖)
    intro i
    unfold row
    split_ifs with h
    · rw [hsigned, ← mul_left_comm, norm_mul]
    · rw [norm_zero]
      positivity
  have hk (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :
      vacuumPlanarTaylorMultiplicity e * row i = k i := by
    simp only [k, row, vacuumPlanarSpatial_outerTuple_labelledTaylor Q K.weights J i hn e]
    split_ifs
    · change _ * (movingSourceTupleTaylor Q K.weights m i * _) = _
      rw [mul_left_comm, ← mul_assoc]
    · rw [mul_zero]
  have hK : Summable k := (hrow.mul_left _).congr hk
  have h := hK.hasSum.sigma (fun r => (hK.sigma_factor r).hasSum)
  have he : ∑' i, k i = vacuumPlanarTaylorMultiplicity e *
      movingFirstStepMarkedWindowCoefficient Q K L M sites z S m W := by
    rw [vacuumPlanarSpatial_markedWindow_eq_signedCoordinates Q K L M sites z S W d hS m hm,
      ← tsum_mul_left]
    exact tsum_congr fun i => (hk i).symm
  exact he ▸ h

end TiltedIsing.Impl.RG.Packet3

