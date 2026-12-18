-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceOutputExhaustion
import Mathlib.Tactic

/-! # Absolute outer marked coefficients on every finite input window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge
open scoped ENNReal

/-- The bounds on the output polynomials control the positive
series of the original outer tuples. The absolute value is taken
before summing the outer tuples, including at field degree zero and
with coincident marks. -/
theorem vacuumPlanar_outerMarkedAbsoluteSeries_le_of_outputBounds
    [LinearOrder FieldOccurrence] {ι : Type*} {C : FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (y : ι) (a c : {x : ℝ // 0 < x}) (ρ : NNReal) (B : ℝ≥0∞)
    (hbound : ∀ n (root : FieldOccurrence),
      (∑' i : FirstTreeInputTupleIndex FirstSourceCombinedInput,
        ∑' m : FirstBulkSourceMultiIndex, ∑ U : Finset (Fin (2*n)),
          let S := U.image (firstTreeWindowOutput sites n)
          if root ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
            (‖(monomialBasis n).coord U (movingSourceTupleTaylor Q K.weights m i •
              movingFirstSourceUnitTerm L T K y (firstTreeWindowSite sites n) i)‖ *
              c.val ^ U.card * (ρ : ℝ) ^ firstBulkSourceDegree m *
              Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m)))
          else 0) ≤ B)
    : firstBulkSourceMarkedAbsoluteSeries (movingFirstStepMarkedTuple Q K L T sites y) a c ρ ≤ B := by
  classical
  unfold firstBulkSourceMarkedAbsoluteSeries
  refine iSup_le fun root => ?_
  let X := movingFirstStepMarkedTuple Q K L T sites y
  let term (i : FirstTreeInputTupleIndex FirstSourceCombinedInput)
      (S : Finset FieldOccurrence) (m : FirstBulkSourceMultiIndex) :=
    if root ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
      (‖X i S m‖ * c.val ^ S.card * (ρ : ℝ) ^ firstBulkSourceDegree m *
        Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m))) else 0
  change (∑' i, ∑' S, ∑' m, term i S m) ≤ B
  rw [ENNReal.tsum_comm]
  apply ENNReal.summable.tsum_le_of_sum_le
  intro A
  let n := firstTreeSupportWindowSize sites (A.biUnion id)
  let valid := A.filter FirstTreePhysicalSupport
  have hvalid (S : Finset FieldOccurrence) (hS : S ∈ valid) :
      S ⊆ firstTreeWindowSupport sites n := by
    obtain ⟨hSA, hp⟩ := Finset.mem_filter.mp hS
    have hle : firstTreeSupportWindowSize sites S ≤ n :=
      Finset.sup_mono (fun x hx => Finset.mem_biUnion.mpr ⟨S, hSA, hx⟩)
    intro x hx
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp
      (firstTreePhysicalSupport_subset_window sites S hp hx)
    exact Finset.mem_image.mpr ⟨firstTreeOutputIndex (Fin.castLE hle) j, Finset.mem_univ _,
      (firstTreeWindowOutput_extend sites hle j).trans hj⟩
  have hinj : Set.InjOn (firstTreeWindowLabels sites n) (↑valid : Set (Finset FieldOccurrence)) := by
    intro S hS V hV he
    have hs := firstTreeWindowLabels_image sites n S (hvalid S hS)
    rw [he] at hs
    exact hs.symm.trans (firstTreeWindowLabels_image sites n V (hvalid V hV))
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine le_trans ?_ (hbound n root)
  apply ENNReal.tsum_le_tsum
  intro i
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply ENNReal.tsum_le_tsum
  intro m
  let localTerm (U : Finset (Fin (2*n))) : ℝ≥0∞ :=
    let S := U.image (firstTreeWindowOutput sites n)
    if root ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
      (‖(monomialBasis n).coord U (movingSourceTupleTaylor Q K.weights m i •
        movingFirstSourceUnitTerm L T K y (firstTreeWindowSite sites n) i)‖ *
        c.val ^ U.card * (ρ : ℝ) ^ firstBulkSourceDegree m *
        Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m))) else 0
  change (∑ S ∈ A, term i S m) ≤ ∑ U, localTerm U
  calc
    _ = ∑ S ∈ valid, term i S m := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S hS
      by_cases hp : FirstTreePhysicalSupport S
      · simp only [hp, ite_true]
      · simp [term, X, movingFirstStepMarkedTuple, hp]
    _ ≤ ∑ S ∈ valid, localTerm (firstTreeWindowLabels sites n S) := by
      apply Finset.sum_le_sum
      intro S hS
      have him := firstTreeWindowLabels_image sites n S (hvalid S hS)
      have hcard : (firstTreeWindowLabels sites n S).card = S.card := by
        rw [← Finset.card_image_of_injective _ (firstTreeWindowOutput_injective sites n), him]
      dsimp only [localTerm, term]
      rw [him, hcard]
      by_cases hm : m = 0
      · simp [X, movingFirstStepMarkedTuple, hm]
      · rw [norm_movingFirstStepMarkedTuple_of_window Q K L T sites y i S m hm n (hvalid S hS)]
    _ = ∑ U ∈ valid.image (firstTreeWindowLabels sites n), localTerm U :=
      (Finset.sum_image hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bot_le)

/-- The outer marked coefficient majorant keeps the absolute
values of the summands before imposing any finite input window. -/
@[expose] noncomputable def vacuumPlanarOuterMarkedEnvelope
    [LinearOrder FieldOccurrence] {ι : Type*} {C : FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (y : ι)
    (S : Finset FieldOccurrence) (m : FirstBulkSourceMultiIndex) : ℂ :=
  ((∑' i, ENNReal.ofReal ‖movingFirstStepMarkedTuple Q K L T sites y i S m‖).toReal : ℂ)

private theorem vacuumPlanar_markedAbsWeight_pos
    (c : {x : ℝ // 0 < x}) {ρ : NNReal} (hρ : 0 < ρ)
    (S : Finset FieldOccurrence) (m : FirstBulkSourceMultiIndex)
    (a : ℝ) :
    0 < c.val ^ S.card * (ρ : ℝ) ^ firstBulkSourceDegree m *
      Real.exp (a * anchoredTreeLength (firstBulkSourceMarkedSupport S m)) := by
  exact mul_pos (mul_pos (pow_pos c.property _) (pow_pos (show 0 < (ρ : ℝ) from hρ) _))
    (Real.exp_pos _)

/-- The positive outer marked envelope has the same anchored budget
as the absolute original tuple series. It dominates the physical
marked Taylor coefficient on every restricted input window. -/
theorem vacuumPlanarOuterMarkedEnvelope_bounds_of_absoluteSeries
    [LinearOrder FieldOccurrence] {ι : Type*} {C : FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (y : ι) (a c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (habs : firstBulkSourceMarkedAbsoluteSeries (movingFirstStepMarkedTuple Q K L T sites y)
      a c ρ ≤ B) :
    let E := vacuumPlanarOuterMarkedEnvelope Q K L T sites y
    firstBulkSourceMarkedNorm E a c ρ ≤ B ∧
      ∀ S m window, ‖movingFirstStepMarkedWindowCoefficient Q K L T sites y S m window‖ ≤ ‖E S m‖ := by
  classical
  intro E
  let X := movingFirstStepMarkedTuple Q K L T sites y
  have hE S m : ‖E S m‖ = (∑' i, ENNReal.ofReal ‖X i S m‖).toReal := by
    simp only [E, vacuumPlanarOuterMarkedEnvelope, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg, X]
  let weight S m := c.val ^ S.card * (ρ : ℝ) ^ firstBulkSourceDegree m *
    Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m))
  have hw S m : 0 < weight S m := vacuumPlanar_markedAbsWeight_pos c hρ S m a.val
  let term (root : FieldOccurrence) i (S : Finset FieldOccurrence) (m : FirstBulkSourceMultiIndex) :=
    if root ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal (‖X i S m‖ * weight S m) else 0
  have hroot root : (∑' S, ∑' m, ∑' i, term root i S m) ≤ B := by
    calc
      _ = ∑' i, ∑' S, ∑' m, term root i S m := by
        calc
          _ = ∑' S, ∑' i, ∑' m, term root i S m :=
            tsum_congr (fun _ => ENNReal.tsum_comm)
          _ = _ := ENNReal.tsum_comm
      _ ≤ _ := by
        have h := (le_iSup (fun root : FieldOccurrence => ∑' i, ∑' S, ∑' m,
          if root ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
            (‖X i S m‖ * c.val ^ S.card * (ρ : ℝ) ^ firstBulkSourceDegree m *
              Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m))) else 0)
          root).trans habs
        simpa only [term, weight, mul_assoc] using h
  have hterm root S m (hx : root ∈ firstBulkSourceMarkedSupport S m) :
      (∑' i, term root i S m) = (∑' i, ENNReal.ofReal ‖X i S m‖) *
        ENNReal.ofReal (weight S m) := by
    simp only [term, hx, ite_true, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.tsum_mul_right]
  constructor
  · unfold firstBulkSourceMarkedNorm
    apply iSup_le
    intro root
    apply le_trans _ (hroot root)
    apply ENNReal.tsum_le_tsum
    intro S
    apply ENNReal.tsum_le_tsum
    intro m
    by_cases hx : root ∈ firstBulkSourceMarkedSupport S m
    · rw [if_pos hx, hterm root S m hx]
      rw [show ‖E S m‖ * c.val ^ S.card * (ρ : ℝ) ^ firstBulkSourceDegree m *
        Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m)) =
          ‖E S m‖ * weight S m from by unfold weight; ring,
        ENNReal.ofReal_mul (norm_nonneg _), hE]
      exact mul_le_mul_of_nonneg_right ENNReal.ofReal_toReal_le bot_le
    · simp only [term, hx, ite_false, tsum_zero, le_refl]
  · intro S m window
    by_cases hz : m = 0
    · simp [movingFirstStepMarkedWindowCoefficient, hz]
    have hne : (firstBulkSourceMarkedSupport S m).Nonempty := by
      obtain ⟨e,he⟩ := Finsupp.support_nonempty_iff.mpr hz
      refine ⟨firstTreePlanarOccurrence (blackVertex e.1), ?_⟩
      exact (mem_firstBulkSourceMarkedSupport _ _ _).mpr
        (Or.inr ⟨e,Finsupp.mem_support_iff.mp he,by simp [firstBulkSourceEdgeOccurrences]⟩)
    obtain ⟨root,hx⟩ := hne
    have hf : (∑' i, ENNReal.ofReal ‖X i S m‖) ≠ ⊤ := by
      have hle := (ENNReal.le_tsum (f := fun m => ∑' i, term root i S m) m).trans
        (ENNReal.le_tsum (f := fun S => ∑' m, ∑' i, term root i S m) S)
      have ht := ne_top_of_le_ne_top hB (hle.trans (hroot root))
      rw [hterm root S m hx] at ht
      intro he
      rw [he, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (hw S m)).ne'] at ht
      exact ht rfl
    rw [hE, movingFirstStepMarkedWindowCoefficient_eq_tsum]
    apply ENNReal.ofReal_le_iff_le_toReal hf |>.mp
    let row (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :=
      if ∀ v, firstTreePatchSupport (firstSourceCombinedData L T (i.2 v)).2.2 ⊆ window then
        X i S m else 0
    have hr : ENNReal.ofReal ‖∑' i, row i‖ ≤ ∑' i, ENNReal.ofReal ‖row i‖ := by
      simpa only [ofReal_norm] using (enorm_tsum_le_tsum_enorm (f := row))
    apply hr.trans
    exact ENNReal.tsum_le_tsum (fun i => by unfold row; split <;> simp)

end TiltedIsing.Impl.RG.Packet3

