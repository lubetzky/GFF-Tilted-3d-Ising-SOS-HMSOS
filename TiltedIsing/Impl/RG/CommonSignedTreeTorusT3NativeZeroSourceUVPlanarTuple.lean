-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarWeightedOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarAmplitude
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSplitActivity
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTupleBound
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarWeightedOrder
import Mathlib.Tactic

/-! # The independent cutoff-zero planar UV vacuum rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Matrix MeasureTheory Lozenge Transfer Weak51
open scoped ENNReal Classical

noncomputable section

/-- A source-free planar vacuum row in the original planar BBF carrier,
with one connected factorial and the native lattice covariance in the
original site units. The coefficient is evaluated on the plane. -/
@[expose] def physicalT3NativeUVPlanarRow
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (f : HexCoord → ℂ) {k : ℕ}
    (P : Fin (k+1) → TorusFirstTreesPlanarInput) (i : VacuumBarePlanarHistory P) : ℂ :=
  let words := vacuumBarePlanarWords P
  let label := firstTreeInputSlotLabel words
  let C : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun a b =>
    f (torusFirstStepModeCoordinates (label a).1 - torusFirstStepModeCoordinates (label b).1)
  ((k+1).factorial : ℂ)⁻¹ * (∏ v, vacuumPlanarAllocatedAmplitude D β ξ w (P v) []) *
    torusFirstStepBBFCoordinateEntry C (firstTreeInputWordFamily words)
      (fun l => !(label l).2) id id (fun _ => 0) ∅ i

/-- The independently contracted planar tuple has a weighted patch bound
with one endpoint-size reserve per original input and one spatial weight
per selected line. The input amplitudes have empty ordered source lists. -/
theorem physicalT3_nativeUVPlanarTupleMass_of_patchBounds
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants}
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData)
    (K : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights z (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (m σ : ℝ) (hm : 0 ≤ m)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M c P).2.2 K.weights).det ≠ 0)
    (weight : HexCoord → ℝ) (hweight : ∀ x, 0 ≤ weight x)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup F z) O 0 w)
      (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup F z) O 0 w q‖
        ∂(volume.prod volume)) ≤ m)
    {k : ℕ} (P : Fin (k+1) → TorusFirstTreesPlanarInput) :
    let f := physicalVacuumNativeLatticeRow F z O 0
    let A p := ENNReal.ofReal (Real.exp (σ * (p.edges.card : ℝ))) *
      ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m 1 c p
    let ell := vacuumBarePlanarLineWeight P weight
    let row := physicalT3NativeUVPlanarRow D β ξ K.weights f P
    (∑' h : VacuumBarePlanarHistory P, ENNReal.ofReal
      (((∏ v, Real.exp (σ * ((P v).edges.card : ℝ))) * ell h) * ‖row h‖)) ≤
      firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support A
        (vacuumPlanarAbsorbedLine (fun x => (weight x : ℂ) * f x)) P / ((k+1).factorial : ℝ≥0∞) := by
  intro f A ell row
  let size v := Real.exp (σ * ((P v).edges.card : ℝ))
  let amp v := vacuumPlanarAllocatedAmplitude D β ξ K.weights (P v) []
  let words := vacuumBarePlanarWords P
  let label := firstTreeInputSlotLabel words
  let C : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun i k =>
    f (torusFirstStepModeCoordinates (label i).1 - torusFirstStepModeCoordinates (label k).1)
  let entry (i : VacuumBarePlanarHistory P) :=
    torusFirstStepBBFCoordinateEntry C (firstTreeInputWordFamily words)
      (fun l => !(label l).2) id id (fun _ => 0) ∅ i
  let mass := ∑' i, ell i * ‖entry i‖
  let trees := ∑ t : {t : Finset (ForestPair (Fin (k+1))) // t ∈ wickSpanningTrees},
    ∏ j : Fin k, firstTreeSupportEdge (vacuumPlanarAbsorbedLine (fun x => (weight x : ℂ) * f x))
      (P (firstTreeLabelledParent t j)).support (P j.succ).support
  let patch v c := (vacuumPlanarInputPatch L M c (P v)).2.2
  let w v c := size v * vacuumPlanarSplitCoefficient Q K.weights c (P v)
  let det v c := ‖(selectedPatchMatrix (patch v c) K.weights).det‖
  let cost v c := vacuumPlanarPatchGramCost (u := u) (M := m) (patch v c) K.weights B
  have hw v c : 0 ≤ w v c := mul_nonneg (Real.exp_nonneg _) (vacuumPlanarSplitCoefficient_nonneg Q _ _ _)
  have hcost v c : 0 ≤ cost v c := by unfold cost vacuumPlanarPatchGramCost; positivity
  have hmass₀ : 0 ≤ mass := tsum_nonneg fun _ => mul_nonneg (vacuumBarePlanarLineWeight_nonneg _ _ hweight _) (norm_nonneg _)
  have htree (tag : Fin (k+1) → Bool) :
      ENNReal.ofReal mass * (∏ v, ENNReal.ofReal (det v (tag v))) ≤
      (∏ v, ENNReal.ofReal (cost v (tag v))) * trees := by
    have h := vacuumPlanar_bbfTuplePatchMass_of_selectedWeight F z O 0 K hK
      u W B hGram L M tag P m hm weight hweight hlocal hmass
    rw [← ENNReal.ofReal_prod_of_nonneg (fun v _ => norm_nonneg ((selectedPatchMatrix
      (patch v (tag v)) K.weights).det)), ← ENNReal.ofReal_mul hmass₀,
      ← ENNReal.ofReal_prod_of_nonneg (fun v _ => hcost v (tag v))]
    exact h
  have hcancel (v : Fin (k+1)) (c : Bool) :
      ENNReal.ofReal (det v c) * (ENNReal.ofReal (w v c) / ENNReal.ofReal (det v c)) =
        ENNReal.ofReal (w v c) := by
    by_cases hz : vacuumPlanarSplitCoefficient Q K.weights c (P v) = 0
    · simp [w,hz]
    · have hd : 0 < det v c := norm_pos_iff.mpr (hdet (P v) c hz)
      rw [← ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_mul hd.le,
        mul_div_cancel₀ (w v c) hd.ne']
  have hprod := ennreal_mul_prod_split_le (ENNReal.ofReal mass) trees
    (fun v c => ENNReal.ofReal (w v c)) (fun v c => ENNReal.ofReal (det v c))
    (fun v c => ENNReal.ofReal (cost v c)) htree hcancel
  have hactivity (v : Fin (k+1)) (c : Bool) :
      ENNReal.ofReal (w v c) / ENNReal.ofReal (det v c) * ENNReal.ofReal (cost v c) =
        ENNReal.ofReal (size v) * vacuumPlanarSplitActivity Q K.weights L M B u m 1 c (P v) := by
    have hCharge : (if (P v).isRight then (1 : ℝ) else 1) = 1 := by split <;> rfl
    by_cases hz : det v c = 0
    · have hc : vacuumPlanarSplitCoefficient Q K.weights c (P v) = 0 := by
        by_contra hh
        exact (hdet _ _ hh) (norm_eq_zero.mp hz)
      simp [w, hc, vacuumPlanarSplitActivity]
    · have hd : 0 < det v c := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      rw [← ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_mul (div_nonneg (hw v c) hd.le)]
      unfold vacuumPlanarSplitActivity
      rw [hCharge, one_mul, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 1
      unfold w
      rw [mul_div_assoc, mul_assoc]
  simp_rw [hactivity, ← Finset.mul_sum] at hprod
  let X := (∏ v, size v) * ∏ v, ‖amp v‖
  have hAmp : X ≤ ∏ v, ∑ c, w v c := by
    unfold X
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun v _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    intro v _
    simp only [w, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (vacuumPlanar_allocatedAmplitude_norm_le_sum_split Q K.weights (P v) []) (Real.exp_nonneg _)
  have hnorm (i : VacuumBarePlanarHistory P) :
      ((∏ v, size v) * ell i) * ‖row i‖ =
        (X * ((k+1).factorial : ℝ)⁻¹) * (ell i * ‖entry i‖) := by
    change ((∏ v, size v) * ell i) *
      ‖((k+1).factorial : ℂ)⁻¹ * (∏ v, amp v) * entry i‖ = _
    simp only [norm_mul, norm_inv, Complex.norm_natCast, norm_prod, X]
    ring
  change (∑' i : VacuumBarePlanarHistory P, ENNReal.ofReal (((∏ v, size v) * ell i) * ‖row i‖)) ≤ _
  have hX : 0 ≤ X := by unfold X; positivity
  have hFac : 0 < ((k+1).factorial : ℝ) := by positivity
  simp_rw [hnorm, ENNReal.ofReal_mul (mul_nonneg hX (inv_nonneg.mpr hFac.le)), ENNReal.tsum_mul_left]
  have hsum : (∑' i : VacuumBarePlanarHistory P, ENNReal.ofReal (ell i * ‖entry i‖)) =
      ENNReal.ofReal mass := by
    rw [show mass = ∑ i : VacuumBarePlanarHistory P, ell i * ‖entry i‖ from tsum_fintype _,
      tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        mul_nonneg (vacuumBarePlanarLineWeight_nonneg _ _ hweight i) (norm_nonneg _))]
  have hTree : (∏ v, A (P v)) * trees =
      firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support A
        (vacuumPlanarAbsorbedLine (fun x => (weight x : ℂ) * f x)) P := by
    unfold trees firstTreePatternTupleWeight firstTreePatternUnrootedTerm
    rw [Finset.mul_sum]
  rw [hsum, ENNReal.ofReal_mul hX, ENNReal.ofReal_inv_of_pos hFac, ENNReal.ofReal_natCast,
    ← hTree, div_eq_mul_inv]
  calc
    _ = (ENNReal.ofReal mass * ENNReal.ofReal X) * ((k+1).factorial : ℝ≥0∞)⁻¹ := by ac_rfl
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ bot_le
      apply (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hAmp) bot_le).trans
      rw [ENNReal.ofReal_prod_of_nonneg (fun v _ => Finset.sum_nonneg fun c _ => hw v c)]
      simp_rw [ENNReal.ofReal_sum_of_nonneg (fun c _ => hw _ c)]
      exact hprod

end

end TiltedIsing.Impl.RG.Packet3
