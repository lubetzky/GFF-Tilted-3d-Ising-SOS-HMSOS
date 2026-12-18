-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSplitActivity
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTupleBound
import Mathlib.Tactic

/-! # Finite-window absolute mass before extracting the source coefficient -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Matrix MeasureTheory Lozenge Transfer Weak51
open scoped ENNReal

/-- At a finite tuple, amortize the determinant of each active split
patch against the same original paired history. An unmarked window,
or a sourced window with a per-endpoint activity bound, uses the
unscaled connected factorial. -/
theorem vacuumPlanar_windowTupleHistoryMass_le_of_localMass
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData) (j : Fin 2)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (m a : ℝ) (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M c P).2.2 K.weights).det ≠ 0)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w)
      (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w q‖
        ∂(volume.prod volume)) ≤ m)
    {r : ℕ} (P : Fin (r+1) → TorusFirstTreesPlanarInput) (amp : Fin (r+1) → ℂ)
    (hamp : ∀ v, ‖amp v‖ ≤ ∑ c, (if (P v).isRight then a else 1) *
      vacuumPlanarSplitCoefficient Q K.weights c (P v)) :
    let f := physicalVacuumNativeLatticeRow S.family S.member O j
    let A P := ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c P
    let words := vacuumBarePlanarWords P
    let label := firstTreeInputSlotLabel words
    let C : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun i k =>
      f (torusFirstStepModeCoordinates (label i).1 - torusFirstStepModeCoordinates (label k).1)
    (∑' i : VacuumBarePlanarHistory P, ENNReal.ofReal
      ‖((r+1).factorial : ℂ)⁻¹ * (∏ v, amp v) *
        torusFirstStepBBFCoordinateEntry C (firstTreeInputWordFamily words)
          (fun l => !(label l).2) id id (fun _ => 0) ∅ i‖) ≤
      firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support A (vacuumPlanarAbsorbedLine f) P /
        ((r+1).factorial : ℝ≥0∞) := by
  classical
  intro f A
  let words := vacuumBarePlanarWords P
  let label := firstTreeInputSlotLabel words
  let C : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun i k =>
    f (torusFirstStepModeCoordinates (label i).1 - torusFirstStepModeCoordinates (label k).1)
  let entry (i : VacuumBarePlanarHistory P) :=
    torusFirstStepBBFCoordinateEntry C (firstTreeInputWordFamily words)
      (fun l => !(label l).2) id id (fun _ => 0) ∅ i
  let mass := ∑' i, ‖entry i‖
  let trees := ∑ t : {t : Finset (ForestPair (Fin (r+1))) // t ∈ wickSpanningTrees},
    ∏ k : Fin r, firstTreeSupportEdge (vacuumPlanarAbsorbedLine f)
      (P (firstTreeLabelledParent t k)).support (P k.succ).support
  let patch v c := (vacuumPlanarInputPatch L M c (P v)).2.2
  let R v : ℝ := if (P v).isRight then a else 1
  let w v c := R v * vacuumPlanarSplitCoefficient Q K.weights c (P v)
  let det v c := ‖(selectedPatchMatrix (patch v c) K.weights).det‖
  let cost v c := vacuumPlanarPatchGramCost (u := u) (M := m) (patch v c) K.weights B
  have hR (v : Fin (r+1)) : 0 ≤ R v := by
    unfold R
    split
    · exact ha
    · exact zero_le_one
  have hw v c : 0 ≤ w v c := mul_nonneg (hR _) (vacuumPlanarSplitCoefficient_nonneg Q _ _ _)
  have hcost v c : 0 ≤ cost v c := by unfold cost vacuumPlanarPatchGramCost; positivity
  have hmass₀ : 0 ≤ mass := tsum_nonneg fun _ => norm_nonneg _
  have htree (tag : Fin (r+1) → Bool) :
      ENNReal.ofReal mass * (∏ v, ENNReal.ofReal (det v (tag v))) ≤
      (∏ v, ENNReal.ofReal (cost v (tag v))) * trees := by
    have h := vacuumPlanar_bbfTuplePatchMass_of_localMass S.family S.member O j K hK
      u W B hGram L M tag P m hm hlocal hmass
    rw [← ENNReal.ofReal_prod_of_nonneg (fun v _ => norm_nonneg ((selectedPatchMatrix
      (patch v (tag v)) K.weights).det)), ← ENNReal.ofReal_mul hmass₀,
      ← ENNReal.ofReal_prod_of_nonneg (fun v _ => hcost v (tag v))]
    exact h
  have hcancel (v : Fin (r+1)) (c : Bool) :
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
  have hactivity (v : Fin (r+1)) (c : Bool) :
      ENNReal.ofReal (w v c) / ENNReal.ofReal (det v c) * ENNReal.ofReal (cost v c) =
        vacuumPlanarSplitActivity Q K.weights L M B u m a c (P v) := by
    by_cases hz : det v c = 0
    · have hc : vacuumPlanarSplitCoefficient Q K.weights c (P v) = 0 := by
        by_contra hh
        exact (hdet _ _ hh) (norm_eq_zero.mp hz)
      simp [w, hc, vacuumPlanarSplitActivity]
    · have hd : 0 < det v c := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      rw [← ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_mul (div_nonneg (hw v c) hd.le)]
      rfl
  simp_rw [hactivity] at hprod
  have hnorm (i : VacuumBarePlanarHistory P) :
      ‖((r+1).factorial : ℂ)⁻¹ * (∏ v, amp v) * entry i‖ =
        (((r+1).factorial : ℝ)⁻¹ * ∏ v, ‖amp v‖) * ‖entry i‖ := by
    simp only [norm_mul, norm_inv, Complex.norm_natCast, norm_prod]
  change (∑' i : VacuumBarePlanarHistory P, ENNReal.ofReal
    ‖((r+1).factorial : ℂ)⁻¹ * (∏ v, amp v) * entry i‖) ≤ _
  simp_rw [hnorm, ENNReal.ofReal_mul (by positivity : 0 ≤
    (((r+1).factorial : ℝ)⁻¹ * ∏ v, ‖amp v‖)), ENNReal.tsum_mul_left]
  have hsum : (∑' i : VacuumBarePlanarHistory P, ENNReal.ofReal ‖entry i‖) = ENNReal.ofReal mass := by
    have hm' : mass = ∑ i : VacuumBarePlanarHistory P, ‖entry i‖ := tsum_fintype _
    rw [hm', tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  rw [hsum, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_natCast]
  calc
    _ = ENNReal.ofReal mass * ENNReal.ofReal (∏ v, ‖amp v‖) *
        ((r+1).factorial : ℝ≥0∞)⁻¹ := by ac_rfl
    _ ≤ ENNReal.ofReal mass * ENNReal.ofReal (∏ v, ∑ c, w v c) *
        ((r+1).factorial : ℝ≥0∞)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (ENNReal.ofReal_le_ofReal (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun v _ => hamp v)))
        bot_le) bot_le
    _ ≤ _ := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun v _ => Finset.sum_nonneg fun c _ => hw v c)]
      simp_rw [ENNReal.ofReal_sum_of_nonneg (fun c _ => hw _ c)]
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ bot_le
      have hp : (∏ v, A (P v)) * trees =
          firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support A (vacuumPlanarAbsorbedLine f) P := by
        unfold trees firstTreePatternTupleWeight firstTreePatternUnrootedTerm
        rw [Finset.mul_sum]
      rw [← hp]
      exact hprod

end TiltedIsing.Impl.RG.Packet3

