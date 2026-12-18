-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSplitActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRooting
import Mathlib.Tactic

/-! # Rooted tuple bounds with the actual split activities -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Matrix MeasureTheory Lozenge Transfer Weak51
open scoped ENNReal

private theorem ennreal_mul_prod_split_le {V : Type*} [Fintype V]
    (H T : ℝ≥0∞) (amp det cost : V → Bool → ℝ≥0∞)
    (h : ∀ tag : V → Bool, H * ∏ v, det v (tag v) ≤ (∏ v, cost v (tag v)) * T)
    (he : ∀ v c, det v c * (amp v c / det v c) = amp v c) :
    H * (∏ v, ∑ c, amp v c) ≤
      (∏ v, ∑ c, (amp v c / det v c) * cost v c) * T := by
  classical
  rw [Fintype.prod_sum, Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro tag _
  calc
    _ = (H * ∏ v, det v (tag v)) * ∏ v, amp v (tag v) / det v (tag v) := by
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      simp only [he]
    _ ≤ ((∏ v, cost v (tag v)) * T) * ∏ v, amp v (tag v) / det v (tag v) :=
      mul_le_mul_of_nonneg_right (h tag) bot_le
    _ = _ := by rw [Finset.prod_mul_distrib]; ac_rfl

/-- The original bare tuple, after paying the one common two-mark
factor, has a rooted tuple bound with the literal thin and fat
activities and the small free-edge reserve. -/
theorem physicalVacuumBarePlanarCutoff_tupleBound_of_localMass
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData) (j : Fin 2)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (m a : ℝ) (hm : 0 ≤ m) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M c P).2.2 K.weights).det ≠ 0)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w)
      (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w q‖
        ∂(volume.prod volume)) ≤ m)
    (e : Fin 2 → CoefficientRgEdge) (r : ℕ) (owner : Fin 2 → Fin (r+1))
    (p : VacuumPlanarTuple T e owner) :
    let f := physicalVacuumNativeLatticeRow S.family S.member O j
    let A P := ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c P
    (∑' h : VacuumBarePlanarHistory p.val.1, ENNReal.ofReal
      ‖((a ^ 2 : ℝ) : ℂ) * physicalVacuumBarePlanarCutoffRow D β ξ K.weights S O e owner p h j‖) ≤
      firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support A (vacuumPlanarAbsorbedLine f) p.val.1 /
        ((r+1).factorial : ℝ≥0∞) := by
  classical
  intro f A
  let P := p.val.1
  let marks := vacuumLiftedSourceEdge T e p.val.2
  let amp v := vacuumPlanarAllocatedAmplitude D β ξ K.weights (P v) (sourceAllocatedDirections owner marks v)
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
  have hR (v : Fin (r+1)) : 0 ≤ R v := by unfold R; split <;> positivity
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
  have hamps : a ^ 2 * (∏ v, ‖amp v‖) ≤ ∏ v, ∑ c, w v c := by
    have hsmall := vacuumPlanar_allocatedAmplitude_prod_le_of_freeReserve D β ξ K.weights P owner marks ha ha₁
    have hs := (le_div_iff₀ (sq_pos_of_pos ha)).mp hsmall
    rw [mul_comm] at hs
    exact hs.trans (Finset.prod_le_prod₀ (s := Finset.univ) (fun v _ => mul_nonneg (hR _) (norm_nonneg _))
      (fun v _ => by
        simp only [w, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (vacuumPlanar_allocatedAmplitude_norm_le_sum_split Q K.weights (P v)
            (sourceAllocatedDirections owner marks v)) (hR v)))
  have hnorm (i : VacuumBarePlanarHistory P) :
      ‖((a ^ 2 : ℝ) : ℂ) * physicalVacuumBarePlanarCutoffRow D β ξ K.weights S O e owner p i j‖ =
        (a ^ 2 * (∏ v, ‖amp v‖)) * ((2 : ℝ)⁻¹ * (((r+1).factorial : ℝ)⁻¹)) * ‖entry i‖ := by
    change ‖((a ^ 2 : ℝ) : ℂ) * (((Nat.factorial 2 : ℕ) : ℂ)⁻¹ *
      (((r+1).factorial : ℕ) : ℂ)⁻¹ * (∏ v, amp v) * entry i)‖ = _
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg a),
      norm_inv, Complex.norm_natCast, norm_prod, Nat.factorial_two, Nat.cast_ofNat, Complex.norm_two]
    ring
  simp_rw [hnorm, ENNReal.ofReal_mul (by positivity : 0 ≤ (a ^ 2 * (∏ v, ‖amp v‖)) *
    ((2 : ℝ)⁻¹ * (((r+1).factorial : ℝ)⁻¹))), ENNReal.tsum_mul_left]
  have hsum : (∑' i : VacuumBarePlanarHistory P, ENNReal.ofReal ‖entry i‖) = ENNReal.ofReal mass := by
    have hm' : mass = ∑ i : VacuumBarePlanarHistory P, ‖entry i‖ := tsum_fintype _
    rw [hm', tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  rw [hsum]
  have hfac : ENNReal.ofReal ((2 : ℝ)⁻¹ * (((r+1).factorial : ℝ)⁻¹)) ≤
      ((r+1).factorial : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (r+1).factorial), ENNReal.ofReal_natCast]
    exact mul_le_of_le_one_left bot_le (by norm_num)
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ a ^ 2 * ∏ v, ‖amp v‖)]
  calc
    _ = (ENNReal.ofReal mass * ENNReal.ofReal (a ^ 2 * ∏ v, ‖amp v‖)) *
        ENNReal.ofReal ((2 : ℝ)⁻¹ * (((r+1).factorial : ℝ)⁻¹)) := by ac_rfl
    _ ≤ (ENNReal.ofReal mass * ENNReal.ofReal (∏ v, ∑ c, w v c)) *
        ((r+1).factorial : ℝ≥0∞)⁻¹ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hamps) bot_le) hfac bot_le bot_le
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

