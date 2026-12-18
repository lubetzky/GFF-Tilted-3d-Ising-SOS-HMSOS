-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumBareLength
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTupleBound
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTreeLength

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSplitActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRooting
import Mathlib.Tactic

/-! # Rooted tuple bounds with the actual split activities -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Matrix MeasureTheory Lozenge Transfer Weak51
open scoped ENNReal

private theorem vacuumPlanar_sqrt_sum_le {I : Type*} (S : Finset I) (f : I → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    Real.sqrt (∑ i ∈ S,f i) ≤ ∑ i ∈ S,Real.sqrt (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (vacuumPlanar_sqrt_add_le (hf i) (Finset.sum_nonneg fun j _ => hf j)).trans (add_le_add_right ih _)

/-- The weighted mass on a complete bare tuple retains both its
inter-vertex line lengths and the chosen internal connecting lengths.
The patch determinant is entirely on the same absorbed covariance. -/
theorem physicalVacuumBarePlanarCutoff_weightedTupleBound_of_localMass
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
    (internal : TorusFirstTreesPlanarInput → ℝ) (hInternal : ∀ P, 0 ≤ internal P)
    {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (e : Fin 2 → CoefficientRgEdge) (r : ℕ) (owner : Fin 2 → Fin (r+1))
    (p : VacuumPlanarTuple T e owner) :
    let f := physicalVacuumNativeLatticeRow S.family S.member O j
    let weight P := Real.exp (κ * Real.sqrt (s * internal P))
    let A P := (∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c P) * ENNReal.ofReal (weight P)
    let fw (x : HexCoord) := (firstIntegrationSpatialWeight (κ * Real.sqrt s) x : ℂ) * f x
    let length (h : VacuumBarePlanarHistory p.val.1) := (∑ v, internal (p.val.1 v)) + vacuumPlanarBareLineLength p.val.1 h
    (∑' h : VacuumBarePlanarHistory p.val.1, ENNReal.ofReal
      ‖(((a ^ 2) * Real.exp (κ * Real.sqrt (s * length h)) : ℝ) : ℂ) *
        physicalVacuumBarePlanarCutoffRow D β ξ K.weights S O e owner p h j‖) ≤
      firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support A (vacuumPlanarAbsorbedLine fw) p.val.1 /
        ((r+1).factorial : ℝ≥0∞) := by
  classical
  intro f weight A fw length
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
  let Cw : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun i k =>
    fw (torusFirstStepModeCoordinates (label i).1 - torusFirstStepModeCoordinates (label k).1)
  let weighted (i : VacuumBarePlanarHistory P) :=
    vacuumPlanarWeightedBBFMass C Cw (firstTreeInputWordFamily words) (fun l => !(label l).2) i
  let mass := ∑' i, weighted i
  let trees := ∑ t : {t : Finset (ForestPair (Fin (r+1))) // t ∈ wickSpanningTrees},
    ∏ k : Fin r, firstTreeSupportEdge (vacuumPlanarAbsorbedLine fw)
      (P (firstTreeLabelledParent t k)).support (P k.succ).support
  let patch v c := (vacuumPlanarInputPatch L M c (P v)).2.2
  let R v : ℝ := if (P v).isRight then a else 1
  let w v c := (weight (P v) * R v) * vacuumPlanarSplitCoefficient Q K.weights c (P v)
  let det v c := ‖(selectedPatchMatrix (patch v c) K.weights).det‖
  let cost v c := vacuumPlanarPatchGramCost (u := u) (M := m) (patch v c) K.weights B
  have hR (v : Fin (r+1)) : 0 ≤ R v := by unfold R; split <;> positivity
  have hw v c : 0 ≤ w v c := mul_nonneg (mul_nonneg (Real.exp_nonneg _) (hR _)) (vacuumPlanarSplitCoefficient_nonneg Q _ _ _)
  have hcost v c : 0 ≤ cost v c := by unfold cost vacuumPlanarPatchGramCost; positivity
  have hweighted (i : VacuumBarePlanarHistory P) : 0 ≤ weighted i := by
    unfold weighted vacuumPlanarWeightedBBFMass
    positivity
  have hmass₀ : 0 ≤ mass := tsum_nonneg hweighted
  have htree (tag : Fin (r+1) → Bool) :
      ENNReal.ofReal mass * (∏ v, ENNReal.ofReal (det v (tag v))) ≤
      (∏ v, ENNReal.ofReal (cost v (tag v))) * trees := by
    have h := vacuumPlanar_bbfWeightedTuplePatchMass_of_localMass S.family S.member O j K hK
      u W B hGram L M tag P fw m hm hlocal hmass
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
        vacuumPlanarSplitActivity Q K.weights L M B u m a c (P v) * ENNReal.ofReal (weight (P v)) := by
    by_cases hz : det v c = 0
    · have hc : vacuumPlanarSplitCoefficient Q K.weights c (P v) = 0 := by
        by_contra hh
        exact (hdet _ _ hh) (norm_eq_zero.mp hz)
      simp [w, hc, vacuumPlanarSplitActivity]
    · have hd : 0 < det v c := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      rw [← ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_mul (div_nonneg (hw v c) hd.le)]
      let coeff := vacuumPlanarSplitCoefficient Q K.weights c (P v)
      have hcost₀ : 0 ≤ (R v * coeff) / det v c * cost v c :=
        mul_nonneg (div_nonneg (mul_nonneg (hR _) (vacuumPlanarSplitCoefficient_nonneg Q _ _ _)) hd.le)
          (hcost _ _)
      change ENNReal.ofReal ((weight (P v) * R v * coeff) / det v c * cost v c) =
        ENNReal.ofReal ((R v * coeff) / det v c * cost v c) * ENNReal.ofReal (weight (P v))
      rw [← ENNReal.ofReal_mul hcost₀]
      congr 1
      ring
  have hAeq (v : Fin (r+1)) :
      (∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c (P v) * ENNReal.ofReal (weight (P v))) =
        A (P v) := by unfold A; exact (Finset.sum_mul ..).symm
  simp_rw [hactivity, hAeq] at hprod
  let U := ∏ v, weight (P v)
  have hU : 0 ≤ U := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  have hamps : U * (a ^ 2 * (∏ v, ‖amp v‖)) ≤ ∏ v, ∑ c, w v c := by
    have hsmall := vacuumPlanar_allocatedAmplitude_prod_le_of_freeReserve D β ξ K.weights P owner marks ha ha₁
    have hs := (le_div_iff₀ (sq_pos_of_pos ha)).mp hsmall
    rw [mul_comm] at hs
    have hA (v : Fin (r+1)) :
        R v * ‖amp v‖ ≤ R v * ∑ c, vacuumPlanarSplitCoefficient Q K.weights c (P v) :=
      mul_le_mul_of_nonneg_left
        (vacuumPlanar_allocatedAmplitude_norm_le_sum_split Q K.weights (P v)
          (sourceAllocatedDirections owner marks v)) (hR v)
    calc
      _ ≤ U * ∏ v, R v * ∑ c, vacuumPlanarSplitCoefficient Q K.weights c (P v) :=
        mul_le_mul_of_nonneg_left (hs.trans (Finset.prod_le_prod₀
          (fun v _ => mul_nonneg (hR v) (norm_nonneg _)) (fun v _ => hA v))) hU
      _ = _ := by
        unfold U w
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro v _
        rw [← Finset.mul_sum, mul_assoc]
  have hline (i : VacuumBarePlanarHistory P) :
      Real.exp (κ * Real.sqrt (s * length i)) * ‖entry i‖ ≤ U * weighted i := by
    have h := vacuumPlanar_bareLineLength_weight_le_weightedBBFMass P i f hκ hs
    change Real.exp (κ * Real.sqrt (s * vacuumPlanarBareLineLength P i)) * ‖entry i‖ ≤ weighted i at h
    have hsum := vacuumPlanar_sqrt_sum_le (Finset.univ : Finset (Fin (r+1)))
      (fun v => s * internal (P v)) (fun v => mul_nonneg hs (hInternal _))
    rw [← Finset.mul_sum] at hsum
    have hlen : 0 ≤ s * vacuumPlanarBareLineLength P i := by
      apply mul_nonneg hs
      unfold vacuumPlanarBareLineLength
      exact vacuumPlanarContractionLength_nonneg _ _ (fun _ _ => Real.sqrt_nonneg _)
    let A := Real.exp (κ * Real.sqrt (s * vacuumPlanarBareLineLength P i))
    have hexp : Real.exp (κ * Real.sqrt (s * length i)) ≤ U * A := by
      unfold A U weight
      rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, ← mul_add]
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hκ
      unfold length
      rw [mul_add]
      exact (vacuumPlanar_sqrt_add_le (mul_nonneg hs (Finset.sum_nonneg fun v _ => hInternal _)) hlen).trans
        (add_le_add_left hsum _)
    exact ((mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans_eq (mul_assoc _ _ _)).trans
      (mul_le_mul_of_nonneg_left h hU)
  let fac : ℝ := (2 : ℝ)⁻¹ * (((r+1).factorial : ℝ)⁻¹)
  let amps : ℝ := U * (a ^ 2 * ∏ v, ‖amp v‖)
  have hnorm (i : VacuumBarePlanarHistory P) :
      ‖(((a ^ 2) * Real.exp (κ * Real.sqrt (s * length i)) : ℝ) : ℂ) *
        physicalVacuumBarePlanarCutoffRow D β ξ K.weights S O e owner p i j‖ ≤
        (amps * fac) * weighted i := by
    change ‖(((a^2) * Real.exp (κ * Real.sqrt (s * length i)) : ℝ) : ℂ) *
      (((Nat.factorial 2 : ℕ) : ℂ)⁻¹ * (((r+1).factorial : ℕ) : ℂ)⁻¹ * (∏ v, amp v) * entry i)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp only [norm_mul, norm_inv, Complex.norm_natCast, norm_prod, Nat.factorial_two, Nat.cast_ofNat, Complex.norm_two]
    have hnonneg : 0 ≤ a^2 * fac * ∏ v, ‖amp v‖ := by unfold fac; positivity
    refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left (hline i) hnonneg).trans_eq ?_)
    · unfold fac
      ring
    · unfold amps
      ring
  have hsum :
      (∑' i : VacuumBarePlanarHistory P, ENNReal.ofReal ((amps * fac) * weighted i)) =
        ENNReal.ofReal (amps * fac) * ENNReal.ofReal mass := by
    have hnonneg : 0 ≤ amps * fac := by unfold amps fac; positivity
    simp_rw [ENNReal.ofReal_mul hnonneg, ENNReal.tsum_mul_left]
    congr 1
    rw [show mass = ∑ i : VacuumBarePlanarHistory P, weighted i from tsum_fintype _, tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hweighted i)]
  refine (ENNReal.tsum_le_tsum (fun i => ENNReal.ofReal_le_ofReal (hnorm i))).trans ?_
  rw [hsum]
  have hfac : ENNReal.ofReal ((2 : ℝ)⁻¹ * (((r+1).factorial : ℝ)⁻¹)) ≤
      ((r+1).factorial : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (r+1).factorial), ENNReal.ofReal_natCast]
    exact mul_le_of_le_one_left bot_le (by norm_num)
  have hA₀ : 0 ≤ amps := by unfold amps; positivity
  rw [ENNReal.ofReal_mul hA₀]
  calc
    _ = (ENNReal.ofReal mass * ENNReal.ofReal amps) *
        ENNReal.ofReal fac := by ac_rfl
    _ ≤ (ENNReal.ofReal mass * ENNReal.ofReal (∏ v, ∑ c, w v c)) *
        ((r+1).factorial : ℝ≥0∞)⁻¹ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hamps) bot_le) hfac bot_le bot_le
    _ ≤ _ := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun v _ => Finset.sum_nonneg fun c _ => hw v c)]
      simp_rw [ENNReal.ofReal_sum_of_nonneg (fun c _ => hw _ c)]
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ bot_le
      have hp : (∏ v, A (P v)) * trees =
          firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support A (vacuumPlanarAbsorbedLine fw) P := by
        unfold trees firstTreePatternTupleWeight firstTreePatternUnrootedTerm
        rw [Finset.mul_sum]
      rw [← hp]
      exact hprod

end TiltedIsing.Impl.RG.Packet3

