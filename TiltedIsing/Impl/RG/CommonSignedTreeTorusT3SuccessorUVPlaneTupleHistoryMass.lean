-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleDegreeReserve
public import TiltedIsing.Impl.RG.FirstTreesPatternConvolution
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumPatchSupport
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTupleBound
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSlots
import Mathlib.Tactic

/-! # Absolute bare-fast history sums for labelled UV plane tuples -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

/-- The sum of the individual selected-line and residual weights on the original
bare-fast choices of a plane tuple, before assigning the emitted positions. The
selected matrix can carry a length reserve while the residual uses the fast
covariance itself. -/
@[expose] noncomputable def uvPlaneTupleFastHistoryMass {r : ℕ}
    (P : Fin (r+1) → TorusFirstTreesPlanarInput) (fast selected : Pt → ℂ) (t : ℝ) : ℝ≥0∞ :=
  let words := vacuumBarePlanarWords P
  let label := firstTreeInputSlotLabel words
  let colour l := !(label l).2
  ∑ c : TorusFirstStepBBFChoice colour,
    let role := firstTreeChoiceRole colour c.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
      (firstTreeBalancedRoleEnum role c.property)
    let x i := torusFirstStepModeCoordinates (label (firstTreeRoleBlackSlot role c.property i)).1
    let y j := torusFirstStepModeCoordinates (label (firstTreeRoleWhiteSlot role c.property j)).1
    let K : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun i j => selected (x i-y j)
    let C : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun i j => fast (x i-y j)
    ENNReal.ofReal (t ^ firstTreeRoleCount role .external) *
      ENNReal.ofReal (∑ S ∈ wickSpanningTrees (V := Fin (r+1)),
        ∑ h ∈ compatibleContractionHistories S.toList f.blackVertex f.whiteVertex,
          ‖contractionCovarianceProduct K h‖ *
            ‖outerResidualIntegral S f.blackVertex f.whiteVertex h C‖)

private theorem planeTuple_endpointSum_le {r : ℕ}
    (P : Fin (r+1) → TorusFirstTreesPlanarInput) (selected : Pt → ℂ) :
    let words := vacuumBarePlanarWords P
    let label := firstTreeInputSlotLabel words
    let colour l := !(label l).2
    ∀ c : TorusFirstStepBBFChoice colour,
      let role := firstTreeChoiceRole colour c.val
      let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
        (firstTreeBalancedRoleEnum role c.property)
      let b := label ∘ firstTreeRoleBlackSlot role c.property
      let w := label ∘ firstTreeRoleWhiteSlot role c.property
      let K : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun i j =>
        selected (torusFirstStepModeCoordinates (b i).1 - torusFirstStepModeCoordinates (w j).1)
      ENNReal.ofReal (firstTreeEndpointSum f.blackVertex f.whiteVertex K) ≤
        (∑ S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (vacuumPlanarAbsorbedLine selected)
            (P (firstTreeLabelledParent S j)).support (P j.succ).support) *
          (ENNReal.ofReal (Real.exp (2*r)))⁻¹ := by
  intro words label colour c role f b w K
  let a := firstTreeInputWordFamily words
  let k (x y : HexVertex) :=
    ENNReal.ofReal ‖selected (torusFirstStepModeCoordinates x.1 - torusFirstStepModeCoordinates y.1)‖ +
      ENNReal.ofReal ‖selected (torusFirstStepModeCoordinates y.1 - torusFirstStepModeCoordinates x.1)‖
  have hinj : Function.Injective (fun i => (a.owner i, label i)) :=
    firstTreeInputWordFamily_position_injective words (vacuumPlanar_bareWords_nodup P)
  have hmem (i : Fin (Fintype.card (FirstTreeInputSlot words))) :
      label i ∈ (P (a.owner i)).support :=
    (vacuumPlanar_bareWords_mem_iff_support P _ _).mp (List.get_mem _ _)
  have hb : Function.Injective (fun i => (f.blackVertex i, b i)) :=
    hinj.comp (firstTreeRoleBlackSlot_injective role c.property)
  have hw : Function.Injective (fun j => (f.whiteVertex j, w j)) :=
    hinj.comp (firstTreeRoleWhiteSlot_injective role c.property)
  apply (firstTreeEndpointSum_le_supportProducts f.blackVertex f.whiteVertex K b w
    (fun v => (P v).support) k (fun _ _ => add_comm _ _) hb hw
    (fun i => hmem _) (fun j => hmem _) (fun _ _ => le_add_of_nonneg_right bot_le)).trans
  apply le_of_eq
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S _
  have hscale : vacuumPlanarAbsorbedLine selected = fun x y =>
      ENNReal.ofReal (Real.exp 2) * (2 * k x y) := by
    funext x y
    change (2 * ENNReal.ofReal (Real.exp 2)) * k x y = _
    ac_rfl
  rw [hscale]
  simp_rw [firstTreeSupportEdge_smul (ENNReal.ofReal (Real.exp 2)) (fun x y => 2 * k x y)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul, mul_comm (r : ℝ) 2]
  have he : ENNReal.ofReal (Real.exp (2*r)) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
  rw [mul_assoc, mul_comm _ ((ENNReal.ofReal (Real.exp (2*r)))⁻¹), ← mul_assoc,
    ENNReal.mul_inv_cancel he ENNReal.ofReal_ne_top, one_mul]

private theorem planeTuple_amplitude_le_split_zero
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (P : TorusFirstTreesPlanarInput) :
    ‖vacuumPlanarAllocatedAmplitude D β ξ w P []‖ ≤
      ∑ tag : Bool, (if P.isRight then 0 else 1) * vacuumPlanarSplitCoefficient Q w tag P := by
  cases P with
  | inl p =>
    simpa only [Sum.isRight_inl, Bool.false_eq_true, ite_false, one_mul] using
      vacuumPlanar_allocatedAmplitude_norm_le_sum_split Q w (.inl p) []
  | inr e => simp [vacuumPlanarAllocatedAmplitude]

/-- Charge every lower bare-fast history on an arbitrary labelled tuple
to its rooted support-tree weight. The thin and fat activities are the
physical split activities with empty source word. The degree radius is
paid once per original owner, including repeated patterns. -/
theorem physicalT3_uvPlaneTuple_historyMass_le_of_patchGram
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {r : ℕ}
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (K : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights z (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {m : ℝ} (hm : 0 ≤ m)
    (hdet : ∀ P tag, vacuumPlanarSplitCoefficient Q K.weights tag P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M tag P).2.2 K.weights).det ≠ 0)
    (P : Fin (r+1) → TorusFirstTreesPlanarInput) {t : ℝ} (ht : 0 ≤ t)
    (selected : Pt → ℂ) :
    let A p := ENNReal.ofReal (Real.exp ((2 * (t * Real.exp 1)) * (p.edges.card : ℝ))) *
      ∑ tag, vacuumPlanarSplitActivity Q K.weights L M B u m 0 tag p
    (ENNReal.ofReal (∏ i, ‖vacuumPlanarAllocatedAmplitude D β ξ K.weights (P i) []‖) *
      uvPlaneTupleFastHistoryMass P (dressedSourceFastSpatialMatrixElement F z) selected t) /
        ((r+1).factorial : ℝ≥0∞) ≤
      firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support A
        (vacuumPlanarAbsorbedLine selected) P / ((r+1).factorial : ℝ≥0∞) := by
  intro A
  let mass := uvPlaneTupleFastHistoryMass P (dressedSourceFastSpatialMatrixElement F z) selected t
  let reserve p := ENNReal.ofReal (Real.exp ((2 * (t * Real.exp 1)) *
    ((p : TorusFirstTreesPlanarInput).edges.card : ℝ)))
  let trees := ∑ S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
    ∏ j : Fin r, firstTreeSupportEdge (vacuumPlanarAbsorbedLine selected)
      (P (firstTreeLabelledParent S j)).support (P j.succ).support
  let patch i tag := (vacuumPlanarInputPatch L M tag (P i)).2.2
  let det i tag := ‖(selectedPatchMatrix (patch i tag) K.weights).det‖
  let cost i tag := vacuumPlanarPatchGramCost (u := u) (M := m) (patch i tag) K.weights B
  let coeff i tag := (if (P i).isRight then 0 else 1) * vacuumPlanarSplitCoefficient Q K.weights tag (P i)
  have hcost i tag : 0 ≤ cost i tag := by unfold cost vacuumPlanarPatchGramCost; positivity
  have hc i tag : 0 ≤ coeff i tag := mul_nonneg (by split <;> positivity)
    (vacuumPlanarSplitCoefficient_nonneg Q _ _ _)
  have hproducts (tag : Fin (r+1) → Bool) :
      mass * (∏ i, ENNReal.ofReal (det i (tag i))) ≤
        (∏ i, reserve (P i) * ENNReal.ofReal (cost i (tag i))) * trees := by
    have h := physicalFieldBarePlanar_fastTupleDegreeMass_le_of_gram_and_endpointBound F z K hK u W B hGram
      L M tag P m hm ht selected (trees * (ENNReal.ofReal (Real.exp (2*r)))⁻¹)
      (planeTuple_endpointSum_le P selected)
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => norm_nonneg
      ((selectedPatchMatrix (patch i (tag i)) K.weights).det))]
    refine le_trans ?_ (h.trans ?_)
    · apply le_of_eq
      unfold mass uvPlaneTupleFastHistoryMass
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      rw [mul_assoc, ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    · rw [uvPlaneTuple_degreeReserve_eq_prod P t, ENNReal.ofReal_prod_of_nonneg (fun _ _ =>
        Real.exp_nonneg _), ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hcost i (tag i)),
        ENNReal.ofReal_prod_of_nonneg (fun i _ => hcost i (tag i)), Finset.prod_mul_distrib]
      have he : ENNReal.ofReal (Real.exp (2*r)) ≠ 0 :=
        ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
      apply le_of_eq
      calc
        _ = ((∏ i, reserve (P i)) * (∏ i, ENNReal.ofReal (cost i (tag i)))) *
            (ENNReal.ofReal (Real.exp (2*r)) * (ENNReal.ofReal (Real.exp (2*r)))⁻¹) * trees := by
          dsimp only [reserve]
          ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel he ENNReal.ofReal_ne_top, mul_one]
  have hcancel i tag : ENNReal.ofReal (det i tag) *
      (ENNReal.ofReal (coeff i tag) / ENNReal.ofReal (det i tag)) =
        ENNReal.ofReal (coeff i tag) := by
    by_cases hz : coeff i tag = 0
    · simp [hz]
    · have hn : vacuumPlanarSplitCoefficient Q K.weights tag (P i) ≠ 0 := by
        intro he
        exact hz (by simp [coeff, he])
      have hd : 0 < det i tag := norm_pos_iff.mpr (hdet _ _ hn)
      rw [← ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_mul hd.le, mul_comm (det i tag), div_mul_cancel₀ _ hd.ne']
  have hSplit i tag : ENNReal.ofReal (coeff i tag) / ENNReal.ofReal (det i tag) *
      (reserve (P i) * ENNReal.ofReal (cost i tag)) =
        reserve (P i) * vacuumPlanarSplitActivity Q K.weights L M B u m 0 tag (P i) := by
    change _ = reserve (P i) * ENNReal.ofReal (coeff i tag / det i tag * cost i tag)
    by_cases hz : det i tag = 0
    · have hzero : coeff i tag = 0 := by
        by_contra hn
        apply hdet (P i) tag _ (norm_eq_zero.mp hz)
        intro hh
        exact hn (by simp [coeff, hh])
      simp [hzero, hz]
    · have hd : 0 < det i tag := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      rw [ENNReal.ofReal_mul (div_nonneg (hc i tag) hd.le), ENNReal.ofReal_div_of_pos hd]
      ac_rfl
  have hprod := ennreal_mul_prod_split_le mass trees (fun i tag => ENNReal.ofReal (coeff i tag))
    (fun i tag => ENNReal.ofReal (det i tag))
    (fun i tag => reserve (P i) * ENNReal.ofReal (cost i tag)) hproducts hcancel
  simp_rw [hSplit, ← Finset.mul_sum] at hprod
  apply ENNReal.div_le_div_right
  rw [mul_comm, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
  calc
    _ ≤ mass * (∏ i, ∑ tag, ENNReal.ofReal (coeff i tag)) := by
      apply mul_le_mul' le_rfl
      apply Finset.prod_le_prod
      intro i _
      rw [← ENNReal.ofReal_sum_of_nonneg (fun tag _ => hc i tag)]
      exact ENNReal.ofReal_le_ofReal (planeTuple_amplitude_le_split_zero Q K.weights (P i))
    _ ≤ _ := hprod.trans_eq (by
      unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm trees
      rw [Finset.mul_sum])

end TiltedIsing.Impl.RG.Packet3
