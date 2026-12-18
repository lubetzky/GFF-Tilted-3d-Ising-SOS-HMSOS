-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleHistoryMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVRootedTupleHistory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSlots
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneResidualProfile
import Mathlib.Tactic

/-! # One outgoing pin on the original labelled plane tuple histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

/-- Balanced choices on the original labelled plane tuple. -/
abbrev UVPlaneTupleChoice {r : ℕ} (P : Fin (r+1) → TorusFirstTreesPlanarInput) :=
  TorusFirstStepBBFChoice (fun i => !(firstTreeInputSlotLabel (vacuumBarePlanarWords P) i).2)

/-- The selected tree and its matching on one original balanced choice. -/
abbrev UVPlaneTupleChoiceHistory {r : ℕ} (P : Fin (r+1) → TorusFirstTreesPlanarInput)
    (c : UVPlaneTupleChoice P) :=
  let word := vacuumBarePlanarWords P
  let role := firstTreeChoiceRole (fun i => !(firstTreeInputSlotLabel word i).2) c.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
    (firstTreeBalancedRoleEnum role c.property)
  Σ S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
    {h // h ∈ compatibleContractionHistories S.val.toList f.blackVertex f.whiteVertex}

/-- Bare-fast BBF addresses before Fourier or spatial assignment of the
emitted fields. The choice and matching are the same as in the plane
production evaluator. -/
abbrev UVPlaneFastTupleHistory {r : ℕ} (P : Fin (r+1) → TorusFirstTreesPlanarInput) :=
  Σ c : UVPlaneTupleChoice P, UVPlaneTupleChoiceHistory P c

namespace UVPlaneFastTupleHistory

variable {r : ℕ} {P : Fin (r+1) → TorusFirstTreesPlanarInput}

/-- The external degree of the original balanced choice. -/
@[expose] noncomputable def degree (h : UVPlaneFastTupleHistory P) : ℕ :=
  firstTreeRoleCount (firstTreeChoiceRole
    (fun i => !(firstTreeInputSlotLabel (vacuumBarePlanarWords P) i).2) h.1.val) .external

/-- A marked external slot remembers both its primitive owner and its
original coloured source vertex. -/
@[expose] noncomputable def emitter (h : UVPlaneFastTupleHistory P) (i : Fin h.degree) :
    Fin (r+1) × HexVertex :=
  let words := vacuumBarePlanarWords P
  let label := firstTreeInputSlotLabel words
  let role := firstTreeChoiceRole (fun j => !(label j).2) h.1.val
  let slot := firstTreeRoleExternalSlot role h.1.property i
  ((firstTreeInputWordFamily words).owner slot, label slot)

/-- The source vertex of an emitted occurrence belongs to the support
of its own primitive. Coincident sites across owners are allowed. -/
theorem emitter_mem (h : UVPlaneFastTupleHistory P) (i : Fin h.degree) :
    (h.emitter i).2 ∈ (P (h.emitter i).1).support :=
  (vacuumPlanar_bareWords_mem_iff_support P _ _).mp (List.get_mem _ _)

/-- The literal product of selected line norms and the individual residual
integral norm, with the degree radius read on the same history. -/
@[expose] noncomputable def mass (fast selected : Pt → ℂ) (t : ℝ)
    (h : UVPlaneFastTupleHistory P) : ℝ≥0∞ :=
  let words := vacuumBarePlanarWords P
  let label := firstTreeInputSlotLabel words
  let role := firstTreeChoiceRole (fun l => !(label l).2) h.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
    (firstTreeBalancedRoleEnum role h.1.property)
  let x i := torusFirstStepModeCoordinates (label (firstTreeRoleBlackSlot role h.1.property i)).1
  let y j := torusFirstStepModeCoordinates (label (firstTreeRoleWhiteSlot role h.1.property j)).1
  let K : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun i j => selected (x i-y j)
  let C : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun i j => fast (x i-y j)
  ENNReal.ofReal (t ^ h.degree) * ENNReal.ofReal
    (‖contractionCovarianceProduct K h.2.2.val‖ *
      ‖outerResidualIntegral h.2.1.val f.blackVertex f.whiteVertex h.2.2.val C‖)

private theorem tsum_treeFibre {q : ℕ} (b w : Fin q → Fin (r+1))
    (K C : Matrix (Fin q) (Fin q) ℂ) (weight : ℝ≥0∞) :
    let trees := wickSpanningTrees (V := Fin (r+1))
    let term S h := ‖contractionCovarianceProduct K h‖ * ‖outerResidualIntegral S b w h C‖
    (∑' z : Σ S : ↥trees, ↥(compatibleContractionHistories S.val.toList b w),
      weight * ENNReal.ofReal (term z.1.val z.2.val)) =
      weight * ENNReal.ofReal (∑ S ∈ trees, ∑ h ∈ compatibleContractionHistories S.toList b w, term S h) := by
  intro trees term
  rw [ENNReal.tsum_sigma', tsum_fintype]
  change (∑ S : ↥trees, ∑' h : ↥(compatibleContractionHistories S.val.toList b w),
    weight * ENNReal.ofReal (term S.val h.val)) = _
  rw [Finset.sum_coe_sort trees (fun S => ∑' h : ↥(compatibleContractionHistories S.toList b w),
    weight * ENNReal.ofReal (term S h.val)), ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [ENNReal.tsum_mul_left, tsum_fintype, Finset.sum_coe_sort (compatibleContractionHistories S.toList b w)
    (fun h => ENNReal.ofReal (term S h)), ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]

/-- Collect the exact choice and history fibres of a finite primitive
tuple without taking a norm after summing over any fibre. -/
theorem tsum_mass (fast selected : Pt → ℂ) (t : ℝ) :
    (∑' h : UVPlaneFastTupleHistory P, mass fast selected t h) =
      uvPlaneTupleFastHistoryMass P fast selected t := by
  rw [ENNReal.tsum_sigma' (mass fast selected t : UVPlaneFastTupleHistory P → ℝ≥0∞), tsum_fintype]
  unfold uvPlaneTupleFastHistoryMass
  apply Finset.sum_congr rfl
  intro c _
  let words := vacuumBarePlanarWords P
  let label := firstTreeInputSlotLabel words
  let role := firstTreeChoiceRole (fun l => !(label l).2) c.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
    (firstTreeBalancedRoleEnum role c.property)
  let x i := torusFirstStepModeCoordinates (label (firstTreeRoleBlackSlot role c.property i)).1
  let y j := torusFirstStepModeCoordinates (label (firstTreeRoleWhiteSlot role c.property j)).1
  let K : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun i j => selected (x i-y j)
  let C : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun i j => fast (x i-y j)
  exact tsum_treeFibre f.blackVertex f.whiteVertex K C (ENNReal.ofReal (t ^ firstTreeRoleCount role .external))

end UVPlaneFastTupleHistory

/-- Before applying either shell-zero receiving contraction, one outgoing
line at the raw pin is paid for all positive-degree plane histories at
all primitive arities. The reserve on the patch activity comes from the
original emitted-degree count. -/
theorem physicalT3_uvPlaneTuple_pinnedHistoryMass_le_of_patchGram
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants}
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (K : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights z (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {m : ℝ} (hm : 0 ≤ m)
    (hdet : ∀ P tag, vacuumPlanarSplitCoefficient Q K.weights tag P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M tag P).2.2 K.weights).det ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) (selected : Pt → ℂ)
    (extra : TorusFirstTreesPlanarInput → ℝ≥0∞)
    {v : ℝ} (hv : 0 < v) (G δ : ℝ≥0∞)
    (hrow : (8 * ENNReal.ofReal (Real.exp 2)) * ∑' x, ENNReal.ofReal ‖selected x‖ ≤ G)
    (pin : Pt) (leg : Pt → ℝ≥0∞) :
    let A p := extra p * (ENNReal.ofReal (Real.exp ((2 * (t * Real.exp 1)) * (p.edges.card : ℝ))) *
      ∑ tag, vacuumPlanarSplitActivity Q K.weights L M B u m 0 tag p)
    (∀ x, (∑' p, if x ∈ p.support then
      A p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) p.support else 0) ≤ δ) →
    let H (r : ℕ) (P : Fin (r+1) → TorusFirstTreesPlanarInput) :=
      {h : UVPlaneFastTupleHistory P // 0 < h.degree}
    ∀ slot : ∀ r P, (h : H r P) → Fin h.val.degree,
    (∑' r : ℕ, (∑' P : Fin (r+1) → TorusFirstTreesPlanarInput, ∑' h : H r P,
      ((∏ i, extra (P i)) * (ENNReal.ofReal
        (∏ i, ‖vacuumPlanarAllocatedAmplitude D β ξ K.weights (P i) []‖) *
        h.val.mass (dressedSourceFastSpatialMatrixElement F z) selected t)) *
        leg (torusFirstStepModeCoordinates (h.val.emitter (slot r P h)).2.1 - pin)) /
          ((r+1).factorial : ℝ≥0∞)) ≤
      (δ / (1-4*(G*δ/ENNReal.ofReal v))) * (2 * ∑' x, leg x) := by
  intro A hsite H slot
  let K₀ := vacuumPlanarAbsorbedLine selected
  let mass r (P : Fin (r+1) → TorusFirstTreesPlanarInput) (h : H r P) :=
    (∏ i, extra (P i)) * (ENNReal.ofReal (∏ i, ‖vacuumPlanarAllocatedAmplitude D β ξ K.weights (P i) []‖) *
      h.val.mass (dressedSourceFastSpatialMatrixElement F z) selected t)
  let root r P (h : H r P) := h.val.emitter (slot r P h)
  have hsymm (a b : HexVertex) : K₀ a b = K₀ b a := by
    simp only [K₀, vacuumPlanarAbsorbedLine]
    rw [add_comm]
  have hmass r P : (∑' h : H r P, mass r P h) ≤
      firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support A K₀ P := by
    have htup := physicalT3_uvPlaneTuple_historyMass_le_of_patchGram Q F z K hK u W B hGram
      L M hm hdet P ht selected
    dsimp only at htup
    have hf : ((r+1).factorial : ℝ≥0∞) ≠ 0 := by simp [Nat.factorial_ne_zero]
    have hf' : ((r+1).factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have htup := mul_le_mul' htup (le_refl ((r+1).factorial : ℝ≥0∞))
    simp only [ENNReal.div_mul_cancel hf hf'] at htup
    simp only [mass, ENNReal.tsum_mul_left]
    refine (mul_le_mul' le_rfl ((mul_le_mul' le_rfl ?_).trans htup)).trans_eq ?_
    · rw [← UVPlaneFastTupleHistory.tsum_mass]
      exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _
    · unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      dsimp only [A]
      rw [Finset.prod_mul_distrib (f := fun i => extra (P i))]
      dsimp only [K₀]
      ac_rfl
  have h := uvRootedTupleHistory_mass_le_of_supportTrees TorusFirstTreesPlanarInput.support
    A K₀ hsymm H mass (fun r P h => (root r P h).1) (fun r P h => (root r P h).2)
    (fun r P h => h.val.emitter_mem (slot r P h)) hmass
    (fun x : HexVertex => leg (torusFirstStepModeCoordinates x.1 - pin)) hv G δ
    (fun x => (vacuumPlanarAbsorbedLine_row_sum selected x).le.trans hrow) (by
      intro x
      convert hsite x using 1
      apply tsum_congr
      intro p
      by_cases hp : x ∈ p.support
      · simp only [ite_eq_left hp]
      · simp only [ite_eq_right hp])
  rw [uvUnaryPlane_outgoingProfile_tsum pin leg] at h
  exact h

end TiltedIsing.Impl.RG.Packet3
