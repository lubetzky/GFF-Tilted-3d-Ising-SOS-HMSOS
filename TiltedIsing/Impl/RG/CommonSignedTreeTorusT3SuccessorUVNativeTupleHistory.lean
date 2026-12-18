-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTuplePatch
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleDegreeReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativeSlots
import TiltedIsing.Impl.RG.TorusFirstStepImageSelectedLineBudget
import Mathlib.Tactic

/-! # Selected-line sums for the original native UV tuple histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Native saturated choices before the outgoing assignments, with their actual slot order. -/
abbrev UVNativeTupleChoice {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (P : Fin (k+1) → TorusFirstTreesInput T J) :=
  TorusFirstStepBBFChoice (fun i => (firstTreeInputSlotLabel (physicalTorusOuterWords P) i).2 != 0)

/-- The original selected tree and compatible deletions at one native choice. -/
abbrev UVNativeTupleChoiceHistory {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (P : Fin (k+1) → TorusFirstTreesInput T J) (c : UVNativeTupleChoice P) :=
  let word := physicalTorusOuterWords P
  let role := firstTreeChoiceRole (fun j => (firstTreeInputSlotLabel word j).2 != 0) c.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
    (firstTreeBalancedRoleEnum role c.property)
  Σ S : ↥(wickSpanningTrees (V := Fin (k+1))),
    {h // h ∈ compatibleContractionHistories S.val.toList f.blackVertex f.whiteVertex}

/-- Native lower UV histories with the outgoing assignment still to be made. -/
abbrev UVNativeTupleHistory {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (P : Fin (k+1) → TorusFirstTreesInput T J) :=
  Σ c : UVNativeTupleChoice P, UVNativeTupleChoiceHistory P c

namespace UVNativeTupleHistory

variable {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
  {P : Fin (k+1) → TorusFirstTreesInput T J}

/-- The number of external slots of this native choice. -/
@[expose] noncomputable def degree (h : UVNativeTupleHistory P) : ℕ :=
  firstTreeRoleCount (firstTreeChoiceRole
    (fun j => (firstTreeInputSlotLabel (physicalTorusOuterWords P) j).2 != 0) h.1.val) .external

/-- Assign the emitted slots while leaving the history and all primitive labels fixed. -/
@[expose] noncomputable def assign {n : ℕ} (h : UVNativeTupleHistory P)
    (u : Fin h.degree → Fin (2*n)) : PhysicalTorusOuterHistory J (k+1) n :=
  ⟨P, h.1, h.2.1, h.2.2, u⟩

/-- The original native owner and coloured site of one emitted slot. -/
@[expose] noncomputable def emitter (h : UVNativeTupleHistory P) (i : Fin h.degree) :
    Fin (k+1) × QuotientHexVertex (rgPeriodLattice T.basis) :=
  let word := physicalTorusOuterWords P
  let label := firstTreeInputSlotLabel word
  let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.1.val
  let slot := firstTreeRoleExternalSlot role h.1.property i
  ((firstTreeInputWordFamily word).owner slot,
    (rgBerezinCoordinateIndex T (label slot).1, decide ((label slot).2 = 0)))

/-- The outgoing pin belongs to the support of its original owner, including on
tuples without a planar lift. -/
theorem emitter_mem (h : UVNativeTupleHistory P) (i : Fin h.degree) :
    (h.emitter i).2 ∈ torusFirstTreesInputSupport (P (h.emitter i).1) :=
  (vacuumTorus_nativeSlot_injective_and_mem P).2 _

/-- Weight the selected entries by the shortest quotient displacements. The matrix
used for the residual integral remains the original effective covariance. -/
@[expose] noncomputable def selectedMass
    (α : ℝ) (C : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ)
    (h : UVNativeTupleHistory P) : ℝ≥0∞ :=
  let label := firstTreeInputSlotLabel (physicalTorusOuterWords P)
  let role := firstTreeChoiceRole (fun t => (label t).2 != 0) h.1.val
  let b := firstTreeRoleBlackSlot role h.1.property
  let w := firstTreeRoleWhiteSlot role h.1.property
  let x t := torusFirstStepModeCoordinates (rgBerezinCoordinateIndex T (label t).1).out
  let weight t u := firstIntegrationSpatialWeight α (x t - x u +
    (vacuumTreeShortestShift (torusFirstStepModePeriodLattice T) (x t - x u)).val)
  let L : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun i j =>
    (weight (b i) (w j) : ℂ) * C (label (b i)).1 (label (w j)).1
  ‖contractionCovarianceProduct L h.2.2.val‖ₑ

private theorem selectedHistorySum_le_endpointSum {q k : ℕ}
    (b w : Fin q → Fin (k+1)) (L : Matrix (Fin q) (Fin q) ℂ) :
    (∑ z : Σ S : ↥(wickSpanningTrees (V := Fin (k+1))), ↥(compatibleContractionHistories S.val.toList b w),
      ‖contractionCovarianceProduct L z.2.val‖ₑ) ≤ ENNReal.ofReal (firstTreeEndpointSum b w L) := by
  let treeTerm (S : Finset (ForestPair (Fin (k+1)))) :=
    (S.toList.map fun e => firstTreeEdgeWeight e b w L).prod
  have hn (S : Finset (ForestPair (Fin (k+1)))) : 0 ≤ treeTerm S := by
    apply List.prod_nonneg
    intro a ha
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
    exact firstTreeEdgeWeight_nonneg e _ _ _
  let mass (z : Σ S : ↥(wickSpanningTrees (V := Fin (k+1))),
    ↥(compatibleContractionHistories S.val.toList b w)) := ‖contractionCovarianceProduct L z.2.val‖ₑ
  change (∑ z, mass z) ≤ _
  rw [← tsum_fintype (L := .unconditional _) mass, ENNReal.tsum_sigma' mass, tsum_fintype]
  change (∑ S : ↥(wickSpanningTrees (V := Fin (k+1))),
    ∑' h : ↥(compatibleContractionHistories S.val.toList b w), ‖contractionCovarianceProduct L h.val‖ₑ) ≤
    ENNReal.ofReal (∑ S ∈ wickSpanningTrees, treeTerm S)
  rw [Finset.sum_coe_sort (wickSpanningTrees (V := Fin (k+1)))
    (fun S => ∑' h : ↥(compatibleContractionHistories S.toList b w), ‖contractionCovarianceProduct L h.val‖ₑ),
    ENNReal.ofReal_sum_of_nonneg (fun S _ => hn S)]
  apply Finset.sum_le_sum
  intro S _
  rw [tsum_fintype]
  simp_rw [← ofReal_norm]
  rw [Finset.sum_coe_sort (compatibleContractionHistories S.toList b w)
    (fun h => ENNReal.ofReal ‖contractionCovarianceProduct L h‖),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (firstTreeHistoryNormSum_le _ _ _ _)

private theorem choice_selectedMass_le
    (α : ℝ) (C : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ)
    (c : UVNativeTupleChoice P) :
    (∑ z : UVNativeTupleChoiceHistory P c, selectedMass α C (⟨c,z⟩ : UVNativeTupleHistory P)) ≤
      ∑ S : {S : Finset (ForestPair (Fin (k+1))) // S ∈ wickSpanningTrees},
        ∏ j : Fin k, firstTreeSupportEdge (fun x y => 2 * vacuumTorusSelectedSupportLine T α C x y)
          (torusFirstTreesInputSupport (P (firstTreeLabelledParent S j)))
          (torusFirstTreesInputSupport (P j.succ)) := by
  let word := physicalTorusOuterWords P
  let a := firstTreeInputWordFamily word
  let label := firstTreeInputSlotLabel word
  let role := firstTreeChoiceRole (fun t => (label t).2 != 0) c.val
  let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role c.property)
  let b := firstTreeRoleBlackSlot role c.property
  let w := firstTreeRoleWhiteSlot role c.property
  let x t := torusFirstStepModeCoordinates (rgBerezinCoordinateIndex T (label t).1).out
  let weight t u := firstIntegrationSpatialWeight α (x t - x u +
    (vacuumTreeShortestShift (torusFirstStepModePeriodLattice T) (x t - x u)).val)
  let L : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun i j =>
    (weight (b i) (w j) : ℂ) * C (label (b i)).1 (label (w j)).1
  let line := vacuumTorusSelectedSupportLine T α C
  have hsum :
      (∑ z : UVNativeTupleChoiceHistory P c, selectedMass α C (⟨c,z⟩ : UVNativeTupleHistory P)) ≤
        ENNReal.ofReal (firstTreeEndpointSum f.blackVertex f.whiteVertex L) :=
    selectedHistorySum_le_endpointSum f.blackVertex f.whiteVertex L
  refine hsum.trans (torusFirstStep_endpointSum_le_supportProducts_of_orientedBound
    f.blackVertex f.whiteVertex L (torusFirstTreesInputSupport ∘ P) line ?_ ?_)
  · intro x y
    dsimp only [line, vacuumTorusSelectedSupportLine]
    rw [add_comm]
  · exact vacuumTorus_nativeOrientedEndpointWeight_le_support P α C
      ⟨b, firstTreeRoleBlackSlot_injective _ _⟩ ⟨w, firstTreeRoleWhiteSlot_injective _ _⟩

/-- Convert the pointwise patch bound to a sum on the same native histories.
Only the selected slots are relaxed, after bounding the individual absolute rows.
The size reserve pays for every balanced choice at once. -/
theorem mass_sum_le_of_historyBounds
    (α : ℝ) (C : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ)
    (mass : UVNativeTupleHistory P → ℝ≥0∞)
    (activity : TorusFirstTreesInput T J → ℝ≥0∞)
    {t K : ℝ} (ht : 0 ≤ t) (hK : 1 ≤ K)
    (hMass : ∀ h, mass h ≤ selectedMass α C h *
      (ENNReal.ofReal (K^(h.degree/2 + k)) * ∏ i, activity (P i))) :
    (∑ h : UVNativeTupleHistory P, ENNReal.ofReal (t^h.degree) * mass h) ≤
      firstTreePatternTupleWeight torusFirstTreesInputSupport
        (fun p => ENNReal.ofReal (Real.exp ((t*K) * ((physicalTorusOuterWords
          (fun _ : Fin 1 => p) 0).length : ℝ))) * activity p)
        (fun x y => ENNReal.ofReal K * (2 * vacuumTorusSelectedSupportLine T α C x y)) P := by
  let word := physicalTorusOuterWords P
  let colour j := (firstTreeInputSlotLabel word j).2 != 0
  let degree (c : UVNativeTupleChoice P) := firstTreeRoleCount (firstTreeChoiceRole colour c.val) .external
  let support i := torusFirstTreesInputSupport (P i)
  let line x y := 2 * vacuumTorusSelectedSupportLine T α C x y
  let trees (line' : _ → _ → ℝ≥0∞) := ∑ S : {S : Finset (ForestPair (Fin (k+1))) // S ∈ wickSpanningTrees},
    ∏ j : Fin k, firstTreeSupportEdge line' (support (firstTreeLabelledParent S j)) (support j.succ)
  let A := ENNReal.ofReal (K^k) * ∏ i, activity (P i)
  let r := t*K / Real.exp 1
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hr : 0 ≤ r := div_nonneg (mul_nonneg ht hK₀) (Real.exp_nonneg _)
  have hre : r * Real.exp 1 = t*K := div_mul_cancel₀ _ (Real.exp_ne_zero _)
  have hfibre (c : UVNativeTupleChoice P) :
      (∑ z : UVNativeTupleChoiceHistory P c, mass ⟨c,z⟩) ≤
        ENNReal.ofReal (K^degree c) * (A * trees line) := by
    have hpoint (z : UVNativeTupleChoiceHistory P c) : mass ⟨c,z⟩ ≤
        (ENNReal.ofReal (K^degree c) * A) * selectedMass α C (⟨c,z⟩ : UVNativeTupleHistory P) := by
      refine (hMass ⟨c,z⟩).trans ?_
      change selectedMass α C (⟨c,z⟩ : UVNativeTupleHistory P) *
        (ENNReal.ofReal (K^(degree c/2 + k)) * ∏ i, activity (P i)) ≤ _
      rw [pow_add, ENNReal.ofReal_mul (pow_nonneg hK₀ _)]
      calc
        _ ≤ selectedMass α C (⟨c,z⟩ : UVNativeTupleHistory P) *
            (ENNReal.ofReal (K^degree c) * ENNReal.ofReal (K^k) * ∏ i, activity (P i)) := by
          gcongr
          exact Nat.div_le_self _ _
        _ = _ := by dsimp only [A]; ac_rfl
    calc
      _ ≤ ∑ z : UVNativeTupleChoiceHistory P c, (ENNReal.ofReal (K^degree c) * A) *
          selectedMass α C (⟨c,z⟩ : UVNativeTupleHistory P) := Finset.sum_le_sum fun _ _ => hpoint _
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_assoc]
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (choice_selectedMass_le α C c))
  have htrees : trees (fun x y => ENNReal.ofReal K * line x y) =
      ENNReal.ofReal (K^k) * trees line := by
    unfold trees
    simp_rw [firstTreeSupportEdge_smul (ENNReal.ofReal K) line, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hK₀, Finset.mul_sum]
  have hrad (d : ℕ) : ENNReal.ofReal (t^d) * ENNReal.ofReal (K^d) =
      ENNReal.ofReal (r^d) * ENNReal.ofReal (Real.exp (d : ℝ)) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg ht _), ← ENNReal.ofReal_mul (pow_nonneg hr _),
      ← mul_pow, show (d : ℝ) = (d : ℝ)*1 by ring, Real.exp_nat_mul, ← mul_pow, hre]
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ c : UVNativeTupleChoice P, ENNReal.ofReal (t^degree c) *
        ∑ z : UVNativeTupleChoiceHistory P c, mass ⟨c,z⟩ := by simp only [Finset.mul_sum, degree, UVNativeTupleHistory.degree, colour, word]
    _ ≤ ∑ c : UVNativeTupleChoice P, ENNReal.ofReal (r^degree c) *
        (ENNReal.ofReal (Real.exp (degree c : ℝ)) * (A * trees line)) := by
      apply Finset.sum_le_sum
      intro c _
      refine (mul_le_mul' le_rfl (hfibre c)).trans_eq ?_
      rw [← mul_assoc, hrad, mul_assoc]
    _ ≤ ENNReal.ofReal (Real.exp ((t*K) * (Fintype.card (FirstTreeInputSlot word)))) *
        (A * trees line) := by
      simpa only [hre] using uvPlaneChoice_massRadius_le_of_degreeBound colour
        (fun c => ENNReal.ofReal (Real.exp (degree c : ℝ)) * (A * trees line))
        (A * trees line) hr (fun _ => le_rfl)
    _ = _ := by
      have hcard : Fintype.card (FirstTreeInputSlot word) = ∑ i, (word i).length := by
        simp only [FirstTreeInputSlot, Fintype.card_sigma, Fintype.card_fin]
      rw [hcard, Nat.cast_sum, Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
      unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
      rw [← Finset.mul_sum, Finset.prod_mul_distrib]
      change _ = ((∏ i, _) * ∏ i, activity (P i)) * trees (fun x y => ENNReal.ofReal K * line x y)
      rw [htrees]
      dsimp only [A, word, physicalTorusOuterWords]
      ac_rfl

end UVNativeTupleHistory

end TiltedIsing.Impl.RG.Packet3
