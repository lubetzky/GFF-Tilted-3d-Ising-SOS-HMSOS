-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneIncidentResidual
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleResidual
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneIncidentResidual
import Mathlib.Tactic

/-! # The emitted-degree reserve for tuples of arbitrary arity -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Weak51
open scoped ENNReal

/-- The balanced-choice sum for an arbitrary collection of original
primitive slots spends only a size reserve. Any tree factor common to
the choice bounds remains outside that reserve. -/
theorem uvPlaneChoice_massRadius_le_of_degreeBound
    {N : ℕ} (colour : Fin N → Bool)
    (mass : TorusFirstStepBBFChoice colour → ℝ≥0∞) (A : ℝ≥0∞)
    {t : ℝ} (ht : 0 ≤ t)
    (hmass : ∀ c : TorusFirstStepBBFChoice colour,
      mass c ≤ ENNReal.ofReal
        (Real.exp (firstTreeRoleCount (firstTreeChoiceRole colour c.val) .external : ℝ)) * A) :
    (∑ c : TorusFirstStepBBFChoice colour, ENNReal.ofReal
      (t ^ firstTreeRoleCount (firstTreeChoiceRole colour c.val) .external) * mass c) ≤
      ENNReal.ofReal (Real.exp ((t * Real.exp 1) * N)) * A := by
  let I := TorusFirstStepBBFChoice colour
  let degree (c : I) := firstTreeRoleCount (firstTreeChoiceRole colour c.val) .external
  let byDegree (k : Fin (N+1)) := {c : I // degree c = k.val}
  have hdegree (c : I) : degree c < N+1 := by
    have h := Fintype.card_le_of_injective (fun i : {i : Fin N //
      firstTreeChoiceRole colour c.val i = .external} => i.val) Subtype.val_injective
    simpa only [degree, firstTreeRoleCount, Fintype.card_fin, Nat.lt_succ_iff] using h
  let e : I ≃ Σ k, byDegree k :=
    { toFun := fun c => ⟨⟨degree c, hdegree c⟩, ⟨c,rfl⟩⟩
      invFun := fun c => c.2.val
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨k,c,hc⟩
        obtain rfl : (⟨degree c,hdegree c⟩ : Fin (N+1)) = k := Fin.ext hc
        rfl }
  let a := t * Real.exp 1
  have ha : 0 ≤ a := mul_nonneg ht (Real.exp_nonneg _)
  have hbound (c : I) :
      ENNReal.ofReal (t ^ degree c) * mass c ≤ ENNReal.ofReal (a ^ degree c) * A := by
    refine (mul_le_mul' le_rfl (hmass c)).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg ht _), mul_pow, ← Real.exp_nat_mul]
    simp [degree]
  have hsum : (∑ k : Fin (N+1), a ^ k.val * (N.choose k.val : ℝ)) ≤ Real.exp (a*N) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => a ^ k * (N.choose k : ℝ)) (N+1)]
    calc
      _ = (a+1)^N := by simp [add_pow]
      _ ≤ (Real.exp a)^N := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp a) N
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  calc
    _ ≤ ∑ c : I, ENNReal.ofReal (a ^ degree c) * A := Finset.sum_le_sum fun c _ => hbound c
    _ = ∑ k : Fin (N+1), ∑ c : byDegree k, ENNReal.ofReal (a ^ k.val) * A := by
      rw [← e.symm.sum_comp (fun c => ENNReal.ofReal (a ^ degree c) * A), Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => by
        change ENNReal.ofReal (a ^ degree c.val) * A = _
        rw [c.property]
    _ ≤ ∑ k : Fin (N+1), ENNReal.ofReal (a ^ k.val * (N.choose k.val : ℝ)) * A := by
      apply Finset.sum_le_sum
      intro k _
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.ofReal_mul (pow_nonneg ha _), ENNReal.ofReal_natCast]
      have hcard : (Fintype.card (byDegree k) : ℝ≥0∞) ≤ N.choose k.val := by
        exact_mod_cast (uvPlaneChoice_card_le_choose k.val colour)
      calc
        _ ≤ (N.choose k.val : ℝ≥0∞) * (ENNReal.ofReal (a ^ k.val) * A) :=
          mul_le_mul' hcard le_rfl
        _ = _ := by ac_rfl
    _ = ENNReal.ofReal (∑ k : Fin (N+1), a ^ k.val * (N.choose k.val : ℝ)) * A := by
      rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg]
      exact fun k _ => mul_nonneg (pow_nonneg ha _) (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hsum) le_rfl

/-- The fixed-tuple bare patch and selected-line bound applies before
collecting any degree or BBF tree. A common endpoint bound across the
balanced choices is multiplied by the original patch Gram cost and
the reserve for all emitted degrees. -/
theorem physicalFieldBarePlanar_fastTupleDegreeMass_le_of_gram_and_endpointBound
    {C₀ : FirstStepFamilyConstants} {r : ℕ}
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (D : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C₀)
    (hD : ∀ x, D.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation D.covariance D.weights z (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (fat : Fin (r+1) → Bool)
    (P : Fin (r+1) → TorusFirstTreesPlanarInput) (m : ℝ) (hm : 0 ≤ m)
    {t : ℝ} (ht : 0 ≤ t) (selected : HexCoord → ℂ) (treeCap : ℝ≥0∞) :
    let patch v := (vacuumPlanarInputPatch L M (fat v) (P v)).2.2
    let words := vacuumBarePlanarWords P
    let label := firstTreeInputSlotLabel words
    let colour l := !(label l).2
    let I := TorusFirstStepBBFChoice colour
    let role (c : I) := firstTreeChoiceRole colour c.val
    let owner (c : I) := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
      (firstTreeBalancedRoleEnum (role c) c.property)
    let degree (c : I) := firstTreeRoleCount (role c) .external
    let slot (c : I) (i j : Fin (firstTreeRoleCount (role c) .fastBlack)) :=
      torusFirstStepModeCoordinates (label (firstTreeRoleBlackSlot (role c) c.property i)).1 -
        torusFirstStepModeCoordinates (label (firstTreeRoleWhiteSlot (role c) c.property j)).1
    let K (c : I) : Matrix (Fin (firstTreeRoleCount (role c) .fastBlack)) _ ℂ :=
      fun i j => selected (slot c i j)
    let C (c : I) : Matrix (Fin (firstTreeRoleCount (role c) .fastBlack)) _ ℂ :=
      fun i j => dressedSourceFastSpatialMatrixElement F z (slot c i j)
    (∀ c : I, ENNReal.ofReal (firstTreeEndpointSum (owner c).blackVertex (owner c).whiteVertex
      (K c)) ≤ treeCap) →
    let mass (c : I) :=
      (∑ S ∈ wickSpanningTrees (V := Fin (r+1)),
        ∑ h ∈ compatibleContractionHistories S.toList (owner c).blackVertex (owner c).whiteVertex,
          ‖contractionCovarianceProduct (K c) h‖ *
            ‖outerResidualIntegral S (owner c).blackVertex (owner c).whiteVertex h (C c)‖) *
        (∏ v, ‖(selectedPatchMatrix (patch v) D.weights).det‖)
    (∑ c : I, ENNReal.ofReal (t ^ degree c) * ENNReal.ofReal (mass c)) ≤
      ENNReal.ofReal (Real.exp ((t * Real.exp 1) * Fintype.card (FirstTreeInputSlot words))) *
        (ENNReal.ofReal ((∏ v, vacuumPlanarPatchGramCost (u := u) (M := m) (patch v) D.weights B) *
          Real.exp (2 * r)) * treeCap) := by
  intro patch words label colour I role owner degree slot K C htree mass
  let cost := ∏ v, vacuumPlanarPatchGramCost (u := u) (M := m) (patch v) D.weights B
  have hcost : 0 ≤ cost :=
    Finset.prod_nonneg fun _ _ => by unfold vacuumPlanarPatchGramCost; positivity
  refine uvPlaneChoice_massRadius_le_of_degreeBound colour (fun c => ENNReal.ofReal (mass c)) _ ht ?_
  intro c
  have hm := physicalFieldBarePlanar_fastTupleHistoryMass_le_of_gram F z D hD u W B hGram
    L M fat P m hm c (K c)
  change mass c ≤ firstTreeEndpointSum (owner c).blackVertex (owner c).whiteVertex (K c) *
    (cost * Real.exp ((degree c : ℝ) + 2*r)) at hm
  have hnonneg := firstTreeEndpointSum_nonneg (owner c).blackVertex (owner c).whiteVertex (K c)
  apply (ENNReal.ofReal_le_ofReal hm).trans
  rw [ENNReal.ofReal_mul hnonneg, Real.exp_add,
    show cost * (Real.exp (degree c : ℝ) * Real.exp (2 * r)) =
      Real.exp (degree c : ℝ) * (cost * Real.exp (2 * r)) by ring,
    ENNReal.ofReal_mul (Real.exp_nonneg _)]
  refine (mul_le_mul' (htree c) le_rfl).trans_eq ?_
  change treeCap * (ENNReal.ofReal (Real.exp (degree c : ℝ)) *
      ENNReal.ofReal (cost * Real.exp (2 * r))) =
    ENNReal.ofReal (Real.exp (degree c : ℝ)) * (ENNReal.ofReal (cost * Real.exp (2 * r)) * treeCap)
  ac_rfl

/-- The degree reserve splits over the original primitive owners.
This uses the number of labelled slots, so repeating a pattern in
the tuple charges its size once for each occurrence. -/
theorem uvPlaneTuple_degreeReserve_eq_prod {n : ℕ}
    (P : Fin n → TorusFirstTreesPlanarInput) (t : ℝ) :
    Real.exp ((t * Real.exp 1) * Fintype.card (FirstTreeInputSlot (vacuumBarePlanarWords P))) =
      ∏ i, Real.exp ((2 * (t * Real.exp 1)) * ((P i).edges.card : ℝ)) := by
  have hcard : Fintype.card (FirstTreeInputSlot (vacuumBarePlanarWords P)) =
      ∑ i, 2 * (P i).edges.card := by
    change Fintype.card (Σ i : Fin n, Fin ((vacuumBarePlanarWords P) i).length) = _
    rw [Fintype.card_sigma]
    simp [Fintype.card_fin, vacuumBarePlanarWords, List.length_flatMap, Nat.mul_comm]
  rw [← Real.exp_sum, hcard]
  push_cast
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end TiltedIsing.Impl.RG.Packet3
