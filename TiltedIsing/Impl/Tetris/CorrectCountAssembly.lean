-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.CorrectCountLocal
public import TiltedIsing.Impl.Tetris.CorrectCountDotFirst
import TiltedIsing.Impl.Tetris.Reconstruction

/-! # Assembly of the enumeration from corner-order bounds

The final multiplication in the proof of Proposition 2.12 [`prop:correct-count`], is isolated here.
The source declarations `decorationCount`, `correctCount`, and `correctCount_bound`
use the unconditional corner-order estimate. The earlier conditional helpers are retained.
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- The finite set of corner orders occurring among preimages with the same diagram assignment
as `s`. This is a finite subset of the realizable orders with those local multiplicities. -/
noncomputable def fiberCornerOrders (h : Square → ℤ) (D : Finset Square) (E : ℕ)
    (s : OneStepPreimages h D E) (v : Square) : Finset (List (Finset DecoratedLetter)) := by
  classical
  letI := (oneStepPreimages_finite h D E).fintype
  exact ((Finset.univ : Finset (OneStepPreimages h D E)).filter
    (fun t => preimageDiagramAssignment h D E t = preimageDiagramAssignment h D E s)).image
    (fun t => decoratedCornerOrder t.1 t.2.1.1 v)

/-- Equal assignments and equal orders at affected vertices determine a preimage. -/
theorem preimage_eq_of_assignment_and_orders (h : Square → ℤ) (D : Finset Square) (E : ℕ)
    (s t : OneStepPreimages h D E)
    (hassign : preimageDiagramAssignment h D E s = preimageDiagramAssignment h D E t)
    (horders : ∀ v ∈ affectedVertices D,
      decoratedCornerOrder s.1 s.2.1.1 v = decoratedCornerOrder t.1 t.2.1.1 v) : s = t := by
  have hdiagram := diagramAssignment_determines_diagram h s.1 t.1 s.2.1 t.2.1 D
    s.2.2.1 t.2.2.1 E s.2.2.2 t.2.2.2 hassign
  have horder (v : Square) : decoratedCornerOrder s.1 s.2.1.1 v =
      decoratedCornerOrder t.1 t.2.1.1 v := by
    by_cases hv : v ∈ affectedVertices D
    · exact horders v hv
    · apply decoratedCornerOrder_eq_of_cornerColumns s.1 t.1 s.2.1.1 t.2.1.1 v
      intro i
      have hi := cornerSquare_not_mem_of_not_affected D v hv i
      rw [column_eq_sosGraph_of_outside_defect s.1 h s.2.1 D s.2.2.1 hi,
        column_eq_sosGraph_of_outside_defect t.1 h t.2.1 D t.2.2.1 hi]
  apply Subtype.ext
  apply preimage_eq_of_equal_decoration h s.1 t.1 s.2.1 t.2.1
  have hext : ∀ a b : DecoratedDotArrow,
      a.dot = b.dot → a.arr = b.arr → a.cornerOrder = b.cornerOrder → a = b := by
    intro a b hd ha ho
    cases a
    cases b
    simp_all
  exact hext _ _ hdiagram.1 hdiagram.2 (funext horder)

/-- The missing input for assembly is exactly the corner-order estimate, restricted to
realizable orders in a fixed diagram fiber. -/
def CornerBoundsOnPreimages (h : Square → ℤ) (D : Finset Square) (E : ℕ) : Prop :=
  ∀ (s : OneStepPreimages h D E) (v : Square),
    (fiberCornerOrders h D E s v).card ≤
      8 ^ localDotCount s.1 v *
        Nat.choose (localArrowCount s.1 v + localDotCount s.1 v) (localDotCount s.1 v)

/-- The universal corner estimate in the precise fixed-multiplicity form of
eq. (2.7) [`eq:dot-first`] (§2.2 [`sec:enumeration`]). -/
def CornerOrderBound : Prop :=
  ∀ (v : Square) (multiplicity : DecoratedLetter → ℕ),
    (RealizableCornerOrders v multiplicity).ncard ≤
      8 ^ cornerMultiplicityDots multiplicity * Nat.choose
        (cornerMultiplicityArrows multiplicity + cornerMultiplicityDots multiplicity)
        (cornerMultiplicityDots multiplicity)

/-- The source corner bound supplies the corner estimates used in assembly. -/
theorem cornerBoundsOnPreimages_of_dotFirst (hdotFirst : CornerOrderBound)
    (h : Square → ℤ) (D : Finset Square) (E : ℕ) : CornerBoundsOnPreimages h D E := by
  classical
  letI := (oneStepPreimages_finite h D E).fintype
  intro s v
  let μ := decoratedMultiplicity (dots s.1) (interfaceArrowMultiplicity s.1) v
  have hsub : (fiberCornerOrders h D E s v : Set (List (Finset DecoratedLetter))) ⊆
      RealizableCornerOrders v μ := by
    intro l hl
    simp only [fiberCornerOrders, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hl
    obtain ⟨t, ht, rfl⟩ := hl
    have hdiagram := diagramAssignment_determines_diagram h t.1 s.1 t.2.1 s.2.1 D
      t.2.2.1 s.2.2.1 E t.2.2.2 s.2.2.2 ht
    refine ⟨t.1, t.2.1.1, ?_, rfl⟩
    intro a
    rw [hdiagram.1, hdiagram.2]
  have hc := (Set.ncard_le_ncard hsub (realizableCornerOrders_finite v μ)).trans (hdotFirst v μ)
  have hd : cornerMultiplicityDots μ = localDotCount s.1 v := by
    rfl
  have ha : cornerMultiplicityArrows μ = localArrowCount s.1 v := by
    unfold cornerMultiplicityArrows localArrowCount
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [μ, decoratedMultiplicity, decoratedCornerEdge, interfaceArrowMultiplicity]
    have hadj : SqAdj (cornerEdge v i).1 (cornerEdge v i).2 := by
      fin_cases i <;> norm_num [cornerEdge, SqAdj]
    have hrev : SqAdj (cornerEdge v i).2 (cornerEdge v i).1 := by
      fin_cases i <;> norm_num [cornerEdge, SqAdj]
    simp [hadj, hrev]
  simpa only [Set.ncard_coe_finset, hd, ha] using hc

/-- A diagram fiber has at most the product of its local corner-order counts. -/
theorem preimageFiber_card_le_product (h : Square → ℤ) (D : Finset Square) (E : ℕ)
    (s : OneStepPreimages h D E) :
    Nat.card {t : OneStepPreimages h D E //
      preimageDiagramAssignment h D E t = preimageDiagramAssignment h D E s} ≤
      ∏ v ∈ affectedVertices D, (fiberCornerOrders h D E s v).card := by
  classical
  letI := (oneStepPreimages_finite h D E).fintype
  let F := {t : OneStepPreimages h D E //
    preimageDiagramAssignment h D E t = preimageDiagramAssignment h D E s}
  let code : F → ((v : ↥(affectedVertices D)) → ↥(fiberCornerOrders h D E s v.1)) :=
    fun t v => ⟨decoratedCornerOrder t.1.1 t.1.2.1.1 v.1, by
      simp only [fiberCornerOrders, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨t.1, t.2, rfl⟩⟩
  have hinj : Function.Injective code := by
    intro t u heq
    apply Subtype.ext
    apply preimage_eq_of_assignment_and_orders h D E t.1 u.1 (t.2.trans u.2.symm)
    intro v hv
    exact congrArg Subtype.val (congrFun heq ⟨v, hv⟩)
  have hc := Fintype.card_le_of_injective code hinj
  rw [← Finset.prod_coe_sort (affectedVertices D)
    (fun v => (fiberCornerOrders h D E s v).card)]
  simpa only [F, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_coe] using hc

/-- Given the corner-order bound, the diagram-fiber multiplication proves the sharper
`2^(53E)` enumeration bound (the proof of Proposition 2.12 [`prop:correct-count`]).
This is a conditional helper and does not claim `prop:correct-count#decoration-count`. -/
theorem decorationCount_of_cornerBounds (h : Square → ℤ) (D : Finset Square) (E : ℕ)
    (hE : 2 * D.card ≤ E) (hcorner : CornerBoundsOnPreimages h D E) :
    oneStepPreimageCount h D E ≤
      2 ^ (53 * E) * Nat.choose
        (2 * arrowsOn (sosSpin h) (defectNeighborhood D : Set Square) (by simp) + 16 * E)
        (16 * E) := by
  classical
  letI := (oneStepPreimages_finite h D E).fintype
  let A := 2 * arrowsOn (sosSpin h) (defectNeighborhood D : Set Square) (by simp)
  let B := 2 ^ (50 * E) * Nat.choose (A + 16 * E) (16 * E)
  let assignment := preimageDiagramAssignment h D E
  have hfiber (a : DiagramAssignments D E) :
      Fintype.card {s : OneStepPreimages h D E // assignment s = a} ≤ B := by
    by_cases hex : ∃ s : OneStepPreimages h D E, assignment s = a
    · obtain ⟨s, hs⟩ := hex
      have hp := preimageFiber_card_le_product h D E s
      rw [← Nat.card_eq_fintype_card]
      have heq : {t : OneStepPreimages h D E // assignment t = a} =
          {t : OneStepPreimages h D E // assignment t = assignment s} := by rw [hs]
      rw [heq]
      calc
        _ ≤ ∏ v ∈ affectedVertices D, (fiberCornerOrders h D E s v).card := hp
        _ ≤ ∏ v ∈ affectedVertices D,
            8 ^ localDotCount s.1 v * Nat.choose
              (localArrowCount s.1 v + localDotCount s.1 v) (localDotCount s.1 v) :=
          Finset.prod_le_prod' (fun v _ => hcorner s v)
        _ ≤ B :=
          (binomialProduct h s.1 s.2.1 D s.2.2.1 E s.2.2.2).1.trans
            (binomialProduct h s.1 s.2.1 D s.2.2.1 E s.2.2.2).2
    · haveI : IsEmpty {s : OneStepPreimages h D E // assignment s = a} :=
        ⟨fun s => hex ⟨s.1, s.2⟩⟩
      simp
  have hcount : Fintype.card (OneStepPreimages h D E) ≤
      Fintype.card (DiagramAssignments D E) * B := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv assignment), Fintype.card_sigma]
    calc
      _ ≤ ∑ _a : DiagramAssignments D E, B := Finset.sum_le_sum (fun a _ => hfiber a)
      _ = _ := by simp [Nat.mul_comm]
  have hcards : oneStepPreimageCount h D E = Fintype.card (OneStepPreimages h D E) := by
    exact (Set.fintypeCard_eq_ncard _).symm
  rw [hcards]
  calc
    _ ≤ Fintype.card (DiagramAssignments D E) * B := hcount
    _ ≤ 2 ^ (3 * E) * B := Nat.mul_le_mul_right B (diagramAssignments_card_le D E hE)
    _ = _ := by
      dsimp [B, A]
      rw [← Nat.mul_assoc, ← Nat.pow_add]
      congr 2
      omega

/-- The source's displayed `2^(64E)` bound follows once the local corner-order estimate is
available. This remains a conditional helper, not `eq:correct-count`. -/
theorem correctCount_of_cornerBounds (h : Square → ℤ) (D : Finset Square) (E : ℕ)
    (hE : 2 * D.card ≤ E) (hcorner : CornerBoundsOnPreimages h D E) :
    oneStepPreimageCount h D E ≤
      2 ^ (64 * E) * Nat.choose
        (2 * arrowsOn (sosSpin h) (defectNeighborhood D : Set Square) (by simp) + 16 * E)
        (16 * E) := by
  apply (decorationCount_of_cornerBounds h D E hE hcorner).trans
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  omega

/-- The final numerical bound with the single, isolated local-order dependency. This helper
is conditional on eq. (2.7) [`eq:dot-first`]; it is not the source proposition. -/
theorem correctCount_of_dotFirst (hdotFirst : CornerOrderBound)
    (h : Square → ℤ) (D : Finset Square) (E : ℕ) (hE : 2 * D.card ≤ E) :
    oneStepPreimageCount h D E ≤
      2 ^ (64 * E) * Nat.choose
        (2 * arrowsOn (sosSpin h) (defectNeighborhood D : Set Square) (by simp) + 16 * E)
        (16 * E) :=
  correctCount_of_cornerBounds h D E hE (cornerBoundsOnPreimages_of_dotFirst hdotFirst h D E)

/-- The unconditional universal corner-order estimate from eq. (2.7) [`eq:dot-first`]. -/
theorem cornerOrderBound : CornerOrderBound := dotFirst

/-- `prop:correct-count#decoration-count`: count diagrams and their decorations, with
reconstruction and the prescribed charges giving uniqueness (the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem decorationCount (h : Square → ℤ) (D : Finset Square)
    (_hDne : D.Nonempty) (_hDconn : SqStarConnected (D : Set Square))
    (E : ℕ) (hE : 2 * D.card ≤ E) :
    oneStepPreimageCount h D E ≤
      2 ^ (53 * E) * Nat.choose
        (2 * arrowsOn (sosSpin h) (defectNeighborhood D : Set Square) (by simp) + 16 * E)
        (16 * E) ∧
    oneStepPreimageCount h D E ≤
      2 ^ (64 * E) * Nat.choose
        (2 * arrowsOn (sosSpin h) (defectNeighborhood D : Set Square) (by simp) + 16 * E)
        (16 * E) ∧
    ∀ s t : OneStepPreimages h D E,
      toDecoratedDotArrow s.1 s.2.1.1 = toDecoratedDotArrow t.1 t.2.1.1 → s = t := by
  refine ⟨decorationCount_of_cornerBounds h D E hE
    (cornerBoundsOnPreimages_of_dotFirst cornerOrderBound h D E),
    correctCount_of_dotFirst cornerOrderBound h D E hE, ?_⟩
  intro s t he
  exact Subtype.ext (preimage_eq_of_equal_decoration h s.1 t.1 s.2.1 t.2.1 he)

/-- `prop:correct-count`: for a nonempty star-connected support, the stated upper bound
holds at every excess at least twice the support size, and the count vanishes at odd or
smaller excess (Proposition 2.12 [`prop:correct-count`]). -/
theorem correctCount (h : Square → ℤ) (D : Finset Square)
    (hDne : D.Nonempty) (hDconn : SqStarConnected (D : Set Square)) :
    (∀ E : ℕ, 2 * D.card ≤ E →
      oneStepPreimageCount h D E ≤
        2 ^ (64 * E) * Nat.choose
          (2 * arrowsOn (sosSpin h) (defectNeighborhood D : Set Square) (by simp) + 16 * E)
          (16 * E)) ∧
    ∀ E : ℕ, Odd E ∨ E < 2 * D.card → oneStepPreimageCount h D E = 0 :=
  ⟨fun E hE => correctCount_of_dotFirst cornerOrderBound h D E hE,
    oneStepPreimageCount_zero_of_badExcess h D hDne hDconn⟩

/-- `eq:correct-count`: the displayed enumeration bound
(Proposition 2.12 [`prop:correct-count`]). -/
theorem correctCount_bound (h : Square → ℤ) (D : Finset Square)
    (hDne : D.Nonempty) (hDconn : SqStarConnected (D : Set Square))
    (E : ℕ) (hE : 2 * D.card ≤ E) :
    oneStepPreimageCount h D E ≤
      2 ^ (64 * E) * Nat.choose
        (2 * arrowsOn (sosSpin h) (defectNeighborhood D : Set Square) (by simp) + 16 * E)
        (16 * E) :=
  (correctCount h D hDne hDconn).1 E hE

end TiltedIsing.Impl.Tetris
end
