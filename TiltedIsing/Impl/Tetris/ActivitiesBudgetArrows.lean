-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.ActivitiesBudget

@[expose] public section

namespace TiltedIsing.Impl.Tetris

open scoped Classical

/-- The positive-coordinate bond represented by a directed arrow occurrence. -/
def budgetArrowBond (e : Square × Square) (z : ℤ) : Bond :=
  ((min e.1.1 e.2.1, min e.1.2 e.2.2, z), if e.1.1 = e.2.1 then 1 else 0)

private theorem sqAdj_four {x y : Square} (h : SqAdj x y) :
    (y.1 = x.1 + 1 ∧ y.2 = x.2) ∨
    (x.1 = y.1 + 1 ∧ x.2 = y.2) ∨
    (y.1 = x.1 ∧ y.2 = x.2 + 1) ∨
    (x.1 = y.1 ∧ x.2 = y.2 + 1) := by
  simp only [SqAdj] at h
  omega

/-- A directed arrow is a physical reference plaquette, independently of its orientation. -/
theorem budgetArrowBond_reference (h : Square → ℤ) (e : Square × Square) (z : ℤ)
    (he : SqAdj e.1 e.2) (hz : z ∈ arrowLevels (sosSpin h) e.1 e.2) :
    IsReferencePlaquette (sosSpin h) (budgetArrowBond e z) := by
  rcases e with ⟨⟨x, y⟩, ⟨u, v⟩⟩
  have hlevels : ¬ z < h (x, y) ∧ z < h (u, v) := by
    change decide (z < h (x, y)) = false ∧ decide (z < h (u, v)) = true at hz
    exact ⟨of_decide_eq_false hz.1, of_decide_eq_true hz.2⟩
  rcases sqAdj_four he with hxy | hxy | hxy | hxy <;>
    rcases hxy with ⟨h₁, h₂⟩ <;>
    simp [budgetArrowBond, IsReferencePlaquette, TiltedIsing.unitVec, sosSpin,
      min_def, h₁, h₂] <;> split_ifs <;> simp_all <;> omega

/-- The bond carrier forgets only the arrow orientation; the two spins recover it. Thus
physical reference plaquettes are counted with exactly one directed occurrence. -/
theorem budgetArrowBond_inj (h : Square → ℤ) (e f : Square × Square) (z w : ℤ)
    (he : SqAdj e.1 e.2) (hf : SqAdj f.1 f.2)
    (hz : z ∈ arrowLevels (sosSpin h) e.1 e.2)
    (hw : w ∈ arrowLevels (sosSpin h) f.1 f.2)
    (heq : budgetArrowBond e z = budgetArrowBond f w) : e = f ∧ z = w := by
  rcases e with ⟨⟨x, y⟩, ⟨u, v⟩⟩
  rcases f with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  have hz' : ¬ z < h (x, y) ∧ z < h (u, v) := by
    change decide (z < h (x, y)) = false ∧ decide (z < h (u, v)) = true at hz
    exact ⟨of_decide_eq_false hz.1, of_decide_eq_true hz.2⟩
  have hw' : ¬ w < h (a, b) ∧ w < h (c, d) := by
    change decide (w < h (a, b)) = false ∧ decide (w < h (c, d)) = true at hw
    exact ⟨of_decide_eq_false hw.1, of_decide_eq_true hw.2⟩
  rcases sqAdj_four he with he | he | he | he <;>
    rcases he with ⟨he₁, he₂⟩ <;>
    rcases sqAdj_four hf with hf | hf | hf | hf <;>
    rcases hf with ⟨hf₁, hf₂⟩ <;>
    simp_all [budgetArrowBond, min_def, Prod.mk.injEq] <;>
      simp_all [arrowLevels]

/-- The two endpoints of the physical bond are the endpoints of its directed arrow. -/
theorem budgetArrowBond_endpoints (e : Square × Square) (z : ℤ)
    (he : SqAdj e.1 e.2) :
    referenceBondSquares (budgetArrowBond e z) = e ∨
      referenceBondSquares (budgetArrowBond e z) = (e.2, e.1) := by
  rcases e with ⟨⟨x, y⟩, ⟨u, v⟩⟩
  rcases sqAdj_four he with he | he | he | he <;>
    rcases he with ⟨h₁, h₂⟩ <;>
    simp_all [referenceBondSquares, budgetArrowBond, TiltedIsing.unitVec, min_def,
      Prod.mk.injEq] <;> omega

private theorem incidentDirectedEdges_spec (S : Finset Square) (e : Square × Square)
    (he : e ∈ incidentDirectedEdges (S : Set Square) (by simp)) :
    SqAdj e.1 e.2 ∧ (e.1 ∈ S ∨ e.2 ∈ S) := by
  classical
  simp only [incidentDirectedEdges, Finset.finite_toSet_toFinset, Finset.mem_biUnion,
    directedEdgesAt, Finset.mem_union, Finset.mem_image] at he
  rcases he with ⟨x, hx, ⟨y, hy, he⟩ | ⟨y, hy, he⟩⟩ <;> subst e <;>
    simp only [squareNeighbors, Finset.mem_insert, Finset.mem_singleton] at hy <;>
    rcases hy with rfl | rfl | rfl | rfl <;>
    constructor <;> first | exact Or.inl hx | exact Or.inr hx | norm_num [SqAdj]

/-- The reference arrow multiplicity in an allowed neighborhood is bounded by the number of
its incident physical plaquettes in W. Opposite arrow directions cannot double count a face. -/
theorem budgetSupport_arrows_le_incident (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) (D : Finset Square)
    (hD : IsBudgetSupport h W D) :
    arrowsOn (sosSpin h) (defectNeighborhood D : Set Square) (by simp) ≤
      (W.filter fun q => ReferenceIncident (defectNeighborhood D) q.1).card := by
  classical
  let S := defectNeighborhood D
  let A := HorizontalEnergyOccurrences (sosSpin h) (S : Set Square) (by simp)
    (sosSpin_hasVerticalEnds h)
  have spec (a : Σ _e : Square × Square, ℤ) (ha : a ∈ A) :
      SqAdj a.1.1 a.1.2 ∧ a.2 ∈ arrowLevels (sosSpin h) a.1.1 a.1.2 ∧
        ReferenceIncident S (budgetArrowBond a.1 a.2) := by
    have ha' := Finset.mem_sigma.mp ha
    have he := incidentDirectedEdges_spec S a.1 ha'.1
    have hz : a.2 ∈ arrowLevels (sosSpin h) a.1.1 a.1.2 := by
      simpa using ha'.2
    refine ⟨he.1, hz, ?_⟩
    rcases budgetArrowBond_endpoints a.1 a.2 he.1 with hb | hb <;>
      simp only [ReferenceIncident, hb] <;> tauto
  let f : (Σ _e : Square × Square, ℤ) → ReferencePlaquette (sosSpin h) := fun a =>
    if ha : a ∈ A then
      ⟨budgetArrowBond a.1 a.2,
        budgetArrowBond_reference h a.1 a.2 (spec a ha).1 (spec a ha).2.1⟩
    else sosReferenceDot h (0, 0)
  have hf (a : Σ _e : Square × Square, ℤ) (ha : a ∈ A) :
      (f a).1 = budgetArrowBond a.1 a.2 := by simp [f, ha]
  have hcard : A.card ≤
      (W.filter fun q => ReferenceIncident S q.1).card := by
    apply Finset.card_le_card_of_injOn f
    · intro a ha
      apply Finset.mem_filter.mpr
      have hinc : ReferenceIncident S (f a).1 := by rw [hf a ha]; exact (spec a ha).2.2
      exact ⟨hD.2.2 (f a) hinc, hinc⟩
    · intro a ha b hb heq
      have hbond := congrArg Subtype.val heq
      rw [hf a ha, hf b hb] at hbond
      have hh := budgetArrowBond_inj h a.1 b.1 a.2 b.2
        (spec a ha).1 (spec b hb).1 (spec a ha).2.1 (spec b hb).2.1 hbond
      exact Sigma.ext hh.1 (by simpa [hh.1] using hh.2)
  have hcount : A.card = arrowsOn (sosSpin h) (S : Set Square) (by simp) := by
    simp only [A, HorizontalEnergyOccurrences, Finset.card_sigma, arrowsOn, arrows]
    apply Finset.sum_congr rfl
    intro e he
    exact (Set.ncard_eq_toFinset_card _
      (arrowLevels_finite (sosSpin_hasVerticalEnds h e.1)
        (sosSpin_hasVerticalEnds h e.2))).symm
  rw [hcount] at hcard
  exact hcard

/-- The total reference gradient seen by a compatible family is at most eighteen times
W's size, even when the one-square neighborhoods overlap
(the proof of Proposition 2.14 [`prop:positive-budget`]). -/
theorem compatible_arrows_sum_le (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) (F : Finset (Finset Square))
    (hF : BudgetCompatible F) (hallowed : ∀ D ∈ F, IsBudgetSupport h W D) :
    (∑ D ∈ F, arrowsOn (sosSpin h) (defectNeighborhood D : Set Square) (by simp)) ≤
      18 * W.card := by
  classical
  calc
    _ ≤ ∑ D ∈ F, (W.filter fun q =>
          ReferenceIncident (defectNeighborhood D) q.1).card :=
      Finset.sum_le_sum (fun D hD => budgetSupport_arrows_le_incident h W D (hallowed D hD))
    _ = ∑ q ∈ W, (F.filter fun D =>
          ReferenceIncident (defectNeighborhood D) q.1).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    _ ≤ ∑ _q ∈ W, 18 :=
      Finset.sum_le_sum (fun q _ => compatible_referenceIncidence_le F hF q.1)
    _ = 18 * W.card := by simp [Nat.mul_comm]

end TiltedIsing.Impl.Tetris

end
