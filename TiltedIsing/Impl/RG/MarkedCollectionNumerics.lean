-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedFatContainment

/-!
# The damped disjoint-collection estimate

The proof of Lemma 4.12 [`lem:marked-union-envelopes`] applies a finite product estimate to actual patterns,
not decompositions. Nonnegative activities are represented by `ℝ≥0`.
The supremum activity is defined, rather than supplied as a bound.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge
open scoped NNReal
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Classical.decEq _
local instance (n Θ₁ Θ₂ : ℕ+) : Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Fintype.ofFinite _

/-- The finite universe of nonempty connected quotient lozenge patterns,
the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. Patterns are counted once, without a tiling or
decomposition label. -/
def markedActivityPatterns (n Θ₁ Θ₂ : ℕ+) :
    Finset (Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :=
  Finset.univ.filter fun P => P.Nonempty ∧ TorusPatterns.IsLozengeMatching P ∧
    ((honeycombTorus n Θ₁ Θ₂).induce (TorusPatterns.lozengePatternSupport P : Set _)).Connected

/-- Damped nonnegative activity of an actual pattern, the proof of Lemma 4.12 [`lem:marked-union-envelopes`].
The activity w may already include the thin exponential enhancement. -/
def markedDampedActivity {n Θ₁ Θ₂ : ℕ+}
    (w : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) → ℝ≥0)
    (ζ : ℝ) (P : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) : ℝ≥0 :=
  w P * ⟨Real.exp (-ζ * P.card), (Real.exp_pos _).le⟩

/-- Coercing the damped activity gives the ordinary real exponential weight. -/
@[simp] theorem coe_markedDampedActivity {n Θ₁ Θ₂ : ℕ+}
    (w : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) → ℝ≥0)
    (ζ : ℝ) (P : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :
    (markedDampedActivity w ζ P : ℝ) = (w P : ℝ) * Real.exp (-ζ * P.card) := rfl

/-- The rooted activity sum in the proof of Lemma 4.12 [`lem:marked-union-envelopes`], for a specified triangle. -/
def markedRootActivity (n Θ₁ Θ₂ : ℕ+)
    (w : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) → ℝ≥0)
    (ζ : ℝ) (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) : ℝ≥0 :=
  ∑ P ∈ (markedActivityPatterns n Θ₁ Θ₂).filter
    (fun P => v ∈ TorusPatterns.lozengePatternSupport P), markedDampedActivity w ζ P

/-- The supremum over triangle roots, aβ of the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. The
quotient is finite; `sup` also handles empty activity families. -/
def markedActivitySup (n Θ₁ Θ₂ : ℕ+)
    (w : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) → ℝ≥0)
    (ζ : ℝ) : ℝ≥0 := Finset.univ.sup (markedRootActivity n Θ₁ Θ₂ w ζ)

/-- Connected patterns contained in U, with the actual triangle-support
disjointness required by the source collection sum (eq. (4.10) [`eq:disjoint-collection-budget`]). -/
def markedDisjointCollections (n Θ₁ Θ₂ : ℕ+)
    (U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :=
  (((markedActivityPatterns n Θ₁ Θ₂).filter (fun P => P ⊆ U)).powerset).filter
    (fun (F : Finset (Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))) =>
      ∀ P ∈ F, ∀ Q ∈ F, P ≠ Q →
        Disjoint (TorusPatterns.lozengePatternSupport P) (TorusPatterns.lozengePatternSupport Q))

/-- A nonempty lozenge pattern has a triangle endpoint. -/
theorem markedPatternSupport_nonempty {n Θ₁ Θ₂ : ℕ+}
    (P : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    (hP : P.Nonempty) : (TorusPatterns.lozengePatternSupport P).Nonempty := by
  obtain ⟨e, he⟩ := hP
  induction e using Sym2.ind with
  | _ v w =>
    exact ⟨v, Finset.mem_biUnion.mpr ⟨s(v, w), he, by simp⟩⟩

/-- Triangle-support disjointness implies tile disjointness. -/
theorem markedPatterns_disjoint_of_supports {n Θ₁ Θ₂ : ℕ+}
    {P Q : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    (h : Disjoint (TorusPatterns.lozengePatternSupport P) (TorusPatterns.lozengePatternSupport Q)) :
    Disjoint P Q := by
  apply Finset.disjoint_left.mpr
  intro e heP heQ
  induction e using Sym2.ind with
  | _ v w =>
    exact (Finset.disjoint_left.mp h) (a := v)
      (Finset.mem_biUnion.mpr ⟨s(v, w), heP, by simp⟩)
      (Finset.mem_biUnion.mpr ⟨s(v, w), heQ, by simp⟩)

/-- Disjoint collections use at most |U| tiles in total, the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. -/
theorem markedDisjointCollections_size {n Θ₁ Θ₂ : ℕ+}
    {U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    {F : Finset (Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))}
    (hF : F ∈ markedDisjointCollections n Θ₁ Θ₂ U) : ∑ P ∈ F, P.card ≤ U.card := by
  obtain ⟨hFS, hdisj⟩ := Finset.mem_filter.mp hF
  have hsub := Finset.mem_powerset.mp hFS
  have hcard : (F.biUnion id).card = ∑ P ∈ F, P.card := by
    apply Finset.card_biUnion
    intro P hP Q hQ hne
    exact markedPatterns_disjoint_of_supports (hdisj P hP Q hQ hne)
  have hU : F.biUnion id ⊆ U := by
    intro e he
    obtain ⟨P, hP, heP⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_filter.mp (hsub hP)).2 heP
  rw [← hcard]
  exact Finset.card_le_card hU

/-- Rooting bounds the sum of damped activities by |S(U)|aβ,
without choosing or counting presentations (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem markedDampedActivity_sum_le {n Θ₁ Θ₂ : ℕ+}
    (U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    (w : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) → ℝ≥0) (ζ : ℝ) :
    (∑ P ∈ (markedActivityPatterns n Θ₁ Θ₂).filter (fun P => P ⊆ U), markedDampedActivity w ζ P) ≤
      (TorusPatterns.lozengePatternSupport U).card * markedActivitySup n Θ₁ Θ₂ w ζ := by
  let S := (markedActivityPatterns n Θ₁ Θ₂).filter (fun P => P ⊆ U)
  let V := TorusPatterns.lozengePatternSupport U
  have hSV (P) (hP : P ∈ S) : TorusPatterns.lozengePatternSupport P ⊆ V := by
    intro v hv
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨e, (Finset.mem_filter.mp hP).2 he, hve⟩
  have hrooted (P) (hP : P ∈ S) : markedDampedActivity w ζ P ≤
      ∑ v ∈ V, if v ∈ TorusPatterns.lozengePatternSupport P then markedDampedActivity w ζ P else 0 := by
    have hne := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2.1
    obtain ⟨v, hv⟩ := markedPatternSupport_nonempty P hne
    apply le_trans _ (Finset.single_le_sum (fun _ _ => zero_le) (hSV P hP hv))
    simp only [hv, ite_true]
    rfl
  calc
    _ ≤ ∑ P ∈ S, ∑ v ∈ V, if v ∈ TorusPatterns.lozengePatternSupport P then markedDampedActivity w ζ P else 0 :=
      Finset.sum_le_sum (fun P hP => hrooted P hP)
    _ = ∑ v ∈ V, ∑ P ∈ S, if v ∈ TorusPatterns.lozengePatternSupport P then markedDampedActivity w ζ P else 0 :=
      Finset.sum_comm
    _ ≤ ∑ v ∈ V, markedRootActivity n Θ₁ Θ₂ w ζ v := by
      apply Finset.sum_le_sum
      intro v _
      rw [← Finset.sum_filter]
      change (∑ P ∈ S.filter _, markedDampedActivity w ζ P) ≤ _
      unfold markedRootActivity
      apply Finset.sum_le_sum_of_subset
      intro P hP
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1,
        (Finset.mem_filter.mp hP).2⟩
    _ ≤ ∑ _v ∈ V, markedActivitySup n Θ₁ Θ₂ w ζ := by
      apply Finset.sum_le_sum
      intro v _
      exact Finset.le_sup (Finset.mem_univ v)
    _ = _ := by simp [V]

/-- The disjoint-collection inequality of eq. (4.10) [`eq:disjoint-collection-budget`], for arbitrary
nonnegative enhanced activities w. For the source application set
w(P)=cᵗ(P)exp(Aβ|P|/2)+cᶠ(P). The supremum aβ is defined above;
its smallness is a separate activity-sum node and is not a premise here. -/
theorem disjointCollectionBudget (n Θ₁ Θ₂ : ℕ+)
    (U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    (hU : TorusPatterns.IsLozengeMatching U)
    (w : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) → ℝ≥0)
    (ζ : ℝ) (hζ : 0 ≤ ζ) :
    ((∑ F ∈ markedDisjointCollections n Θ₁ Θ₂ U, ∏ P ∈ F, w P : ℝ≥0) : ℝ) ≤
      Real.exp ((ζ + 2 * (markedActivitySup n Θ₁ Θ₂ w ζ : ℝ)) * U.card) := by
  let S := (markedActivityPatterns n Θ₁ Θ₂).filter (fun P => P ⊆ U)
  let a := markedActivitySup n Θ₁ Θ₂ w ζ
  have hsplit (F) : (∏ P ∈ F, (w P : ℝ)) =
      Real.exp (ζ * ∑ P ∈ F, (P.card : ℝ)) * ∏ P ∈ F, (markedDampedActivity w ζ P : ℝ) := by
    simp_rw [coe_markedDampedActivity]
    simp only [Finset.prod_mul_distrib,
      ← Real.exp_sum, ← Finset.mul_sum]
    rw [mul_left_comm, ← Real.exp_add]
    simp
  have hcomp (F) (hF : F ∈ markedDisjointCollections n Θ₁ Θ₂ U) :
      (∏ P ∈ F, (w P : ℝ)) ≤ Real.exp (ζ * U.card) *
        ∏ P ∈ F, (markedDampedActivity w ζ P : ℝ) := by
    rw [hsplit]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hζ
    exact_mod_cast markedDisjointCollections_size hF
  have hsum : (∑ P ∈ S, (markedDampedActivity w ζ P : ℝ)) ≤ 2 * U.card * (a : ℝ) := by
    have h := markedDampedActivity_sum_le U w ζ
    rw [TorusPatterns.lozengePatternSupport_card U hU] at h
    exact_mod_cast h
  calc
    _ = ∑ F ∈ markedDisjointCollections n Θ₁ Θ₂ U, ∏ P ∈ F, (w P : ℝ) := by norm_cast
    _ ≤ ∑ F ∈ markedDisjointCollections n Θ₁ Θ₂ U,
        Real.exp (ζ * U.card) * ∏ P ∈ F, (markedDampedActivity w ζ P : ℝ) := Finset.sum_le_sum hcomp
    _ = Real.exp (ζ * U.card) * ∑ F ∈ markedDisjointCollections n Θ₁ Θ₂ U,
        ∏ P ∈ F, (markedDampedActivity w ζ P : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (ζ * U.card) * ∑ F ∈ S.powerset, ∏ P ∈ F, (markedDampedActivity w ζ P : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      change (∑ F ∈ S.powerset.filter _, _) ≤ _
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro F _ _
      positivity
    _ = Real.exp (ζ * U.card) * ∏ P ∈ S, (1 + (markedDampedActivity w ζ P : ℝ)) := by
      rw [Finset.prod_one_add]
    _ ≤ Real.exp (ζ * U.card) * Real.exp (∑ P ∈ S, (markedDampedActivity w ζ P : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.prod_one_add_le_exp_sum S (fun _ => by positivity)) (Real.exp_nonneg _)
    _ ≤ Real.exp (ζ * U.card) * Real.exp (2 * U.card * (a : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [a]; ring

/-- The enhanced thin-plus-fat activity in eq. (4.10) [`eq:disjoint-collection-budget`]. -/
def markedEnhancedActivity {n Θ₁ Θ₂ : ℕ+}
    (ct cf : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) → ℝ≥0)
    (A : ℝ) (P : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) : ℝ≥0 :=
  ct P * ⟨Real.exp (A * P.card / 2), (Real.exp_pos _).le⟩ + cf P

/-- Eq. (4.10) [`eq:disjoint-collection-budget`]. This stronger
finite inequality holds for every nonnegative coefficient pair; it does
not assume the preceding activity-sum estimate. That separate node is
needed to show that its explicitly defined exponent tends to zero. -/
theorem markedUnionEnvelopes_disjointCollectionBudget (n Θ₁ Θ₂ : ℕ+)
    (U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    (hU : TorusPatterns.IsLozengeMatching U)
    (ct cf : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) → ℝ≥0)
    (A ζ : ℝ) (hζ : 0 ≤ ζ) :
    (∑ F ∈ markedDisjointCollections n Θ₁ Θ₂ U,
      ∏ P ∈ F, ((ct P : ℝ) * Real.exp (A * P.card / 2) + (cf P : ℝ))) ≤
      Real.exp ((ζ + 2 * (markedActivitySup n Θ₁ Θ₂
        (markedEnhancedActivity ct cf A) ζ : ℝ)) * U.card) := by
  have hb := disjointCollectionBudget n Θ₁ Θ₂ U hU (markedEnhancedActivity ct cf A) ζ hζ
  convert hb using 1
  push_cast
  apply Finset.sum_congr rfl
  intro F _
  apply Finset.prod_congr rfl
  intro P _
  rfl

end
end TiltedIsing.Impl.RG

/-!
## `eq:disjoint-collection-budget`

```lean
theorem markedUnionEnvelopes_disjointCollectionBudget (n Θ₁ Θ₂ : ℕ+)
    (U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    (hU : TorusPatterns.IsLozengeMatching U)
    (ct cf : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) → ℝ≥0)
    (A ζ : ℝ) (hζ : 0 ≤ ζ) :
    (∑ F ∈ markedDisjointCollections n Θ₁ Θ₂ U,
      ∏ P ∈ F, ((ct P : ℝ) * Real.exp (A * P.card / 2) + (cf P : ℝ))) ≤
      Real.exp ((ζ + 2 * (markedActivitySup n Θ₁ Θ₂
        (markedEnhancedActivity ct cf A) ζ : ℝ)) * U.card)
```

* Every admissible torus and connected partial matching U: `n Θ₁ Θ₂`, `U`, `hU`; the stronger inequality also permits disconnected or empty U.
* Nonnegative thin/fat coefficient activities: `ct cf` valued in `ℝ≥0`, with their real values displayed in the product.
* The thin enhancement: `Real.exp (A * P.card / 2)` inside each factor.
* The damping: `ζ`, with its source nonnegativity `hζ` (automatic for the sufficiently large β used in the source).
* All disjoint collections contained in U: `markedDisjointCollections`; its definition filters actual nonempty connected lozenge patterns by containment and pairwise disjoint TRIANGLE supports.
* Sum of enhanced products: the left-hand side, each pattern and collection counted once.
* Rooted activity supremum aβ: the DEFINED `markedActivitySup ... (markedEnhancedActivity ct cf A) ζ`, a finite supremum of the full rooted sums over patterns; no assumed activity bound replaces it.
* The exponent (ζβ+2aβ)|U|: the right-hand side. The factor 2 is derived from the exact support identity |S(U)|=2|U|.
* Smallness of aβ uniformly in volume belongs to `#activity-sum`; this inequality itself holds without that estimate and does not assert it.

-/
