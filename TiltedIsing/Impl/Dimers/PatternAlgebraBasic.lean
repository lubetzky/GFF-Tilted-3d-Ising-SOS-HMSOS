-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Grassmann.ExpAdd
public import TiltedIsing.Impl.Grassmann.Wick
public import TiltedIsing.Impl.Dimers.Patterns
import Mathlib.Tactic

/-!
# Pattern algebra on finite bipartite graphs

The finite graph version of the common pattern algebra in
the proof of Lemma 4.2 [`lem:pattern-algebra`]. The graph is represented by a finite set of edges
between two copies of `Fin n`. Patterns are all nonempty partial matchings in that edge set;
connectedness is not imposed, as required by the lemma at Lemma 4.2 [`lem:pattern-algebra`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Grassmann

/-- A finite bipartite graph on black and white vertex sets both indexed by `Fin n`.
This is the graph carrier of Lemma 4.2 [`lem:pattern-algebra`]. -/
structure FiniteBipartiteGraph (n : ℕ) where
  edges : Finset (Fin n × Fin n)

/-- A set of edges is a partial matching when no two different edges share a black or white
endpoint. -/
def IsBipartitePartialMatching {n : ℕ} (E : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ E, ∀ f ∈ E, e.1 = f.1 → e = f) ∧
    (∀ e ∈ E, ∀ f ∈ E, e.2 = f.2 → e = f)

/-- The vertices covered by a finite bipartite edge set. -/
@[expose] def bipartiteEdgeSupport {n : ℕ} (E : Finset (Fin n × Fin n)) :
    Finset (Fin n ⊕ Fin n) :=
  E.image (fun e => Sum.inl e.1) ∪ E.image (fun e => Sum.inr e.2)

/-- A nonempty partial matching in the finite graph. These are all nonempty partial matchings,
with no connectivity condition, as in Lemma 4.2 [`lem:pattern-algebra`]. -/
def IsBipartitePattern {n : ℕ} (G : FiniteBipartiteGraph n)
    (P : Finset (Fin n × Fin n)) : Prop :=
  P.Nonempty ∧ P ⊆ G.edges ∧ IsBipartitePartialMatching P

/-- The coefficient index set of the pattern interaction. -/
abbrev BipartitePattern {n : ℕ} (G : FiniteBipartiteGraph n) :=
  {P : Finset (Fin n × Fin n) // IsBipartitePattern G P}

noncomputable instance bipartitePatternFintype {n : ℕ} (G : FiniteBipartiteGraph n) :
    Fintype (BipartitePattern G) := Fintype.ofFinite _

/-- A perfect matching is a permutation from black vertices to white vertices whose edges lie
in the graph. The associated matching edge set is `{(b,M b)}`. -/
abbrev BipartitePerfectMatching {n : ℕ} (G : FiniteBipartiteGraph n) :=
  {M : Equiv.Perm (Fin n) // ∀ b, (b, M b) ∈ G.edges}

noncomputable instance bipartitePerfectMatchingFintype {n : ℕ}
    (G : FiniteBipartiteGraph n) : Fintype (BipartitePerfectMatching G) :=
  Fintype.ofFinite _

/-- A pattern is contained in a perfect matching when each of its edges is used by that
matching. -/
def PatternContainedInMatching {n : ℕ} {G : FiniteBipartiteGraph n}
    (P : BipartitePattern G) (M : BipartitePerfectMatching G) : Prop :=
  ∀ e ∈ P.1, M.1 e.1 = e.2

/-- Two patterns have disjoint vertex support. -/
def BipartitePatternsVertexDisjoint {n : ℕ} {G : FiniteBipartiteGraph n}
    (P Q : BipartitePattern G) : Prop :=
  Disjoint (bipartiteEdgeSupport P.1) (bipartiteEdgeSupport Q.1)

/-- A family of patterns contributes to a matching when every pattern is contained in the
matching and the patterns have pairwise disjoint supports. -/
def IsAllowedBipartitePatternFamily {n : ℕ} {G : FiniteBipartiteGraph n}
    (M : BipartitePerfectMatching G) (C : Finset (BipartitePattern G)) : Prop :=
  ∀ P ∈ C, PatternContainedInMatching P M ∧
    ∀ Q ∈ C, P ≠ Q → BipartitePatternsVertexDisjoint P Q

/-- The disjoint-pattern polynomial of a finite bipartite matching, with the empty family
contributing one. -/
@[expose] noncomputable def bipartitePatternPolynomial {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (M : BipartitePerfectMatching G) : ℂ := by
  classical
  exact ∑ C ∈ (Finset.univ : Finset (Finset (BipartitePattern G))).filter
      (IsAllowedBipartitePatternFamily M),
    ∏ P ∈ C, c P

/-- Shift all edge sources incident to a vertex on the two-colored vertex set. -/
@[expose] def shiftBipartiteSources {n : ℕ} (A : Fin n × Fin n → ℂ)
    (v : Fin n ⊕ Fin n) (t : ℂ) : Fin n × Fin n → ℂ :=
  fun e => A e + if Sum.inl e.1 = v ∨ Sum.inr e.2 = v then t else 0

/-- The coefficient and source factor attached to one edge. -/
@[expose] noncomputable def bipartiteSourceWeight {n : ℕ} (K A : Fin n × Fin n → ℂ)
    (e : Fin n × Fin n) : ℂ := K e * Complex.exp (A e)

/-- The paired Grassmann factor attached to one edge. -/
@[expose] noncomputable def bipartiteEdgeGrassmannTerm {n : ℕ}
    (K A : Fin n × Fin n → ℂ) (e : Fin n × Fin n) : Algebra n :=
  bipartiteSourceWeight K A e • pair e.1 e.2

/-- The Grassmann monomial of a partial matching, in the fixed pair order. -/
@[expose] noncomputable def bipartitePatternGrassmannMonomial {n : ℕ}
    {G : FiniteBipartiteGraph n} (K A : Fin n × Fin n → ℂ)
    (P : BipartitePattern G) : Algebra n :=
  (∏ e ∈ P.1, bipartiteSourceWeight K A e) •
    (P.1.toList.map fun e => pair e.1 e.2).prod

/-- The interaction polynomial `V_A` from Lemma 4.2 [`lem:pattern-algebra`]. -/
@[expose] noncomputable def bipartitePatternPotential {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) : Algebra n :=
  ((Finset.univ : Finset (BipartitePattern G)).toList.map fun P =>
    c P • bipartitePatternGrassmannMonomial K A P).sum

/-- The finite interaction factors in the exponential, in a fixed order on the pattern type. -/
@[expose] noncomputable def bipartitePatternPotentialTerms {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) : List (Algebra n) :=
  (Finset.univ : Finset (BipartitePattern G)).toList.map fun P =>
    c P • bipartitePatternGrassmannMonomial K A P

/-- The pair for an edge is square-zero. -/
theorem bipartitePair_sq_zero {n : ℕ} (e : Fin n × Fin n) :
    (pair e.1 e.2 : Algebra n) ^ 2 = 0 := by
  change (psiB e.1 * psiW e.2) ^ 2 = 0
  exact generator_pair_sq_zero n
    (Pi.single (e.1.castLE (by omega)) 1)
    (Pi.single ⟨n + e.2.val, by omega⟩ 1)

/-- A product of black-white pairs is central in the exterior algebra. -/
theorem bipartitePairListProduct_commute {n : ℕ}
    (l : List (Fin n × Fin n)) (F : Algebra n) :
    Commute ((l.map fun e => pair e.1 e.2).prod) F := by
  induction l with
  | nil => simp
  | cons e l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (pair_commute e.1 e.2 F).mul_left ih

/-- If the list of pairs is nonempty, its product is square-zero. -/
theorem bipartitePairListProduct_sq_zero {n : ℕ}
    (l : List (Fin n × Fin n)) (hne : l ≠ []) :
    ((l.map fun e => pair e.1 e.2).prod : Algebra n) ^ 2 = 0 := by
  cases l with
  | nil => contradiction
  | cons e l =>
      simp only [List.map_cons, List.prod_cons]
      have hp : (pair e.1 e.2 : Algebra n) ^ 2 = 0 := bipartitePair_sq_zero e
      have hc : Commute (pair e.1 e.2 : Algebra n)
          ((l.map fun f => pair f.1 f.2).prod) :=
        pair_commute e.1 e.2 _
      rw [pow_two] at hp ⊢
      calc
        (pair e.1 e.2 * (l.map fun f => pair f.1 f.2).prod) *
            (pair e.1 e.2 * (l.map fun f => pair f.1 f.2).prod) =
          (pair e.1 e.2 * pair e.1 e.2) *
            ((l.map fun f => pair f.1 f.2).prod *
              (l.map fun f => pair f.1 f.2).prod) := by
                calc
                  _ = pair e.1 e.2 *
                      ((l.map fun f => pair f.1 f.2).prod * pair e.1 e.2) *
                      (l.map fun f => pair f.1 f.2).prod := by simp only [mul_assoc]
                  _ = pair e.1 e.2 *
                      (pair e.1 e.2 * (l.map fun f => pair f.1 f.2).prod) *
                      (l.map fun f => pair f.1 f.2).prod := by rw [hc.eq]
                  _ = _ := by simp only [mul_assoc]
        _ = 0 := by rw [hp]; simp

/-- Every interaction monomial is central. -/
theorem bipartitePatternGrassmannMonomial_commute {n : ℕ}
    {G : FiniteBipartiteGraph n} (P : BipartitePattern G)
    (K A : Fin n × Fin n → ℂ) (F : Algebra n) :
    Commute (bipartitePatternGrassmannMonomial K A P) F := by
  unfold bipartitePatternGrassmannMonomial
  change Commute
    ((∏ e ∈ P.1, bipartiteSourceWeight K A e) •
      (P.1.toList.map fun e => pair e.1 e.2).prod) F
  have hc : Commute ((P.1.toList.map fun e => pair e.1 e.2).prod) F :=
    bipartitePairListProduct_commute P.1.toList F
  change ((∏ e ∈ P.1, bipartiteSourceWeight K A e) •
      (P.1.toList.map fun e => pair e.1 e.2).prod) * F =
    F * ((∏ e ∈ P.1, bipartiteSourceWeight K A e) •
      (P.1.toList.map fun e => pair e.1 e.2).prod)
  rw [smul_mul_assoc, mul_smul_comm]
  exact congrArg (fun z => (∏ e ∈ P.1, bipartiteSourceWeight K A e) • z) hc.eq

/-- Every interaction monomial is square-zero because each pattern is nonempty and contains a
square-zero pair; the even pairs commute, so the chosen pair can be brought next to itself. -/
theorem bipartitePatternGrassmannMonomial_sq_zero {n : ℕ}
    {G : FiniteBipartiteGraph n} (P : BipartitePattern G)
    (K A : Fin n × Fin n → ℂ) :
    (bipartitePatternGrassmannMonomial K A P) ^ 2 = 0 := by
  classical
  have hne : P.1.toList ≠ [] := by
    intro h
    have : P.1 = ∅ := Finset.toList_eq_nil.mp h
    exact P.2.1.ne_empty this
  cases hl : P.1.toList with
  | nil => contradiction
  | cons e l =>
      have hp : (pair e.1 e.2 : Algebra n) ^ 2 = 0 := bipartitePair_sq_zero e
      have hc : Commute (pair e.1 e.2 : Algebra n)
          ((l.map fun f => pair f.1 f.2).prod) := pair_commute e.1 e.2 _
      unfold bipartitePatternGrassmannMonomial
      rw [hl]
      simp only [List.map_cons, List.prod_cons]
      let a : ℂ := ∏ e ∈ P.1, bipartiteSourceWeight K A e
      let r : Algebra n := (l.map fun f => pair f.1 f.2).prod
      change (a • (pair e.1 e.2 * r)) ^ 2 = 0
      rw [pow_two]
      calc
        (a • (pair e.1 e.2 * r)) * (a • (pair e.1 e.2 * r)) =
            (a * a) • ((pair e.1 e.2 * r) * (pair e.1 e.2 * r)) := by
              simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
        _ = 0 := by
          have hp' : pair e.1 e.2 * pair e.1 e.2 = 0 := by
            simpa only [pow_two] using hp
          have hprod : (pair e.1 e.2 * r) * (pair e.1 e.2 * r) = 0 := by
            calc
              (pair e.1 e.2 * r) * (pair e.1 e.2 * r) =
                  (pair e.1 e.2 * pair e.1 e.2) * (r * r) := by
                    calc
                      _ = pair e.1 e.2 * (r * pair e.1 e.2) * r := by
                        simp only [mul_assoc]
                      _ = pair e.1 e.2 * (pair e.1 e.2 * r) * r := by rw [hc.eq]
                      _ = _ := by simp only [mul_assoc]
              _ = 0 := by rw [hp']; simp
          rw [hprod]
          simp

/-- The exact finite exponential of the interaction. Its cutoff is valid on this full
carrier because every summand is square-zero and all summands commute. -/
@[expose] noncomputable def bipartitePatternPotentialExp {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) : Algebra n := by
  let terms := bipartitePatternPotentialTerms c K A
  exact finiteExp (terms.length + 1) terms.sum

/-- The interaction exponential factors into one `1 + c(P) Ψ(P,A)` factor per pattern. -/
theorem bipartitePatternPotentialExp_eq_prod {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) :
    bipartitePatternPotentialExp c K A =
      (bipartitePatternPotentialTerms c K A |>.map fun x => 1 + x).prod := by
  classical
  let terms := bipartitePatternPotentialTerms c K A
  change finiteExp (terms.length + 1) terms.sum = (terms.map fun x => 1 + x).prod
  apply finiteExp_list_sum_sq_zero
  · intro x hx y hy
    have hx' : ∃ P, x = c P • bipartitePatternGrassmannMonomial K A P := by
      dsimp [terms, bipartitePatternPotentialTerms] at hx
      rcases List.mem_map.mp hx with ⟨P, _, hP⟩
      exact ⟨P, hP.symm⟩
    have hy' : ∃ P, y = c P • bipartitePatternGrassmannMonomial K A P := by
      dsimp [terms, bipartitePatternPotentialTerms] at hy
      rcases List.mem_map.mp hy with ⟨P, _, hP⟩
      exact ⟨P, hP.symm⟩
    rcases hx' with ⟨P, rfl⟩
    rcases hy' with ⟨Q, rfl⟩
    exact (bipartitePatternGrassmannMonomial_commute P K A
      (c Q • bipartitePatternGrassmannMonomial K A Q)).smul_left (c P)
  · intro x hx
    have hx' : ∃ P, x = c P • bipartitePatternGrassmannMonomial K A P := by
      dsimp [terms, bipartitePatternPotentialTerms] at hx
      rcases List.mem_map.mp hx with ⟨P, _, hP⟩
      exact ⟨P, hP.symm⟩
    rcases hx' with ⟨P, rfl⟩
    rw [pow_two]
    calc
      (c P • bipartitePatternGrassmannMonomial K A P) *
          (c P • bipartitePatternGrassmannMonomial K A P) =
        (c P * c P) •
          (bipartitePatternGrassmannMonomial K A P *
            bipartitePatternGrassmannMonomial K A P) := by
              simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = 0 := by
        have hmono : bipartitePatternGrassmannMonomial K A P *
            bipartitePatternGrassmannMonomial K A P = 0 := by
          simpa only [pow_two] using bipartitePatternGrassmannMonomial_sq_zero P K A
        rw [hmono]
        simp

/-- The free quadratic edge factors in the source exponential, in a fixed finite order. -/
@[expose] noncomputable def bipartiteQuadraticTerms {n : ℕ}
    {G : FiniteBipartiteGraph n} (K A : Fin n × Fin n → ℂ) : List (Algebra n) :=
  G.edges.toList.map fun e => bipartiteEdgeGrassmannTerm K A e

/-- The free quadratic edge factor is central. -/
theorem bipartiteEdgeGrassmannTerm_commute {n : ℕ}
    (K A : Fin n × Fin n → ℂ) (e : Fin n × Fin n) (F : Algebra n) :
    Commute (bipartiteEdgeGrassmannTerm K A e) F := by
  unfold bipartiteEdgeGrassmannTerm
  exact (pair_commute e.1 e.2 F).smul_left (bipartiteSourceWeight K A e)

/-- The free quadratic edge factor is square-zero. -/
theorem bipartiteEdgeGrassmannTerm_sq_zero {n : ℕ}
    (K A : Fin n × Fin n → ℂ) (e : Fin n × Fin n) :
    (bipartiteEdgeGrassmannTerm K A e) ^ 2 = 0 := by
  unfold bipartiteEdgeGrassmannTerm
  rw [pow_two]
  calc
    (bipartiteSourceWeight K A e • pair e.1 e.2) *
        (bipartiteSourceWeight K A e • pair e.1 e.2) =
      (bipartiteSourceWeight K A e * bipartiteSourceWeight K A e) •
        (pair e.1 e.2 * pair e.1 e.2) := by
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    _ = 0 := by
      have hp : pair e.1 e.2 * pair e.1 e.2 = 0 := by
        simpa only [pow_two] using bipartitePair_sq_zero e
      rw [hp]
      simp

/-- The complete exponent in the finite graph version of Lemma 4.2 [`lem:pattern-algebra`]. -/
@[expose] noncomputable def bipartiteGrassmannExponentTerms {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) : List (Algebra n) :=
  bipartiteQuadraticTerms (G := G) K A ++ bipartitePatternPotentialTerms c K A

/-- The exponent is the sum of the free edge quadratic and the pattern interaction. -/
@[expose] noncomputable def bipartiteGrassmannExponent {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) : Algebra n :=
  (bipartiteGrassmannExponentTerms c K A).sum

/-- The exact finite exponential of the combined Grassmann exponent. The truncation is exact
because its summands are commuting square-zero elements. -/
@[expose] noncomputable def bipartiteGrassmannExponential {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) : Algebra n := by
  let terms := bipartiteGrassmannExponentTerms c K A
  exact finiteExp (terms.length + 1) terms.sum

/-- The unnormalized finite bipartite Berezin integral in the common pattern identity. -/
@[expose] noncomputable def bipartitePatternBerezinIntegral {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) : ℂ :=
  berezin n (bipartiteGrassmannExponential c K A)

/-- The combined Grassmann exponential expands into the free edge factors and the interaction
pattern factors, exactly as in the first proof step of the proof of Lemma 4.2 [`lem:pattern-algebra`]. -/
theorem bipartiteGrassmannExponential_eq_prod {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) :
    bipartiteGrassmannExponential c K A =
      (bipartiteGrassmannExponentTerms c K A |>.map fun x => 1 + x).prod := by
  classical
  let terms := bipartiteGrassmannExponentTerms c K A
  change finiteExp (terms.length + 1) terms.sum = (terms.map fun x => 1 + x).prod
  apply finiteExp_list_sum_sq_zero
  · intro x hx y hy
    dsimp [terms, bipartiteGrassmannExponentTerms] at hx hy
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hy with hy | hy
      · dsimp [bipartiteQuadraticTerms] at hx hy
        rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
        rcases List.mem_map.mp hy with ⟨f, _, rfl⟩
        exact bipartiteEdgeGrassmannTerm_commute K A e _
      · dsimp [bipartitePatternPotentialTerms] at hy
        rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
        rcases List.mem_map.mp hy with ⟨P, _, rfl⟩
        exact bipartiteEdgeGrassmannTerm_commute K A e _
    · rcases List.mem_append.mp hy with hy | hy
      · dsimp [bipartitePatternPotentialTerms] at hx
        rcases List.mem_map.mp hx with ⟨P, _, rfl⟩
        rcases List.mem_map.mp hy with ⟨e, _, rfl⟩
        exact (bipartitePatternGrassmannMonomial_commute P K A
          (bipartiteEdgeGrassmannTerm K A e)).smul_left (c P)
      · dsimp [bipartitePatternPotentialTerms] at hx hy
        rcases List.mem_map.mp hx with ⟨P, _, rfl⟩
        rcases List.mem_map.mp hy with ⟨Q, _, rfl⟩
        exact (bipartitePatternGrassmannMonomial_commute P K A
          (c Q • bipartitePatternGrassmannMonomial K A Q)).smul_left (c P)
  · intro x hx
    dsimp [terms, bipartiteGrassmannExponentTerms] at hx
    rcases List.mem_append.mp hx with hx | hx
    · dsimp [bipartiteQuadraticTerms] at hx
      rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
      exact bipartiteEdgeGrassmannTerm_sq_zero K A e
    · dsimp [bipartitePatternPotentialTerms] at hx
      rcases List.mem_map.mp hx with ⟨P, _, rfl⟩
      rw [pow_two]
      calc
        (c P • bipartitePatternGrassmannMonomial K A P) *
            (c P • bipartitePatternGrassmannMonomial K A P) =
          (c P * c P) •
            (bipartitePatternGrassmannMonomial K A P *
              bipartitePatternGrassmannMonomial K A P) := by
                simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
        _ = 0 := by
          have hmono : bipartitePatternGrassmannMonomial K A P *
              bipartitePatternGrassmannMonomial K A P = 0 := by
            simpa only [pow_two] using bipartitePatternGrassmannMonomial_sq_zero P K A
          rw [hmono]
          simp

/-- The ordered product of `1 + f a` expands over subfamilies of a noduplicated list. The
selected factors retain their order from the original list, so this lemma also applies to
noncommutative coefficient algebras when the factors are central. -/
private theorem list_prod_one_add_eq_powerset {α R : Type*} [DecidableEq α] [Ring R]
    (l : List α) (hl : l.Nodup) (f : α → R) :
    (l.map fun a => 1 + f a).prod =
      ∑ C ∈ l.toFinset.powerset, ((l.filter fun a => a ∈ C).map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ha : a ∉ l.toFinset := by
        intro h
        exact (List.nodup_cons.mp hl).1 (List.mem_toFinset.mp h)
      have htail := ih (List.nodup_cons.mp hl).2
      simp only [List.map_cons, List.prod_cons, List.toFinset_cons] at htail ⊢
      rw [Finset.sum_powerset_insert ha]
      simp only [List.filter_cons]
      have hleft : ∀ C ∈ l.toFinset.powerset,
          ((if a ∈ C then a :: l.filter (fun x => x ∈ C) else
            l.filter (fun x => x ∈ C)).map f).prod =
          ((l.filter (fun x => x ∈ C)).map f).prod := by
        intro C hC
        have hac : a ∉ C := fun hac => ha (Finset.mem_powerset.mp hC hac)
        simp [hac]
      have hright : ∀ C ∈ l.toFinset.powerset,
          ((if a ∈ insert a C then a :: l.filter (fun x => x ∈ insert a C) else
            l.filter (fun x => x ∈ insert a C)).map f).prod =
          f a * ((l.filter (fun x => x ∈ C)).map f).prod := by
        intro C hC
        have hac : a ∉ C := fun hac => ha (Finset.mem_powerset.mp hC hac)
        have hfilter : l.filter (fun x => x = a ∨ x ∈ C) =
            l.filter (fun x => x ∈ C) := by
          apply List.filter_congr
          intro x hx
          have hxa : x ≠ a := by
            intro hxa
            subst x
            exact ha (List.mem_toFinset.mpr hx)
          simp [hxa]
        rw [if_pos (Finset.mem_insert_self a C)]
        simp only [List.map_cons, List.prod_cons, Finset.mem_insert]
        rw [hfilter]
      have hs₁ := Finset.sum_congr rfl hleft
      have hs₂ := Finset.sum_congr rfl hright
      simp only [decide_eq_true_eq] at hs₁ hs₂ ⊢
      calc
        (1 + f a) * (l.map fun a => 1 + f a).prod =
            (l.map fun a => 1 + f a).prod +
              f a * (l.map fun a => 1 + f a).prod := by
                rw [add_mul, one_mul]
        _ = (∑ C ∈ l.toFinset.powerset,
              ((l.filter fun a => a ∈ C).map f).prod) +
              f a * (∑ C ∈ l.toFinset.powerset,
                ((l.filter fun a => a ∈ C).map f).prod) := by rw [htail]
        _ = (∑ C ∈ l.toFinset.powerset,
              ((l.filter fun a => a ∈ C).map f).prod) +
              ∑ C ∈ l.toFinset.powerset,
                f a * ((l.filter fun a => a ∈ C).map f).prod := by rw [Finset.mul_sum]
        _ = _ := by rw [← hs₁, ← hs₂]

/-- The Grassmann factor indexed by a chosen finite family of patterns, using the same fixed
pattern order as `bipartitePatternPotentialTerms` (the proof of Lemma 4.2 [`lem:pattern-algebra`]). -/
noncomputable def bipartitePatternFamilyTerm {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) (C : Finset (BipartitePattern G)) : Algebra n :=
  ((Finset.univ : Finset (BipartitePattern G)).toList.filter (fun P => P ∈ C) |>.map
    fun P => c P • bipartitePatternGrassmannMonomial K A P).prod

/-- Expanding `exp(V_A)` gives one term for each finite family of patterns, as in the proof of Lemma 4.2 [`lem:pattern-algebra`]. Families with overlapping supports are retained in this expansion before the
support-disjointness reduction. -/
theorem bipartitePatternPotentialExp_eq_family_sum {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) :
    bipartitePatternPotentialExp c K A =
      ∑ C : Finset (BipartitePattern G), bipartitePatternFamilyTerm c K A C := by
  classical
  rw [bipartitePatternPotentialExp_eq_prod]
  let l := (Finset.univ : Finset (BipartitePattern G)).toList
  have hl : l.Nodup := by dsimp [l]; exact Finset.nodup_toList _
  simp only [bipartitePatternPotentialTerms, List.map_map, Function.comp_def]
  change (l.map (fun P => 1 + c P • bipartitePatternGrassmannMonomial K A P)).prod = _
  rw [list_prod_one_add_eq_powerset l hl
    (fun P => c P • bipartitePatternGrassmannMonomial K A P)]
  simp [bipartitePatternFamilyTerm, l, Finset.powerset_univ]

/-- The edges of a pattern incident to a specified black or white vertex. -/
@[expose] def bipartitePatternIncidentEdges {n : ℕ}
    {G : FiniteBipartiteGraph n} (P : BipartitePattern G) (v : Fin n ⊕ Fin n) :
    Finset (Fin n × Fin n) :=
  P.1.filter fun e => Sum.inl e.1 = v ∨ Sum.inr e.2 = v

/-- A partial matching contains at most one edge incident to any vertex. -/
theorem bipartitePatternIncidentEdges_card_le_one {n : ℕ}
    {G : FiniteBipartiteGraph n} (P : BipartitePattern G) (v : Fin n ⊕ Fin n) :
    (bipartitePatternIncidentEdges P v).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro e he f hf
  rcases v with b | w
  · have he' := Finset.mem_filter.mp he
    have hf' := Finset.mem_filter.mp hf
    simp only [Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl] at he' hf'
    exact P.2.2.2.1 e he'.1 f hf'.1
      ((he'.2.resolve_right (by trivial)).trans (hf'.2.resolve_right (by trivial)).symm)
  · have he' := Finset.mem_filter.mp he
    have hf' := Finset.mem_filter.mp hf
    simp only [Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl] at he' hf'
    exact P.2.2.2.2 e he'.1 f hf'.1
      ((he'.2.resolve_left (by trivial)).trans (hf'.2.resolve_left (by trivial)).symm)

/-- An incident pattern edge exists exactly when the vertex belongs to the pattern support. -/
theorem bipartitePatternIncidentEdges_nonempty_iff {n : ℕ}
    {G : FiniteBipartiteGraph n} (P : BipartitePattern G) (v : Fin n ⊕ Fin n) :
    (bipartitePatternIncidentEdges P v).Nonempty ↔ v ∈ bipartiteEdgeSupport P.1 := by
  classical
  cases v with
  | inl b =>
      constructor
      · rintro ⟨e, he⟩
        rcases Finset.mem_filter.mp he with ⟨heP, heinc⟩
        rcases heinc with heq | heq
        · have hbe : e.1 = b := Sum.inl.inj heq
          rw [bipartiteEdgeSupport]
          exact Finset.mem_union.mpr <| Or.inl <|
            Finset.mem_image.mpr ⟨e, heP, congrArg Sum.inl hbe⟩
        · cases heq
      · intro hv
        rw [bipartiteEdgeSupport] at hv
        rcases Finset.mem_union.mp hv with hv | hv
        · rcases Finset.mem_image.mp hv with ⟨e, he, heq⟩
          refine ⟨e, Finset.mem_filter.mpr ⟨he, Or.inl ?_⟩⟩
          exact congrArg Sum.inl (Sum.inl.inj heq)
        · rcases Finset.mem_image.mp hv with ⟨e, _, heq⟩
          cases heq
  | inr w =>
      constructor
      · rintro ⟨e, he⟩
        rcases Finset.mem_filter.mp he with ⟨heP, heinc⟩
        rcases heinc with heq | heq
        · cases heq
        · have hwe : e.2 = w := Sum.inr.inj heq
          rw [bipartiteEdgeSupport]
          exact Finset.mem_union.mpr <| Or.inr <|
            Finset.mem_image.mpr ⟨e, heP, congrArg Sum.inr hwe⟩
      · intro hv
        rw [bipartiteEdgeSupport] at hv
        rcases Finset.mem_union.mp hv with hv | hv
        · rcases Finset.mem_image.mp hv with ⟨e, _, heq⟩
          cases heq
        · rcases Finset.mem_image.mp hv with ⟨e, he, heq⟩
          refine ⟨e, Finset.mem_filter.mpr ⟨he, Or.inr ?_⟩⟩
          exact congrArg Sum.inr (Sum.inr.inj heq)

/-- The number of incident edges is the support indicator: zero or one. -/
theorem bipartitePatternIncidentEdges_card {n : ℕ}
    {G : FiniteBipartiteGraph n} (P : BipartitePattern G) (v : Fin n ⊕ Fin n) :
    (bipartitePatternIncidentEdges P v).card =
      if v ∈ bipartiteEdgeSupport P.1 then 1 else 0 := by
  classical
  by_cases hv : v ∈ bipartiteEdgeSupport P.1
  · have hnonempty : (bipartitePatternIncidentEdges P v).Nonempty :=
      bipartitePatternIncidentEdges_nonempty_iff P v |>.mpr hv
    have hpos : 0 < (bipartitePatternIncidentEdges P v).card :=
      Finset.card_pos.mpr hnonempty
    have hle := bipartitePatternIncidentEdges_card_le_one P v
    simp [hv, Nat.le_antisymm hle hpos]
  · have hnonempty : ¬ (bipartitePatternIncidentEdges P v).Nonempty := by
      intro h
      exact hv (bipartitePatternIncidentEdges_nonempty_iff P v |>.mp h)
    have hempty : bipartitePatternIncidentEdges P v = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hnonempty
    simp [hv, hempty]

/-- The scalar edge-weight product of an interaction monomial transforms by one `exp t` for
each pattern edge incident to the shifted vertex. -/
theorem bipartitePatternSourceProduct_shift {n : ℕ}
    {G : FiniteBipartiteGraph n} (P : BipartitePattern G)
    (K A : Fin n × Fin n → ℂ) (v : Fin n ⊕ Fin n) (t : ℂ) :
    (∏ e ∈ P.1, bipartiteSourceWeight K (shiftBipartiteSources A v t) e) =
      Complex.exp (t * (bipartitePatternIncidentEdges P v).card) *
        ∏ e ∈ P.1, bipartiteSourceWeight K A e := by
  classical
  unfold bipartiteSourceWeight shiftBipartiteSources bipartitePatternIncidentEdges
  calc
    (∏ e ∈ P.1, K e * Complex.exp
        (A e + if Sum.inl e.1 = v ∨ Sum.inr e.2 = v then t else 0)) =
      (∏ e ∈ P.1, K e * Complex.exp (A e)) *
        (∏ e ∈ P.1, Complex.exp
          (if Sum.inl e.1 = v ∨ Sum.inr e.2 = v then t else 0)) := by
        calc
          (∏ e ∈ P.1, K e * Complex.exp
              (A e + if Sum.inl e.1 = v ∨ Sum.inr e.2 = v then t else 0)) =
              ∏ e ∈ P.1, (K e * Complex.exp (A e)) *
                Complex.exp (if Sum.inl e.1 = v ∨ Sum.inr e.2 = v then t else 0) := by
                  apply Finset.prod_congr rfl
                  intro e he
                  rw [Complex.exp_add]
                  ring
          _ = (∏ e ∈ P.1, K e * Complex.exp (A e)) *
                (∏ e ∈ P.1, Complex.exp
                  (if Sum.inl e.1 = v ∨ Sum.inr e.2 = v then t else 0)) :=
                Finset.prod_mul_distrib
    _ = Complex.exp (t * (P.1.filter
          (fun e => Sum.inl e.1 = v ∨ Sum.inr e.2 = v)).card) *
          ∏ e ∈ P.1, K e * Complex.exp (A e) := by
        rw [← Complex.exp_sum]
        have hsum :
            (∑ e ∈ P.1, if Sum.inl e.1 = v ∨ Sum.inr e.2 = v then t else 0) =
              t * ((P.1.filter
                (fun e => Sum.inl e.1 = v ∨ Sum.inr e.2 = v)).card : ℂ) := by
          rw [← Finset.sum_filter]
          simp [mul_comm]
        rw [hsum]
        ring

/-- The Grassmann interaction monomial transforms by `exp t` precisely when its support
contains the shifted vertex; the exponent is written as its incident-edge count. -/
theorem bipartitePatternGrassmannMonomial_shift {n : ℕ}
    {G : FiniteBipartiteGraph n} (P : BipartitePattern G)
    (K A : Fin n × Fin n → ℂ) (v : Fin n ⊕ Fin n) (t : ℂ) :
    bipartitePatternGrassmannMonomial K (shiftBipartiteSources A v t) P =
      Complex.exp (t * (bipartitePatternIncidentEdges P v).card) •
        bipartitePatternGrassmannMonomial K A P := by
  unfold bipartitePatternGrassmannMonomial
  rw [bipartitePatternSourceProduct_shift]
  rw [smul_smul]

/-- The source gauge factor for an interaction monomial is `exp(t)` exactly when the shifted
vertex lies in its support. -/
theorem bipartitePatternGrassmannMonomial_shift_indicator {n : ℕ}
    {G : FiniteBipartiteGraph n} (P : BipartitePattern G)
    (K A : Fin n × Fin n → ℂ) (v : Fin n ⊕ Fin n) (t : ℂ) :
    bipartitePatternGrassmannMonomial K (shiftBipartiteSources A v t) P =
      (if v ∈ bipartiteEdgeSupport P.1 then Complex.exp t else 1) •
        bipartitePatternGrassmannMonomial K A P := by
  rw [bipartitePatternGrassmannMonomial_shift, bipartitePatternIncidentEdges_card]
  split_ifs with hv <;> simp [hv]

/-- At radius `ρ`, the absolute Taylor majorant contributes one `exp ρ` factor for every
source edge in `P ∩ F₀`, hence the exact factor `exp (ρ |P ∩ F₀|)` from the proof of Lemma 4.2 [`lem:pattern-algebra`]. -/
theorem bipartitePatternTaylorFactor {n : ℕ}
    (P F₀ : Finset (Fin n × Fin n)) (ρ : ℝ) :
    ∏ _e ∈ P ∩ F₀, Real.exp ρ = Real.exp (ρ * ((P ∩ F₀).card : ℝ)) := by
  rw [Finset.prod_const]
  rw [← Real.exp_nat_mul]
  push_cast
  ring_nf

/-- The source sum of a perfect matching, expressed in white-vertex order. -/
@[expose] def bipartiteMatchingSourceSum {n : ℕ} {G : FiniteBipartiteGraph n}
    (M : BipartitePerfectMatching G) (A : Fin n × Fin n → ℂ) : ℂ :=
  ∑ b, A (b, M.1 b)

/-- The signed, source-weighted matching monomial. The permutation acts from black indices to
white indices, matching `berezin_permuted_pairs` in the Berezin module. -/
@[expose] noncomputable def bipartiteMatchingTerm {n : ℕ} {G : FiniteBipartiteGraph n}
    (K A : Fin n × Fin n → ℂ) (M : BipartitePerfectMatching G) : ℂ :=
  (Equiv.Perm.sign M.1 : ℂ) *
    (∏ b, K (b, M.1 b)) * Complex.exp (bipartiteMatchingSourceSum M A)

/-- The full signed matching sum weighted by the disjoint-pattern polynomial. -/
@[expose] noncomputable def bipartitePatternMatchingSum {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) : ℂ :=
  ∑ M : BipartitePerfectMatching G,
    bipartiteMatchingTerm K A M * bipartitePatternPolynomial c M

/-- Extract the terms with a prescribed count, where the count is a function of the matching
alone. -/
@[expose] noncomputable def bipartitePatternMatchingCount {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) (count : BipartitePerfectMatching G → ℕ) (k : ℕ) : ℂ := by
  classical
  exact ∑ M ∈ (Finset.univ : Finset (BipartitePerfectMatching G)).filter
      (fun M => count M = k),
    bipartiteMatchingTerm K A M * bipartitePatternPolynomial c M

/-- A perfect matching has exactly one edge incident to any fixed black or white vertex. The
source sum therefore gains `t` under the local source shift from the proof of Lemma 4.2 [`lem:pattern-algebra`]. -/
theorem bipartiteMatchingSourceSum_shift {n : ℕ}
    {G : FiniteBipartiteGraph n} (M : BipartitePerfectMatching G)
    (A : Fin n × Fin n → ℂ) (v : Fin n ⊕ Fin n) (t : ℂ) :
    bipartiteMatchingSourceSum M (shiftBipartiteSources A v t) =
      bipartiteMatchingSourceSum M A + t := by
  classical
  cases v with
  | inl b =>
      simp only [bipartiteMatchingSourceSum, shiftBipartiteSources,
        Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl]
      rw [Finset.sum_add_distrib]
      simp
  | inr w₀ =>
      let b₀ : Fin n := M.1.symm w₀
      have hM : M.1 b₀ = w₀ := by simp [b₀]
      simp only [bipartiteMatchingSourceSum, shiftBipartiteSources,
        Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl]
      rw [Finset.sum_add_distrib]
      have heq : ∀ b : Fin n, M.1 b = w₀ ↔ b = b₀ := by
        intro b
        constructor
        · intro hw
          apply M.1.injective
          simpa [b₀] using hw
        · rintro rfl
          exact hM
      have hsum : (∑ b : Fin n, if M.1 b = w₀ then t else 0) = t := by
        calc
          (∑ b : Fin n, if M.1 b = w₀ then t else 0) =
              ∑ b : Fin n, if b = b₀ then t else 0 := by simp_rw [heq]
          _ = t := by simp
      simp only [false_or, hsum]

/-- A matching term transforms by `exp t` under a vertex gauge shift. -/
theorem bipartiteMatchingTerm_shift {n : ℕ} {G : FiniteBipartiteGraph n}
    (K A : Fin n × Fin n → ℂ) (M : BipartitePerfectMatching G)
    (v : Fin n ⊕ Fin n) (t : ℂ) :
    bipartiteMatchingTerm K (shiftBipartiteSources A v t) M =
      Complex.exp t * bipartiteMatchingTerm K A M := by
  rw [bipartiteMatchingTerm, bipartiteMatchingTerm,
    bipartiteMatchingSourceSum_shift, Complex.exp_add]
  ring

/-- The full matching sum transforms by `exp t` under a vertex gauge shift. -/
theorem bipartitePatternMatchingSum_shift {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) (v : Fin n ⊕ Fin n) (t : ℂ) :
    bipartitePatternMatchingSum c K (shiftBipartiteSources A v t) =
      Complex.exp t * bipartitePatternMatchingSum c K A := by
  classical
  unfold bipartitePatternMatchingSum
  simp_rw [bipartiteMatchingTerm_shift]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]

/-- The same vertex gauge multiplier factors through any fixed-count extraction, because the
count depends on the matching and does not change with the sources. -/
theorem bipartitePatternMatchingCount_shift {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) (count : BipartitePerfectMatching G → ℕ) (k : ℕ)
    (v : Fin n ⊕ Fin n) (t : ℂ) :
    bipartitePatternMatchingCount c K (shiftBipartiteSources A v t) count k =
      Complex.exp t * bipartitePatternMatchingCount c K A count k := by
  classical
  unfold bipartitePatternMatchingCount
  simp_rw [bipartiteMatchingTerm_shift]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]

/-- The source Taylor and vertex-gauge clauses of the proof of Lemma 4.2 [`lem:pattern-algebra`], collected for a finite
bipartite graph. The matching count is any fixed function of the matching, so extraction does
not alter the gauge multiplier. -/
theorem patternAlgebraSourceClauses {n : ℕ} {G : FiniteBipartiteGraph n} :
    (∀ (P F₀ : Finset (Fin n × Fin n)) (ρ : ℝ),
      ∏ _e ∈ P ∩ F₀, Real.exp ρ = Real.exp (ρ * ((P ∩ F₀).card : ℝ))) ∧
    (∀ (P : BipartitePattern G) (K A : Fin n × Fin n → ℂ)
        (v : Fin n ⊕ Fin n) (t : ℂ),
      bipartitePatternGrassmannMonomial K (shiftBipartiteSources A v t) P =
        (if v ∈ bipartiteEdgeSupport P.1 then Complex.exp t else 1) •
          bipartitePatternGrassmannMonomial K A P) ∧
    (∀ (c : BipartitePattern G → ℂ) (K A : Fin n × Fin n → ℂ)
        (v : Fin n ⊕ Fin n) (t : ℂ),
      bipartitePatternMatchingSum c K (shiftBipartiteSources A v t) =
        Complex.exp t * bipartitePatternMatchingSum c K A) ∧
    (∀ (c : BipartitePattern G → ℂ) (K A : Fin n × Fin n → ℂ)
        (count : BipartitePerfectMatching G → ℕ) (k : ℕ)
        (v : Fin n ⊕ Fin n) (t : ℂ),
      bipartitePatternMatchingCount c K (shiftBipartiteSources A v t) count k =
        Complex.exp t * bipartitePatternMatchingCount c K A count k) := by
  exact ⟨bipartitePatternTaylorFactor,
    bipartitePatternGrassmannMonomial_shift_indicator,
    bipartitePatternMatchingSum_shift,
    bipartitePatternMatchingCount_shift⟩

end TiltedIsing.Impl.Dimers

end
