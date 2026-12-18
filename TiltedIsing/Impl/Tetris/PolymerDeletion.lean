-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.Polymer

/-!
# Independent deletion of plane defect components

The local first-exit proof follows the proof of Lemma 2.11 [`lem:polymer-factorization`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

private def PathWithin (R : Cube → Cube → Prop) (D : Square → Prop) (a b : Cube) : Prop :=
  Relation.ReflTransGen
    (fun x y => D (squareOfCube x) ∧ D (squareOfCube y) ∧ R x y) a b

/-- Split a finite path at its first vertex outside a set of columns. -/
private theorem splitPathAtExit {R : Cube → Cube → Prop} {D : Square → Prop}
    {a b : Cube} (ha : D (squareOfCube a))
    (p : Relation.ReflTransGen R a b) :
    (PathWithin R D a b ∧ D (squareOfCube b)) ∨
      ∃ q y, PathWithin R D a q ∧ D (squareOfCube q) ∧ R q y ∧
        ¬ D (squareOfCube y) := by
  induction p with
  | refl => exact Or.inl ⟨.refl, ha⟩
  | @tail b c p hbc ih =>
      rcases ih with ⟨hp, hb⟩ | ⟨q, y, hp, hq, hqy, hy⟩
      · by_cases hc : D (squareOfCube c)
        · exact Or.inl ⟨Relation.ReflTransGen.tail hp ⟨hb, hc, hbc⟩, hc⟩
        · exact Or.inr ⟨b, c, hp, hb, hbc, hc⟩
      · exact Or.inr ⟨q, y, hp, hq, hqy, hy⟩

private theorem polymerDeletion_sosSpin_occupiedTail (h : Square → ℤ) {c : Cube}
    (hc : sosSpin h c = true) : InOccupiedLowerTail (sosSpin h) c := by
  have hcz : c.2.2 < h (c.1, c.2.1) := by simpa [sosSpin] using hc
  refine ⟨(c.1, c.2.1), h (c.1, c.2.1), rfl, rfl, hcz, ?_⟩
  intro z hz
  simp [sosSpin, hz]

private theorem polymerDeletion_sosSpin_vacantTail (h : Square → ℤ) {c : Cube}
    (hc : sosSpin h c = false) : InVacantUpperTail (sosSpin h) c := by
  have hcz : h (c.1, c.2.1) ≤ c.2.2 := by
    have hnot : ¬ c.2.2 < h (c.1, c.2.1) := by simpa [sosSpin] using hc
    omega
  refine ⟨(c.1, c.2.1), h (c.1, c.2.1), rfl, rfl, hcz, ?_⟩
  intro z hz
  simp [sosSpin, not_lt.mpr hz]

private theorem occupiedTail_transfer {σ τ : Cube → Bool} {c : Cube}
    (hcol : ∀ z, σ (c.1, c.2.1, z) = τ (c.1, c.2.1, z))
    (ht : InOccupiedLowerTail σ c) : InOccupiedLowerTail τ c := by
  rcases ht with ⟨x, L, hx, hy, hz, htail⟩
  refine ⟨x, L, hx, hy, hz, ?_⟩
  intro z hL
  have hcol' : σ (x.1, x.2, z) = τ (x.1, x.2, z) := by
    rw [← hx, ← hy]
    exact hcol z
  rw [← hcol']
  exact htail z hL

private theorem vacantTail_transfer {σ τ : Cube → Bool} {c : Cube}
    (hcol : ∀ z, σ (c.1, c.2.1, z) = τ (c.1, c.2.1, z))
    (ht : InVacantUpperTail σ c) : InVacantUpperTail τ c := by
  rcases ht with ⟨x, L, hx, hy, hz, htail⟩
  refine ⟨x, L, hx, hy, hz, ?_⟩
  intro z hL
  have hcol' : σ (x.1, x.2, z) = τ (x.1, x.2, z) := by
    rw [← hx, ← hy]
    exact hcol z
  rw [← hcol']
  exact htail z hL

private theorem pathWithin_transfer {R S : Cube → Cube → Prop} {D : Square → Prop}
    {a b : Cube} (p : PathWithin R D a b)
    (hstep : ∀ x y, D (squareOfCube x) → D (squareOfCube y) → R x y → S x y) :
    PathWithin S D a b := by
  induction p with
  | refl => exact .refl
  | @tail x y p hxy ih =>
      exact Relation.ReflTransGen.tail ih
        ⟨hxy.1, hxy.2.1, hstep x y hxy.1 hxy.2.1 hxy.2.2⟩


private theorem pathWithin_forget {R : Cube → Cube → Prop} {D : Square → Prop}
    {a b : Cube} (p : PathWithin R D a b) :
    Relation.ReflTransGen R a b := by
  induction p with
  | refl => exact .refl
  | @tail x y p hxy ih => exact Relation.ReflTransGen.tail ih hxy.2.2

private theorem separated_exit_outside {k : ℕ} (D : Fin k → Set Square)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j,
      ¬ (x = y ∨ SqStarAdj x y))
    {i : Fin k} {q y : Cube} (hq : squareOfCube q ∈ D i)
    (hy : squareOfCube y ∉ D i) (hstep : TiltedIsing.StarAdj q y) :
    ∀ j, squareOfCube y ∉ D j := by
  intro j hj
  by_cases hij : i = j
  · subst j
    exact hy hj
  · have hrel := starAdj_squareProjection hstep
    exact (hsep i j hij (squareOfCube q) hq (squareOfCube y) hj hrel).elim

private theorem occupiedPathWithin_transfer {σ τ : Cube → Bool} {D : Square → Prop}
    {a b : Cube} (p : PathWithin (fun x y => σ x = true ∧ σ y = true ∧
      TiltedIsing.StarAdj x y) D a b)
    (heq : ∀ c, D (squareOfCube c) → σ c = τ c) :
    PathWithin (fun x y => τ x = true ∧ τ y = true ∧ TiltedIsing.StarAdj x y) D a b := by
  apply pathWithin_transfer p
  intro x y hx hy hxy
  exact ⟨(heq x hx).symm.trans hxy.1, (heq y hy).symm.trans hxy.2.1, hxy.2.2⟩

private theorem vacantPathWithin_transfer {σ τ : Cube → Bool} {D : Square → Prop}
    {a b : Cube} (p : PathWithin (fun x y => σ x = false ∧ σ y = false ∧
      TiltedIsing.StarAdj x y) D a b)
    (heq : ∀ c, D (squareOfCube c) → σ c = τ c) :
    PathWithin (fun x y => τ x = false ∧ τ y = false ∧ TiltedIsing.StarAdj x y) D a b := by
  apply pathWithin_transfer p
  intro x y hx hy hxy
  exact ⟨(heq x hx).symm.trans hxy.1, (heq y hy).symm.trans hxy.2.1, hxy.2.2⟩

private theorem polymerDeletion_firstExit_occupiedPath_iff {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Set Square) (hsep : ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j,
      ¬ (x = y ∨ SqStarAdj x y)) (i : Fin k) (σ τ : Cube → Bool) {c : Cube}
    (hc : squareOfCube c ∈ D i)
    (heq : ∀ q, squareOfCube q ∈ D i → σ q = τ q)
    (hout : ∀ q, (∀ j, squareOfCube q ∉ D j) →
      σ q = sosSpin h q ∧ τ q = sosSpin h q) :
    (∃ d, OccupiedPath σ c d ∧ InOccupiedLowerTail σ d) ↔
      (∃ d, OccupiedPath τ c d ∧ InOccupiedLowerTail τ d) := by
  constructor
  · rintro ⟨d, p, htail⟩
    have hR := splitPathAtExit (R := fun x y => σ x = true ∧ σ y = true ∧
      TiltedIsing.StarAdj x y) hc p
    rcases hR with ⟨pD, hdD⟩ | ⟨q, y, pD, hqD, hqy, hyD⟩
    · have pτWithin := occupiedPathWithin_transfer pD (fun z hz => heq z hz)
      have pτ := pathWithin_forget pτWithin
      have hcol : ∀ z, σ (d.1, d.2.1, z) = τ (d.1, d.2.1, z) := by
        intro z
        exact heq (d.1, d.2.1, z) (by simpa [squareOfCube] using hdD)
      refine ⟨d, ?_, occupiedTail_transfer hcol htail⟩
      exact pτ
    · have houtside := separated_exit_outside D hsep hqD hyD hqy.2.2
      have pτWithin := occupiedPathWithin_transfer pD (fun z hz => heq z hz)
      have pτ := pathWithin_forget pτWithin
      have hqEq := heq q hqD
      have hYBase := hout y houtside
      have hqτ : τ q = true := by rw [← hqEq]; exact hqy.1
      have hyτ : τ y = true := hYBase.2.trans (hYBase.1.symm.trans hqy.2.1)
      have edgeτ : τ q = true ∧ τ y = true ∧ TiltedIsing.StarAdj q y :=
        ⟨hqτ, hyτ, hqy.2.2⟩
      have p' : OccupiedPath τ c y := Relation.ReflTransGen.tail pτ edgeτ
      have hbaseTrue : sosSpin h y = true := hYBase.1.symm.trans hqy.2.1
      have hbaseTail := polymerDeletion_sosSpin_occupiedTail h hbaseTrue
      have hcol : ∀ z, sosSpin h (y.1, y.2.1, z) = τ (y.1, y.2.1, z) := by
        intro z
        have ho := hout (y.1, y.2.1, z) (by simpa [squareOfCube] using houtside)
        exact ho.2.symm
      exact ⟨y, p', occupiedTail_transfer hcol hbaseTail⟩
  · rintro ⟨d, p, htail⟩
    have hR := splitPathAtExit (R := fun x y => τ x = true ∧ τ y = true ∧
      TiltedIsing.StarAdj x y) hc p
    rcases hR with ⟨pD, hdD⟩ | ⟨q, y, pD, hqD, hqy, hyD⟩
    · have pσWithin := occupiedPathWithin_transfer pD (fun z hz => (heq z hz).symm)
      have pσ := pathWithin_forget pσWithin
      have hcol : ∀ z, τ (d.1, d.2.1, z) = σ (d.1, d.2.1, z) := by
        intro z
        exact (heq (d.1, d.2.1, z) (by simpa [squareOfCube] using hdD)).symm
      refine ⟨d, ?_, occupiedTail_transfer hcol htail⟩
      exact pσ
    · have houtside := separated_exit_outside D hsep hqD hyD hqy.2.2
      have pσWithin := occupiedPathWithin_transfer pD (fun z hz => (heq z hz).symm)
      have pσ := pathWithin_forget pσWithin
      have hqEq := (heq q hqD).symm
      have hYBase := hout y houtside
      have hqσ : σ q = true := by rw [← hqEq]; exact hqy.1
      have hyσ : σ y = true := hYBase.1.trans (hYBase.2.symm.trans hqy.2.1)
      have edgeσ : σ q = true ∧ σ y = true ∧ TiltedIsing.StarAdj q y :=
        ⟨hqσ, hyσ, hqy.2.2⟩
      have p' : OccupiedPath σ c y := Relation.ReflTransGen.tail pσ edgeσ
      have hbaseTrue : sosSpin h y = true := hYBase.2.symm.trans hqy.2.1
      have hbaseTail := polymerDeletion_sosSpin_occupiedTail h hbaseTrue
      have hcol : ∀ z, σ (y.1, y.2.1, z) = sosSpin h (y.1, y.2.1, z) := by
        intro z
        have ho := hout (y.1, y.2.1, z) (by simpa [squareOfCube] using houtside)
        exact ho.1
      exact ⟨y, p', occupiedTail_transfer (fun z => (hcol z).symm) hbaseTail⟩


private theorem polymerDeletion_firstExit_vacantPath_iff {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Set Square) (hsep : ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j,
      ¬ (x = y ∨ SqStarAdj x y)) (i : Fin k) (σ τ : Cube → Bool) {c : Cube}
    (hc : squareOfCube c ∈ D i)
    (heq : ∀ q, squareOfCube q ∈ D i → σ q = τ q)
    (hout : ∀ q, (∀ j, squareOfCube q ∉ D j) →
      σ q = sosSpin h q ∧ τ q = sosSpin h q) :
    (∃ d, VacantPath σ c d ∧ InVacantUpperTail σ d) ↔
      (∃ d, VacantPath τ c d ∧ InVacantUpperTail τ d) := by
  constructor
  · rintro ⟨d, p, htail⟩
    have hR := splitPathAtExit (R := fun x y => σ x = false ∧ σ y = false ∧
      TiltedIsing.StarAdj x y) hc p
    rcases hR with ⟨pD, hdD⟩ | ⟨q, y, pD, hqD, hqy, hyD⟩
    · have pτWithin := vacantPathWithin_transfer pD (fun z hz => heq z hz)
      have pτ := pathWithin_forget pτWithin
      have hcol : ∀ z, σ (d.1, d.2.1, z) = τ (d.1, d.2.1, z) := by
        intro z
        exact heq (d.1, d.2.1, z) (by simpa [squareOfCube] using hdD)
      refine ⟨d, ?_, vacantTail_transfer hcol htail⟩
      exact pτ
    · have houtside := separated_exit_outside D hsep hqD hyD hqy.2.2
      have pτWithin := vacantPathWithin_transfer pD (fun z hz => heq z hz)
      have pτ := pathWithin_forget pτWithin
      have hqEq := heq q hqD
      have hYBase := hout y houtside
      have hqτ : τ q = false := by rw [← hqEq]; exact hqy.1
      have hyτ : τ y = false := hYBase.2.trans (hYBase.1.symm.trans hqy.2.1)
      have edgeτ : τ q = false ∧ τ y = false ∧ TiltedIsing.StarAdj q y :=
        ⟨hqτ, hyτ, hqy.2.2⟩
      have p' : VacantPath τ c y := Relation.ReflTransGen.tail pτ edgeτ
      have hbaseFalse : sosSpin h y = false := hYBase.1.symm.trans hqy.2.1
      have hbaseTail := polymerDeletion_sosSpin_vacantTail h hbaseFalse
      have hcol : ∀ z, sosSpin h (y.1, y.2.1, z) = τ (y.1, y.2.1, z) := by
        intro z
        have ho := hout (y.1, y.2.1, z) (by simpa [squareOfCube] using houtside)
        exact ho.2.symm
      exact ⟨y, p', vacantTail_transfer hcol hbaseTail⟩
  · rintro ⟨d, p, htail⟩
    have hR := splitPathAtExit (R := fun x y => τ x = false ∧ τ y = false ∧
      TiltedIsing.StarAdj x y) hc p
    rcases hR with ⟨pD, hdD⟩ | ⟨q, y, pD, hqD, hqy, hyD⟩
    · have pσWithin := vacantPathWithin_transfer pD (fun z hz => (heq z hz).symm)
      have pσ := pathWithin_forget pσWithin
      have hcol : ∀ z, τ (d.1, d.2.1, z) = σ (d.1, d.2.1, z) := by
        intro z
        exact (heq (d.1, d.2.1, z) (by simpa [squareOfCube] using hdD)).symm
      refine ⟨d, ?_, vacantTail_transfer hcol htail⟩
      exact pσ
    · have houtside := separated_exit_outside D hsep hqD hyD hqy.2.2
      have pσWithin := vacantPathWithin_transfer pD (fun z hz => (heq z hz).symm)
      have pσ := pathWithin_forget pσWithin
      have hqEq := (heq q hqD).symm
      have hYBase := hout y houtside
      have hqσ : σ q = false := by rw [← hqEq]; exact hqy.1
      have hyσ : σ y = false := hYBase.1.trans (hYBase.2.symm.trans hqy.2.1)
      have edgeσ : σ q = false ∧ σ y = false ∧ TiltedIsing.StarAdj q y :=
        ⟨hqσ, hyσ, hqy.2.2⟩
      have p' : VacantPath σ c y := Relation.ReflTransGen.tail pσ edgeσ
      have hbaseFalse : sosSpin h y = false := hYBase.2.symm.trans hqy.2.1
      have hbaseTail := polymerDeletion_sosSpin_vacantTail h hbaseFalse
      have hcol : ∀ z, σ (y.1, y.2.1, z) = sosSpin h (y.1, y.2.1, z) := by
        intro z
        have ho := hout (y.1, y.2.1, z) (by simpa [squareOfCube] using houtside)
        exact ho.1
      exact ⟨y, p', vacantTail_transfer (fun z => (hcol z).symm) hbaseTail⟩




/-- Restrict a configuration to the columns of a support and complete it by the reference
graph on all other columns (Lemma 2.11 [`lem:polymer-factorization`]). -/
noncomputable def isolatePatch (h : Square → ℤ) (D : Finset Square)
    (σ : Cube → Bool) (c : Cube) : Bool :=
  if squareOfCube c ∈ D then σ c else sosSpin h c

/-- First-exit transfer on set-valued supports, also usable for infinite periodic lifts.
The configurations need only agree on the chosen support and with the reference outside
the union (the proof of Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem polymerFactorization_tailTransfer {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Set Square) (hsep : TorusPairwiseSeparatedSupports D)
    (i : Fin k) (σ τ : Cube → Bool) {c : Cube} (hc : squareOfCube c ∈ D i)
    (heq : ∀ q, squareOfCube q ∈ D i → σ q = τ q)
    (hout : ∀ q, (∀ j, squareOfCube q ∉ D j) →
      σ q = sosSpin h q ∧ τ q = sosSpin h q) :
    ((∃ d, OccupiedPath σ c d ∧ InOccupiedLowerTail σ d) ↔
      ∃ d, OccupiedPath τ c d ∧ InOccupiedLowerTail τ d) ∧
    ((∃ d, VacantPath σ c d ∧ InVacantUpperTail σ d) ↔
      ∃ d, VacantPath τ c d ∧ InVacantUpperTail τ d) :=
  ⟨polymerDeletion_firstExit_occupiedPath_iff h D hsep i σ τ hc heq hout,
    polymerDeletion_firstExit_vacantPath_iff h D hsep i σ τ hc heq hout⟩

/-- A configuration agrees with its reference on every column outside its difference support. -/
theorem eq_sosSpin_of_not_mem_diffSupport {σ : Cube → Bool} {h : Square → ℤ}
    {c : Cube} (hc : squareOfCube c ∉ PlaneDiffSupport σ h) : σ c = sosSpin h c := by
  have hcol : column σ (squareOfCube c) = column (sosSpin h) (squareOfCube c) :=
    Classical.not_not.mp hc
  simpa [column, fiber, setCubeCoord, squareOfCube] using congrFun hcol c.2.2

/-- Deleting the other separated supports preserves the plane no-bubble condition
(the proof of Lemma 2.11 [`lem:polymer-factorization`]). No admissibility of the deleted patch is assumed. -/
theorem isolatePatch_planeNoBubble {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Finset Square) (σ : Cube → Bool)
    (hsep : PairwiseSeparatedSupports D) (hnb : PlaneNoBubble σ)
    (hsupport : PlaneDiffSupport σ h = ⋃ i, (D i : Set Square)) (i : Fin k) :
    PlaneNoBubble (isolatePatch h (D i) σ) := by
  classical
  let τ := isolatePatch h (D i) σ
  have heq (q : Cube) (hq : squareOfCube q ∈ D i) : σ q = τ q := by
    simp [τ, isolatePatch, hq]
  have hout (q : Cube) (hq : ∀ j, squareOfCube q ∉ D j) :
      σ q = sosSpin h q ∧ τ q = sosSpin h q := by
    refine ⟨eq_sosSpin_of_not_mem_diffSupport ?_, ?_⟩
    · rw [hsupport]
      simpa only [Set.mem_iUnion, Finset.mem_coe, not_exists] using hq
    · simp [τ, isolatePatch, hq i]
  have hsepSet : ∀ i j, i ≠ j → ∀ x ∈ (D i : Set Square),
      ∀ y ∈ (D j : Set Square), ¬ (x = y ∨ SqStarAdj x y) := hsep
  refine ⟨?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ D i
    · have hcol : column τ x = column σ x := by
        funext z
        simp [τ, column, fiber, setCubeCoord, isolatePatch, squareOfCube, hx]
      rw [hcol]
      exact hnb.1 x
    · have hcol : column τ x = column (sosSpin h) x := by
        funext z
        simp [τ, column, fiber, setCubeCoord, isolatePatch, squareOfCube, hx]
      rw [hcol]
      exact sosSpin_hasVerticalEnds h x
  · intro c hc
    by_cases hi : squareOfCube c ∈ D i
    · have hσc : σ c = true := (heq c hi).trans hc
      exact (polymerDeletion_firstExit_occupiedPath_iff h (fun j => (D j : Set Square)) hsepSet i
        σ τ hi heq hout).mp (hnb.2.1 c hσc)
    · have ht : τ c = sosSpin h c := by simp [τ, isolatePatch, hi]
      refine ⟨c, .refl, occupiedTail_transfer (σ := sosSpin h) (τ := τ) ?_
        (polymerDeletion_sosSpin_occupiedTail h (ht.symm.trans hc))⟩
      intro z
      simp [τ, isolatePatch, squareOfCube, show (c.1, c.2.1) ∉ D i from hi]
  · intro c hc
    by_cases hi : squareOfCube c ∈ D i
    · have hσc : σ c = false := (heq c hi).trans hc
      exact (polymerDeletion_firstExit_vacantPath_iff h (fun j => (D j : Set Square)) hsepSet i
        σ τ hi heq hout).mp (hnb.2.2 c hσc)
    · have ht : τ c = sosSpin h c := by simp [τ, isolatePatch, hi]
      refine ⟨c, .refl, vacantTail_transfer (σ := sosSpin h) (τ := τ) ?_
        (polymerDeletion_sosSpin_vacantTail h (ht.symm.trans hc))⟩
      intro z
      simp [τ, isolatePatch, squareOfCube, show (c.1, c.2.1) ∉ D i from hi]

/-- The exact difference support of an isolated patch is the intersection with its column
support (Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem isolatePatch_support (h : Square → ℤ) (D : Finset Square) (σ : Cube → Bool) :
    PlaneDiffSupport (isolatePatch h D σ) h = (D : Set Square) ∩ PlaneDiffSupport σ h := by
  classical
  ext x
  by_cases hx : x ∈ D
  · have hcol : column (isolatePatch h D σ) x = column σ x := by
      funext z
      simp [column, fiber, setCubeCoord, isolatePatch, squareOfCube, hx]
    simp [PlaneDiffSupport, hcol, hx]
  · have hcol : column (isolatePatch h D σ) x = column (sosSpin h) x := by
      funext z
      simp [column, fiber, setCubeCoord, isolatePatch, squareOfCube, hx]
    simp [PlaneDiffSupport, hcol, hx]

/-- Independent deletion on the plane yields an admissible modification with exactly the
chosen support (the proof of Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem polymerFactorization_plane_deletion {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Finset Square) (σ : Cube → Bool)
    (hsep : PairwiseSeparatedSupports D) (hσ : IsAdmissiblePreimage σ h)
    (hsupport : PlaneDiffSupport σ h = ⋃ i, (D i : Set Square)) (i : Fin k) :
    IsPlaneModification (isolatePatch h (D i) σ) h (D i) := by
  have hnb : PlaneNoBubble σ := ⟨hσ.1.1, hσ.1.2.1, hσ.1.2.2.1⟩
  have hnb' := isolatePatch_planeNoBubble h D σ hsep hnb hsupport i
  have hs : PlaneDiffSupport (isolatePatch h (D i) σ) h = (D i : Set Square) := by
    rw [isolatePatch_support, hsupport]
    exact Set.inter_eq_left.mpr (Set.subset_iUnion (fun j => (D j : Set Square)) i)
  have hpert := finiteSOSPerturbation_of_finite_column_support _ h hnb'.1
    (hs ▸ (D i).finite_toSet)
  refine ⟨⟨((phaseTree_plane_case h _ hpert).2.2.2.2 hnb').2.1, ?_⟩, hs⟩
  intro x
  classical
  by_cases hx : x ∈ D i
  · have hcol : fiber 2 (isolatePatch h (D i) σ) (x.1, x.2, 0) =
        fiber 2 σ (x.1, x.2, 0) := by
      funext z
      simp [fiber, setCubeCoord, isolatePatch, squareOfCube, hx]
    rw [hcol]
    exact hσ.2 x
  · have hcol : fiber 2 (isolatePatch h (D i) σ) (x.1, x.2, 0) =
        fun z => decide (z < h x) := by
      funext z
      simp [fiber, setCubeCoord, isolatePatch, squareOfCube, hx, sosSpin]
    rw [hcol]
    exact charge_graphColumn (h x)

/-- Completing restrictions and then combining them recovers the initial configuration
whenever its difference support is contained in the chosen union (Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem combinePatches_isolatePatch {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Finset Square) (σ : Cube → Bool)
    (hsupport : PlaneDiffSupport σ h ⊆ ⋃ i, (D i : Set Square)) :
    combinePatches h D (fun i => isolatePatch h (D i) σ) = σ := by
  classical
  funext c
  unfold combinePatches
  split_ifs with hc
  · simp [isolatePatch, Classical.choose_spec hc]
  · have hout : squareOfCube c ∉ PlaneDiffSupport σ h := by
      intro hmem
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsupport hmem)
      exact hc ⟨i, hi⟩
    exact (eq_sosSpin_of_not_mem_diffSupport hout).symm

/-- Isolated modifications are uniquely determined by their combined configuration
(Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem isolatePatch_combinePatches {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Finset Square) (I : Fin k → Cube → Bool)
    (hsep : PairwiseSeparatedSupports D)
    (hpatch : ∀ i, IsPlaneModification (I i) h (D i)) (i : Fin k) :
    isolatePatch h (D i) (combinePatches h D I) = I i := by
  classical
  funext c
  by_cases hc : squareOfCube c ∈ D i
  · simp only [isolatePatch, if_pos hc]
    unfold combinePatches
    have he : ∃ j, squareOfCube c ∈ D j := ⟨i, hc⟩
    rw [dif_pos he]
    have hchoose : Classical.choose he = i := by
      by_contra hn
      exact hsep _ i hn _ (Classical.choose_spec he) _ hc (Or.inl rfl)
    rw [hchoose]
  · simp only [isolatePatch, if_neg hc]
    apply (eq_sosSpin_of_not_mem_diffSupport ?_).symm
    rw [(hpatch i).2]
    exact hc

/-- Every plane preimage on a separated union has a unique decomposition into admissible
isolated modifications, explicitly its completed restrictions (the proof of Lemma 2.11 [`lem:polymer-factorization`]). This is the
decomposition clause of `lem:polymer-factorization`, without its energy or torus clauses. -/
theorem polymerFactorization_plane_unique_decomposition {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Finset Square) (σ : Cube → Bool)
    (hsep : PairwiseSeparatedSupports D) (hσ : IsAdmissiblePreimage σ h)
    (hsupport : PlaneDiffSupport σ h = ⋃ i, (D i : Set Square)) :
    ∃! I : Fin k → Cube → Bool,
      (∀ i, IsPlaneModification (I i) h (D i)) ∧ combinePatches h D I = σ := by
  let I := fun i => isolatePatch h (D i) σ
  refine ⟨I, ⟨fun i => polymerFactorization_plane_deletion h D σ hsep hσ hsupport i,
    combinePatches_isolatePatch h D σ hsupport.subset⟩, ?_⟩
  intro J hJ
  funext i
  have he := isolatePatch_combinePatches h D J hsep hJ.1 i
  rw [hJ.2] at he
  exact he.symm

end TiltedIsing.Impl.Tetris

end
