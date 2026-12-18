-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.QuotientCarrier
public import TiltedIsing.Impl.Combinatorics.ConnectedSets

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- A chosen lift of a vertex in the finite transverse quotient. -/
noncomputable def quotientSiteRepresentative (Q : FiniteTransverseQuotient)
    (v : TransverseQuotientSites Q) : Square :=
  Classical.choose v.exists_rep

theorem quotientSiteRepresentative_spec (Q : FiniteTransverseQuotient)
    (v : TransverseQuotientSites Q) :
    QuotientAddGroup.mk (quotientSiteRepresentative Q v) = v :=
  Classical.choose_spec v.exists_rep

/-- A lift of a directed quotient edge orbit. Its direction label is retained even if the edge
becomes a loop or is parallel to another orbit. -/
noncomputable def quotientEdgeLift (Q : FiniteTransverseQuotient) (e : QuotientEdgeOrbit Q) :
    Square × Square :=
  let x := quotientSiteRepresentative Q e.1
  (x, x + quotientDirectionVector e.2)

/-- The quotient edge lift has the prescribed quotient endpoints. -/
theorem quotientEdgeLift_endpoints (Q : FiniteTransverseQuotient)
    (e : QuotientEdgeOrbit Q) :
    QuotientAddGroup.mk (quotientEdgeLift Q e).1 = quotientEdgeTail e ∧
    QuotientAddGroup.mk (quotientEdgeLift Q e).2 = quotientEdgeHead e := by
  constructor
  · exact quotientSiteRepresentative_spec Q e.1
  · change QuotientAddGroup.mk
      (quotientSiteRepresentative Q e.1 + quotientDirectionVector e.2) =
        e.1 + QuotientAddGroup.mk (quotientDirectionVector e.2)
    rw [QuotientAddGroup.mk_add, quotientSiteRepresentative_spec]

/-- A quotient edge orbit is incident to a support if either endpoint class belongs to it. -/
def quotientEdgeTouchesSupport {Q : FiniteTransverseQuotient}
    (D : Set (TransverseQuotientSites Q)) (e : QuotientEdgeOrbit Q) : Prop :=
  e.1 ∈ D ∨ quotientEdgeHead e ∈ D

/-- The finite-carrier excess: excess dots on supported quotient vertices and twice the minimum
opposite-arrow multiplicity on each direction-labelled incident edge orbit. -/
noncomputable def quotientPreimageExcessOn (Q : FiniteTransverseQuotient)
    (σ : Cube → Bool) (D : Set (TransverseQuotientSites Q)) : ℕ := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  exact (∑ v : TransverseQuotientSites Q,
      if v ∈ D then dots σ (quotientSiteRepresentative Q v) - 1 else 0) +
    2 * (∑ e : QuotientEdgeOrbit Q,
      if quotientEdgeTouchesSupport D e then arrMin σ (quotientEdgeLift Q e) else 0)

/-- A unit square step in the cover is a `*`-step. -/
private theorem quotient_unitStep_sqStarAdj {x y : Square} {j : Fin 2}
    (hxy : y = x + quotientDirectionVector j) : SqStarAdj x y := by
  subst y
  fin_cases j <;> simp [SqStarAdj, quotientDirectionVector, Prod.ext_iff]

/-- A support on the finite transverse quotient is read back to all its covering-lattice lifts.
This allows wrapping supports and the whole quotient without choosing a cut
(Lemma 2.15 [`lem:quotient-one-step`]). -/
def quotientSupportLift (Q : FiniteTransverseQuotient)
    (D : Set (TransverseQuotientSites Q)) : Set Square :=
  {x | QuotientAddGroup.mk x ∈ D}

/-- Pairwise separation of quotient supports, using the quotient `*`-adjacency relation. -/
def QuotientPairwiseSeparatedSupports {k : ℕ} (Q : FiniteTransverseQuotient)
    (D : Fin k → Set (TransverseQuotientSites Q)) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j, ¬ quotientSqStarAdj Q x y

/-- A cube `*`-step projects to equality or `*`-adjacency on the finite transverse quotient.
This is the local geometric input to the quotient first-exit argument
(the proof of Lemma 2.11 [`lem:polymer-factorization`]; the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotient_projection_starAdj (Q : FiniteTransverseQuotient)
    {a b : Cube} (hab : TiltedIsing.StarAdj a b) :
    quotientSqStarAdj Q
      (QuotientAddGroup.mk (squareOfCube a))
      (QuotientAddGroup.mk (squareOfCube b)) := by
  rcases starAdj_squareProjection hab with heq | hadj
  · exact Or.inl (congrArg QuotientAddGroup.mk heq)
  · exact Or.inr ⟨squareOfCube a, squareOfCube b, rfl, rfl, hadj⟩

/-- At the first exit from one quotient support, the path cannot enter a second support in a
pairwise separated family (the proof of Lemma 2.11 [`lem:polymer-factorization`]; the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotientSeparatedExit_excludes_otherSupports {k : ℕ}
    (Q : FiniteTransverseQuotient)
    (D : Fin k → Set (TransverseQuotientSites Q))
    (hsep : QuotientPairwiseSeparatedSupports Q D)
    {i : Fin k} {a b : Cube}
    (ha : QuotientAddGroup.mk (squareOfCube a) ∈ D i)
    (hstep : TiltedIsing.StarAdj a b)
    (hb : QuotientAddGroup.mk (squareOfCube b) ∉ D i) :
    ∀ j, QuotientAddGroup.mk (squareOfCube b) ∉ D j := by
  intro j hj
  by_cases hij : i = j
  · subst j
    exact hb hj
  · exact hsep i j hij _ ha _ hj (quotient_projection_starAdj Q hstep)

/-- Periodicity under the physical period lattice of a finite transverse quotient. -/
def IsQuotientPeriodicConfig (Q : FiniteTransverseQuotient) (σ : Cube → Bool) : Prop :=
  ∀ p : Q.periods, ∀ c : Cube, σ (quotientTranslateCube Q p c) = σ c

/-- A modification of a quotient-periodic SOS graph: it is periodic, has the source no-bubble
condition, preserves every column charge, and differs from the graph precisely on the given
quotient support. This is the quotient admissibility carrier needed by the proof of Lemma 2.15 [`lem:quotient-one-step`]. -/
def IsQuotientModification (Q : FiniteTransverseQuotient) (σ : Cube → Bool)
    (h : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q)) : Prop :=
  IsQuotientPeriodicConfig Q σ ∧ PlaneNoBubble σ ∧
    (∀ x, charge (column σ x) = h.1 x) ∧
    PlaneDiffSupport σ h.1 = quotientSupportLift Q D

/-- Combine isolated quotient modifications, using the reference graph off their lifted
supports. -/
noncomputable def combineQuotientPatches {k : ℕ} (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q)
    (D : Fin k → Set (TransverseQuotientSites Q)) (I : Fin k → Cube → Bool)
    (c : Cube) : Bool := by
  classical
  exact if hx : ∃ i, QuotientAddGroup.mk (squareOfCube c) ∈ D i then
    I (Classical.choose hx) c else sosSpin h.1 c

private theorem quotientMk_add_period (Q : FiniteTransverseQuotient)
    (x : Square) (p : Q.periods) :
    QuotientAddGroup.mk (s := Q.periods) (x + (p.1 : Square)) =
      QuotientAddGroup.mk (s := Q.periods) x := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  simpa using p.2

private theorem quotientTranslate_squareClass (Q : FiniteTransverseQuotient)
    (p : Q.periods) (c : Cube) :
    QuotientAddGroup.mk (s := Q.periods)
        (squareOfCube (quotientTranslateCube Q p c)) =
      QuotientAddGroup.mk (s := Q.periods) (squareOfCube c) := by
  change QuotientAddGroup.mk (s := Q.periods)
      (squareOfCube c + (p.1 : Square)) =
      QuotientAddGroup.mk (s := Q.periods) (squareOfCube c)
  exact quotientMk_add_period Q (squareOfCube c) p

/-- A combined quotient modification agrees with its selected patch over that patch's support. -/
private theorem combineQuotientPatches_on_support {k : ℕ}
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Set (TransverseQuotientSites Q)) (I : Fin k → Cube → Bool)
    (hsep : QuotientPairwiseSeparatedSupports Q D) {i : Fin k} {c : Cube}
    (hc : QuotientAddGroup.mk (squareOfCube c) ∈ D i) :
    combineQuotientPatches Q h D I c = I i c := by
  classical
  unfold combineQuotientPatches
  by_cases hx : ∃ j, QuotientAddGroup.mk (squareOfCube c) ∈ D j
  · simp only [dif_pos hx]
    have hj : QuotientAddGroup.mk (squareOfCube c) ∈ D (Classical.choose hx) :=
      Classical.choose_spec hx
    have hchoose : Classical.choose hx = i := by
      by_contra hne
      exact hsep (Classical.choose hx) i hne _ hj _ hc (Or.inl rfl)
    rw [hchoose]
  · exact False.elim (hx ⟨i, hc⟩)

/-- Away from all quotient supports, the combined configuration is the reference graph. -/
private theorem combineQuotientPatches_eq_reference {k : ℕ}
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Set (TransverseQuotientSites Q)) (I : Fin k → Cube → Bool)
    (c : Cube) (hc : ∀ i, QuotientAddGroup.mk (squareOfCube c) ∉ D i) :
    combineQuotientPatches Q h D I c = sosSpin h.1 c := by
  classical
  unfold combineQuotientPatches
  have hn : ¬ ∃ i, QuotientAddGroup.mk (squareOfCube c) ∈ D i := by
    rintro ⟨i, hi⟩
    exact hc i hi
  simp [hn]

private theorem quotientPatch_eq_reference {Q : FiniteTransverseQuotient}
    {I : Cube → Bool} {h : QuotientPeriodicHeight Q}
    {D : Set (TransverseQuotientSites Q)}
    (hsupport : PlaneDiffSupport I h.1 = quotientSupportLift Q D) {c : Cube}
    (hc : QuotientAddGroup.mk (squareOfCube c) ∉ D) : I c = sosSpin h.1 c := by
  have hnot : squareOfCube c ∉ PlaneDiffSupport I h.1 := by
    rw [hsupport]
    simpa [quotientSupportLift] using hc
  exact eq_sosSpin_of_not_mem_diffSupport hnot

private theorem quotientOccupiedTail_transfer {σ τ : Cube → Bool} {c : Cube}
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

private theorem quotientVacantTail_transfer {σ τ : Cube → Bool} {c : Cube}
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

private theorem quotientLift_pairwiseSeparated {k : ℕ}
    (Q : FiniteTransverseQuotient) (D : Fin k → Set (TransverseQuotientSites Q))
    (hsep : QuotientPairwiseSeparatedSupports Q D) {i j : Fin k} (hij : i ≠ j)
    {x y : Square} (hx : x ∈ quotientSupportLift Q (D i))
    (hy : y ∈ quotientSupportLift Q (D j)) :
    ¬ (x = y ∨ SqStarAdj x y) := by
  have hnot := hsep i j hij _ (by simpa [quotientSupportLift] using hx)
    _ (by simpa [quotientSupportLift] using hy)
  intro hxy
  apply hnot
  rcases hxy with heq | hadj
  · exact Or.inl (congrArg QuotientAddGroup.mk heq)
  · exact Or.inr ⟨x, y, rfl, rfl, hadj⟩

/-- Quotient first exit: separated quotient supports transfer both end-reaching path predicates,
and combining no-bubble patches over them preserves the plane no-bubble condition. Supports are
lifted to their full preimages, so they may wrap around or cover the whole finite quotient
(the proof of Lemma 2.11 [`lem:polymer-factorization`]; the proof of Lemma 2.15 [`lem:quotient-one-step`]).

```lean
theorem quotient_noBubbleFirstExit {k: ℕ} (Q: FiniteTransverseQuotient)
 (h: QuotientPeriodicHeight Q)
 (D: Fin k → Set (TransverseQuotientSites Q)) (I: Fin k → Cube → Bool)
 (hsep: QuotientPairwiseSeparatedSupports Q D)
 (hpatch: ∀ i, PlaneNoBubble (I i) ∧
 PlaneDiffSupport (I i) h.1 = quotientSupportLift Q (D i)):
 (∀ i c, QuotientAddGroup.mk (squareOfCube c) ∈ D i →
 ((∃ d, OccupiedPath (combineQuotientPatches Q h D I) c d ∧
 InOccupiedLowerTail (combineQuotientPatches Q h D I) d) ↔
 (∃ d, OccupiedPath (I i) c d ∧ InOccupiedLowerTail (I i) d)) ∧
 ((∃ d, VacantPath (combineQuotientPatches Q h D I) c d ∧
 InVacantUpperTail (combineQuotientPatches Q h D I) d) ↔
 (∃ d, VacantPath (I i) c d ∧ InVacantUpperTail (I i) d))) ∧
 PlaneNoBubble (combineQuotientPatches Q h D I)
```
* `Q` is a finite-index transverse period lattice with its prescribed height offset.
* `h` is the periodic height defining the reference SOS graph.
* `D` is a finite family of quotient supports and `hsep` says distinct supports are not
 quotient-star-adjacent.
* `I` is a family of patch configurations; each patch has `PlaneNoBubble` and its exact
 disagreement support is the full lift of its quotient support.
* For every cube above a patch support, combined and isolated configurations agree on whether
 an occupied path reaches a lower tail and whether a vacant path reaches an upper tail.
* The combined configuration satisfies `PlaneNoBubble`.
-/
theorem quotient_noBubbleFirstExit {k : ℕ} (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q)
    (D : Fin k → Set (TransverseQuotientSites Q)) (I : Fin k → Cube → Bool)
    (hsep : QuotientPairwiseSeparatedSupports Q D)
    (hpatch : ∀ i, PlaneNoBubble (I i) ∧
      PlaneDiffSupport (I i) h.1 = quotientSupportLift Q (D i)) :
    (∀ i c, QuotientAddGroup.mk (squareOfCube c) ∈ D i →
      ((∃ d, OccupiedPath (combineQuotientPatches Q h D I) c d ∧
          InOccupiedLowerTail (combineQuotientPatches Q h D I) d) ↔
        (∃ d, OccupiedPath (I i) c d ∧ InOccupiedLowerTail (I i) d)) ∧
      ((∃ d, VacantPath (combineQuotientPatches Q h D I) c d ∧
          InVacantUpperTail (combineQuotientPatches Q h D I) d) ↔
        (∃ d, VacantPath (I i) c d ∧ InVacantUpperTail (I i) d))) ∧
    PlaneNoBubble (combineQuotientPatches Q h D I) := by
  classical
  let DS : Fin k → Set Square := fun i => quotientSupportLift Q (D i)
  have hsepSet : ∀ i j, i ≠ j → ∀ x ∈ DS i, ∀ y ∈ DS j,
      ¬ (x = y ∨ SqStarAdj x y) := by
    intro i j hij x hx y hy
    exact quotientLift_pairwiseSeparated Q D hsep hij hx hy
  have hpaths :
      ∀ i c, QuotientAddGroup.mk (squareOfCube c) ∈ D i →
        ((∃ d, OccupiedPath (combineQuotientPatches Q h D I) c d ∧
            InOccupiedLowerTail (combineQuotientPatches Q h D I) d) ↔
          (∃ d, OccupiedPath (I i) c d ∧ InOccupiedLowerTail (I i) d)) ∧
        ((∃ d, VacantPath (combineQuotientPatches Q h D I) c d ∧
            InVacantUpperTail (combineQuotientPatches Q h D I) d) ↔
          (∃ d, VacantPath (I i) c d ∧ InVacantUpperTail (I i) d)) := by
    intro i c hc
    have hcSet : squareOfCube c ∈ DS i := by simpa [DS, quotientSupportLift] using hc
    have heq : ∀ q, squareOfCube q ∈ DS i →
        combineQuotientPatches Q h D I q = I i q := by
      intro q hq
      have hq' : QuotientAddGroup.mk (squareOfCube q) ∈ D i := by
        simpa [DS, quotientSupportLift] using hq
      exact combineQuotientPatches_on_support Q h D I hsep hq'
    have hout : ∀ q, (∀ j, squareOfCube q ∉ DS j) →
        combineQuotientPatches Q h D I q = sosSpin h.1 q ∧
          I i q = sosSpin h.1 q := by
      intro q hq
      have hbase := combineQuotientPatches_eq_reference Q h D I q
        (fun j hmem => hq j (by simpa [DS, quotientSupportLift] using hmem))
      have hi : QuotientAddGroup.mk (squareOfCube q) ∉ D i := by
        intro hmem
        exact hq i (by simpa [DS, quotientSupportLift] using hmem)
      exact ⟨hbase, quotientPatch_eq_reference (hpatch i).2 hi⟩
    have heqSet : ∀ q, squareOfCube q ∈ DS i →
        combineQuotientPatches Q h D I q = I i q := heq
    have houtSet : ∀ q, (∀ j, squareOfCube q ∉ DS j) →
        combineQuotientPatches Q h D I q = sosSpin h.1 q ∧
          I i q = sosSpin h.1 q := hout
    exact ⟨firstExit_occupiedPath_iff h.1 DS hsepSet i _ _ hcSet heqSet houtSet,
      firstExit_vacantPath_iff h.1 DS hsepSet i _ _ hcSet heqSet houtSet⟩
  have hcombined : PlaneNoBubble (combineQuotientPatches Q h D I) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      by_cases hx : ∃ i, x ∈ DS i
      · obtain ⟨i, hi⟩ := hx
        have hcolumn : column (combineQuotientPatches Q h D I) x = column (I i) x := by
          funext z
          change combineQuotientPatches Q h D I (x.1, x.2, z) = I i (x.1, x.2, z)
          have hmem : QuotientAddGroup.mk x ∈ D i := by
            simpa [DS, quotientSupportLift] using hi
          exact combineQuotientPatches_on_support Q h D I hsep
            (c := (x.1, x.2, z)) (by simpa [squareOfCube] using hmem)
        rw [hcolumn]
        exact (hpatch i).1.1 x
      · have hcolumn : column (combineQuotientPatches Q h D I) x =
          column (sosSpin h.1) x := by
          funext z
          apply combineQuotientPatches_eq_reference Q h D I (x.1, x.2, z)
          intro i hi
          exact hx ⟨i, by simpa [DS, quotientSupportLift, squareOfCube] using hi⟩
        rw [hcolumn]
        exact sosSpin_hasVerticalEnds h.1 x
    · intro c hc
      by_cases hinside : ∃ i, QuotientAddGroup.mk (squareOfCube c) ∈ D i
      · obtain ⟨i, hi⟩ := hinside
        have hpatchEq := combineQuotientPatches_on_support Q h D I hsep hi
        have hI : I i c = true := by rw [← hpatchEq]; exact hc
        obtain ⟨d, hp, ht⟩ := (hpatch i).1.2.1 c hI
        exact (hpaths i c hi).1.mpr ⟨d, hp, ht⟩
      · have href : combineQuotientPatches Q h D I c = sosSpin h.1 c := by
          apply combineQuotientPatches_eq_reference Q h D I c
          intro i hi
          exact hinside ⟨i, by simpa [squareOfCube] using hi⟩
        have hsos : sosSpin h.1 c = true := href.symm.trans hc
        have ht := sosSpin_occupiedTail h.1 hsos
        have hcolumn : ∀ z,
            sosSpin h.1 (c.1, c.2.1, z) = combineQuotientPatches Q h D I
              (c.1, c.2.1, z) := by
          intro z
          have houtside : ∀ i,
              QuotientAddGroup.mk (squareOfCube (c.1, c.2.1, z)) ∉ D i := by
            intro i hi
            have hsquare : squareOfCube (c.1, c.2.1, z) = squareOfCube c := by
              simp [squareOfCube]
            exact hinside ⟨i, hsquare ▸ hi⟩
          exact (combineQuotientPatches_eq_reference Q h D I _ houtside).symm
        exact ⟨c, Relation.ReflTransGen.refl, quotientOccupiedTail_transfer hcolumn ht⟩
    · intro c hc
      have hfalse : combineQuotientPatches Q h D I c = false := hc
      have hnot : ¬ combineQuotientPatches Q h D I c = true := by
        rw [hfalse]
        decide
      by_cases hinside : ∃ i, QuotientAddGroup.mk (squareOfCube c) ∈ D i
      · obtain ⟨i, hi⟩ := hinside
        have hpatchEq := combineQuotientPatches_on_support Q h D I hsep hi
        have hI : I i c = false := by
          cases hval : I i c with
          | false => rfl
          | true => exact False.elim (hnot (hpatchEq.trans hval))
        obtain ⟨d, hp, ht⟩ := (hpatch i).1.2.2 c hI
        exact (hpaths i c hi).2.mpr ⟨d, hp, ht⟩
      · have href : combineQuotientPatches Q h D I c = sosSpin h.1 c := by
          apply combineQuotientPatches_eq_reference Q h D I c
          intro i hi
          exact hinside ⟨i, by simpa [squareOfCube] using hi⟩
        have hsos : sosSpin h.1 c = false := by
          cases hval : sosSpin h.1 c with
          | false => rfl
          | true => exact False.elim (hnot (href.trans hval))
        have ht := sosSpin_vacantTail h.1 hsos
        have hcolumn : ∀ z,
            sosSpin h.1 (c.1, c.2.1, z) = combineQuotientPatches Q h D I
              (c.1, c.2.1, z) := by
          intro z
          have houtside : ∀ i,
              QuotientAddGroup.mk (squareOfCube (c.1, c.2.1, z)) ∉ D i := by
            intro i hi
            have hsquare : squareOfCube (c.1, c.2.1, z) = squareOfCube c := by
              simp [squareOfCube]
            exact hinside ⟨i, hsquare ▸ hi⟩
          exact (combineQuotientPatches_eq_reference Q h D I _ houtside).symm
        exact ⟨c, Relation.ReflTransGen.refl, quotientVacantTail_transfer hcolumn ht⟩
  exact ⟨hpaths, hcombined⟩

private theorem charge_quotientGraph_column (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (x : Square) :
    charge (column (sosSpin h.1) x) = h.1 x := by
  change charge (fun z : ℤ => decide (z < h.1 x)) = h.1 x
  exact charge_graphColumn (h.1 x)

private theorem combineQuotientPatches_column_on_support {k : ℕ}
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Set (TransverseQuotientSites Q)) (I : Fin k → Cube → Bool)
    (hsep : QuotientPairwiseSeparatedSupports Q D) {i : Fin k} {x : Square}
    (hx : QuotientAddGroup.mk x ∈ D i) :
    column (combineQuotientPatches Q h D I) x = column (I i) x := by
  funext z
  exact combineQuotientPatches_on_support Q h D I hsep
    (c := (x.1, x.2, z)) (by simpa [squareOfCube] using hx)

private theorem combineQuotientPatches_column_outside {k : ℕ}
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Set (TransverseQuotientSites Q)) (I : Fin k → Cube → Bool)
    {x : Square} (hx : ∀ i, QuotientAddGroup.mk x ∉ D i) :
    column (combineQuotientPatches Q h D I) x = column (sosSpin h.1) x := by
  funext z
  exact combineQuotientPatches_eq_reference Q h D I (x.1, x.2, z) (by
    intro i hi
    exact hx i (by simpa [squareOfCube] using hi))

private theorem quotientSqStarAdj_symm {Q : FiniteTransverseQuotient}
    {v w : TransverseQuotientSites Q} (hvw : quotientSqStarAdj Q v w) :
    quotientSqStarAdj Q w v := by
  rcases hvw with heq | ⟨x, y, hx, hy, hadj⟩
  · exact Or.inl heq.symm
  · right
    refine ⟨y, x, hy, hx, ?_⟩
    rcases hadj with ⟨hne, hdist⟩
    refine ⟨hne.symm, ?_⟩
    rw [show y.1 - x.1 = -(x.1 - y.1) by omega,
      show y.2 - x.2 = -(x.2 - y.2) by omega,
      Int.natAbs_neg, Int.natAbs_neg]
    exact hdist

private theorem quotient_edgeOrbit_sqStarAdj (Q : FiniteTransverseQuotient)
    (e : QuotientEdgeOrbit Q) :
    quotientSqStarAdj Q (quotientEdgeTail e) (quotientEdgeHead e) := by
  have he := quotientEdgeLift_endpoints Q e
  refine Or.inr ⟨(quotientEdgeLift Q e).1, (quotientEdgeLift Q e).2,
    he.1, he.2, ?_⟩
  apply quotient_unitStep_sqStarAdj
  rfl

private theorem quotientPatch_column_outside {Q : FiniteTransverseQuotient}
    {h : QuotientPeriodicHeight Q} {I : Cube → Bool}
    {D : Set (TransverseQuotientSites Q)} {x : Square}
    (hsupport : PlaneDiffSupport I h.1 = quotientSupportLift Q D)
    (hx : QuotientAddGroup.mk x ∉ D) :
    column I x = column (sosSpin h.1) x := by
  have hnot : x ∉ PlaneDiffSupport I h.1 := by
    rw [hsupport]
    simpa [quotientSupportLift] using hx
  by_contra hne
  exact hnot hne

private theorem combineQuotientPatches_columns_on_edge {k : ℕ}
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Set (TransverseQuotientSites Q)) (I : Fin k → Cube → Bool)
    (hsep : QuotientPairwiseSeparatedSupports Q D)
    (hsupport : ∀ i, PlaneDiffSupport (I i) h.1 = quotientSupportLift Q (D i))
    (i : Fin k) (e : QuotientEdgeOrbit Q)
    (htouch : quotientEdgeTouchesSupport (D i) e) :
    column (combineQuotientPatches Q h D I) (quotientEdgeLift Q e).1 =
        column (I i) (quotientEdgeLift Q e).1 ∧
      column (combineQuotientPatches Q h D I) (quotientEdgeLift Q e).2 =
        column (I i) (quotientEdgeLift Q e).2 := by
  have hrel := quotient_edgeOrbit_sqStarAdj Q e
  have hend := quotientEdgeLift_endpoints Q e
  have hrelLift : quotientSqStarAdj Q
      (QuotientAddGroup.mk (quotientEdgeLift Q e).1)
      (QuotientAddGroup.mk (quotientEdgeLift Q e).2) := by
    rw [hend.1, hend.2]
    exact hrel
  have hxtouch : QuotientAddGroup.mk (quotientEdgeLift Q e).1 ∈ D i ∨
      QuotientAddGroup.mk (quotientEdgeLift Q e).2 ∈ D i := by
    rcases htouch with htail | hhead
    · exact Or.inl (hend.1 ▸ htail)
    · exact Or.inr (hend.2 ▸ hhead)
  have hnoOther (x y : Square) (hx : QuotientAddGroup.mk x ∈ D i)
      (hxy : quotientSqStarAdj Q (QuotientAddGroup.mk x) (QuotientAddGroup.mk y))
      (hyi : QuotientAddGroup.mk y ∉ D i) :
      ∀ j, QuotientAddGroup.mk y ∉ D j := by
    intro j hj
    by_cases hij : i = j
    · subst j
      exact hyi hj
    · exact hsep i j hij _ hx _ hj hxy
  have hcolOut (x y : Square) (hx : QuotientAddGroup.mk x ∈ D i)
      (hxy : quotientSqStarAdj Q (QuotientAddGroup.mk x) (QuotientAddGroup.mk y))
      (hyi : QuotientAddGroup.mk y ∉ D i) :
      column (combineQuotientPatches Q h D I) y = column (I i) y := by
    have hnone := hnoOther x y hx hxy hyi
    exact (combineQuotientPatches_column_outside Q h D I hnone).trans
      (quotientPatch_column_outside (hsupport i) hyi).symm
  constructor
  · rcases hxtouch with hx | hy
    · exact combineQuotientPatches_column_on_support Q h D I hsep hx
    · by_cases hx : QuotientAddGroup.mk (quotientEdgeLift Q e).1 ∈ D i
      · exact combineQuotientPatches_column_on_support Q h D I hsep hx
      · exact hcolOut (quotientEdgeLift Q e).2 (quotientEdgeLift Q e).1 hy
          (quotientSqStarAdj_symm hrelLift) hx
  · rcases hxtouch with hx | hy
    · by_cases hy : QuotientAddGroup.mk (quotientEdgeLift Q e).2 ∈ D i
      · exact combineQuotientPatches_column_on_support Q h D I hsep hy
      · exact hcolOut (quotientEdgeLift Q e).1 (quotientEdgeLift Q e).2 hx hrelLift hy
    · exact combineQuotientPatches_column_on_support Q h D I hsep hy

/-- Combining quotient patches preserves each coordinate monotonicity shared by the graph and
the isolated patches (the proof of Lemma 2.11 [`lem:polymer-factorization`]; Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotient_polymer_preserves_antitone {k : ℕ}
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Set (TransverseQuotientSites Q)) (I : Fin k → Cube → Bool)
    (j : Fin 3) (hbase : AntitoneIn j (sosSpin h.1))
    (hpatchMono : ∀ i, AntitoneIn j (I i))
    (hsep : QuotientPairwiseSeparatedSupports Q D)
    (hsupport : ∀ i, PlaneDiffSupport (I i) h.1 =
      quotientSupportLift Q (D i)) :
    AntitoneIn j (combineQuotientPatches Q h D I) := by
  intro c
  let c' := stepCube c j
  let x := squareOfCube c
  let y := squareOfCube c'
  have hstep : TiltedIsing.StarAdj c c' := by
    rcases c with ⟨a, b, d⟩
    fin_cases j
    · change (a, b, d) ≠ (a + 1, b, d) ∧
        (a - (a + 1)) ^ 2 + (b - b) ^ 2 + (d - d) ^ 2 ≤ 2
      constructor
      · intro heq
        have ha : a = a + 1 := congrArg Prod.fst heq
        omega
      · have ha : a - (a + 1) = -1 := by omega
        rw [ha]
        norm_num
    · change (a, b, d) ≠ (a, b + 1, d) ∧
        (a - a) ^ 2 + (b - (b + 1)) ^ 2 + (d - d) ^ 2 ≤ 2
      constructor
      · intro heq
        have hb : b = b + 1 := congrArg (fun c : Cube => c.2.1) heq
        omega
      · have hb : b - (b + 1) = -1 := by omega
        rw [hb]
        norm_num
    · change (a, b, d) ≠ (a, b, d + 1) ∧
        (a - a) ^ 2 + (b - b) ^ 2 + (d - (d + 1)) ^ 2 ≤ 2
      constructor
      · intro heq
        have hd : d = d + 1 := congrArg (fun c : Cube => c.2.2) heq
        omega
      · have hd : d - (d + 1) = -1 := by omega
        rw [hd]
        norm_num
  have hrel := quotient_projection_starAdj Q hstep
  change combineQuotientPatches Q h D I c' ≤ combineQuotientPatches Q h D I c
  by_cases hx : ∃ i, QuotientAddGroup.mk x ∈ D i
  · obtain ⟨i, hi⟩ := hx
    have hcur := combineQuotientPatches_on_support Q h D I hsep
      (c := c) (by simpa [x, squareOfCube] using hi)
    have hnext : combineQuotientPatches Q h D I c' = I i c' := by
      by_cases hy : QuotientAddGroup.mk y ∈ D i
      · exact combineQuotientPatches_on_support Q h D I hsep
          (c := c') (by simpa [y, squareOfCube] using hy)
      · have hnone : ∀ l, QuotientAddGroup.mk y ∉ D l := by
          intro l hl
          by_cases hil : i = l
          · subst l
            exact hy hl
          · exact hsep i l hil _ hi _ hl (by simpa [x, y] using hrel)
        have hcomb := combineQuotientPatches_eq_reference Q h D I c'
          (by intro l hl; exact hnone l (by simpa [y, squareOfCube] using hl))
        have hpatchRef : I i c' = sosSpin h.1 c' :=
          quotientPatch_eq_reference (hsupport i)
            (by simpa [y, squareOfCube, quotientSupportLift] using hy)
        exact hcomb.trans hpatchRef.symm
    rw [hnext, hcur]
    exact hpatchMono i c
  · by_cases hy : ∃ i, QuotientAddGroup.mk y ∈ D i
    · obtain ⟨i, hi⟩ := hy
      have hnext := combineQuotientPatches_on_support Q h D I hsep
        (c := c') (by simpa [y, squareOfCube] using hi)
      have hcur : combineQuotientPatches Q h D I c = sosSpin h.1 c := by
        apply combineQuotientPatches_eq_reference Q h D I c
        intro l hl
        exact hx ⟨l, by simpa [x, squareOfCube] using hl⟩
      have hpatchRef : I i c = sosSpin h.1 c :=
        quotientPatch_eq_reference (hsupport i)
          (by simpa [x, squareOfCube, quotientSupportLift] using
            (show QuotientAddGroup.mk x ∉ D i from fun hi' => hx ⟨i, hi'⟩))
      rw [hnext, hcur, ← hpatchRef]
      exact hpatchMono i c
    · have hcur : combineQuotientPatches Q h D I c = sosSpin h.1 c := by
        apply combineQuotientPatches_eq_reference Q h D I c
        intro l hl
        exact hx ⟨l, by simpa [x, squareOfCube] using hl⟩
      have hnext : combineQuotientPatches Q h D I c' = sosSpin h.1 c' := by
        apply combineQuotientPatches_eq_reference Q h D I c'
        intro l hl
        exact hy ⟨l, by simpa [y, squareOfCube] using hl⟩
      rw [hnext, hcur]
      exact hbase c

/-- Quotient excess is additive for pairwise separated patches. Site and directed-edge sums run
over the quotient vertices and direction-labelled edge orbits, so loops and parallel edges are
counted with their full incidence data (the proof of Lemma 2.11 [`lem:polymer-factorization`]; the proof of Lemma 2.15 [`lem:quotient-one-step`]).

```lean
theorem quotientPreimageExcessOn_add {k: ℕ}
 (Q: FiniteTransverseQuotient)
 (h: QuotientPeriodicHeight Q)
 (D: Fin k → Set (TransverseQuotientSites Q)) (I: Fin k → Cube → Bool)
 (hsep: QuotientPairwiseSeparatedSupports Q D)
 (hsupport: ∀ i, PlaneDiffSupport (I i) h.1 =
 quotientSupportLift Q (D i)):
 quotientPreimageExcessOn Q (combineQuotientPatches Q h D I)
 (⋃ i, D i) = ∑ i, quotientPreimageExcessOn Q (I i) (D i)
```
* `Q`, `h`, `D`, and `I` specify the carrier, reference graph, supports, and patches.
* `hsep` separates supports; `hsupport` identifies each lifted disagreement support.
* The conclusion is exact additivity with one term per direction-labelled edge orbit. -/
theorem quotientPreimageExcessOn_add {k : ℕ}
    (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q)
    (D : Fin k → Set (TransverseQuotientSites Q)) (I : Fin k → Cube → Bool)
    (hsep : QuotientPairwiseSeparatedSupports Q D)
    (hsupport : ∀ i, PlaneDiffSupport (I i) h.1 =
      quotientSupportLift Q (D i)) :
    quotientPreimageExcessOn Q (combineQuotientPatches Q
      h D I) (⋃ i, D i) =
      ∑ i, quotientPreimageExcessOn Q (I i) (D i) := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  have hvertices :
      (∑ v : TransverseQuotientSites Q,
        if v ∈ ⋃ i, D i then
          dots (combineQuotientPatches Q h D I) (quotientSiteRepresentative Q v) - 1 else 0) =
        ∑ i, ∑ v : TransverseQuotientSites Q,
          if v ∈ D i then dots (I i) (quotientSiteRepresentative Q v) - 1 else 0 := by
    calc
      _ = ∑ v : TransverseQuotientSites Q, ∑ i : Fin k,
          if v ∈ D i then dots (I i) (quotientSiteRepresentative Q v) - 1 else 0 := by
        apply Fintype.sum_congr
        intro v
        by_cases hv : v ∈ ⋃ i, D i
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
          have huniq : ∀ j, j ≠ i → v ∉ D j := by
            intro j hji hj
            exact hsep i j hji.symm v hi v hj (Or.inl rfl)
          have hrep : QuotientAddGroup.mk (quotientSiteRepresentative Q v) ∈ D i := by
            rw [quotientSiteRepresentative_spec]
            exact hi
          have hcol : column (combineQuotientPatches Q h D I)
              (quotientSiteRepresentative Q v) = column (I i)
                (quotientSiteRepresentative Q v) := by
            exact combineQuotientPatches_column_on_support Q h D I hsep hrep
          have hdots : dots (combineQuotientPatches Q h D I)
              (quotientSiteRepresentative Q v) =
                dots (I i) (quotientSiteRepresentative Q v) := by
            simp [dots, dotLevels, hcol]
          have hsum : (∑ j : Fin k,
              if v ∈ D j then dots (I j) (quotientSiteRepresentative Q v) - 1 else 0) =
              dots (I i) (quotientSiteRepresentative Q v) - 1 := by
            calc
              _ = (if v ∈ D i then
                  dots (I i) (quotientSiteRepresentative Q v) - 1 else 0) :=
                Fintype.sum_eq_single i (fun j hji => by simp [huniq j hji])
              _ = dots (I i) (quotientSiteRepresentative Q v) - 1 := by simp [hi]
          rw [if_pos hv, hdots, hsum]
        · have hnone : ∀ i, v ∉ D i := by
            intro i hi
            exact hv (Set.mem_iUnion.mpr ⟨i, hi⟩)
          simp [hv, hnone]
      _ = ∑ i, ∑ v : TransverseQuotientSites Q,
          if v ∈ D i then dots (I i) (quotientSiteRepresentative Q v) - 1 else 0 :=
        Finset.sum_comm
  have hedges :
      (∑ e : QuotientEdgeOrbit Q,
        if quotientEdgeTouchesSupport (⋃ i, D i) e then
          arrMin (combineQuotientPatches Q h D I) (quotientEdgeLift Q e) else 0) =
        ∑ i, ∑ e : QuotientEdgeOrbit Q,
          if quotientEdgeTouchesSupport (D i) e then
            arrMin (I i) (quotientEdgeLift Q e) else 0 := by
    calc
      _ = ∑ e : QuotientEdgeOrbit Q, ∑ i : Fin k,
          if quotientEdgeTouchesSupport (D i) e then
            arrMin (I i) (quotientEdgeLift Q e) else 0 := by
        apply Fintype.sum_congr
        intro e
        let x := (quotientEdgeLift Q e).1
        let y := (quotientEdgeLift Q e).2
        have hrel := quotient_edgeOrbit_sqStarAdj Q e
        by_cases he : quotientEdgeTouchesSupport (⋃ i, D i) e
        · have hex : ∃ i, quotientEdgeTouchesSupport (D i) e := by
            rcases he with hx | hy
            · rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
              exact ⟨i, Or.inl hi⟩
            · rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
              exact ⟨i, Or.inr hi⟩
          obtain ⟨i, hi⟩ := hex
          have huniq : ∀ j, j ≠ i → ¬ quotientEdgeTouchesSupport (D j) e := by
            intro j hji hj
            rcases hi with htail | hhead
            · rcases hj with hjtail | hjhead
              · exact hsep i j hji.symm e.1 htail e.1 hjtail (Or.inl rfl)
              · exact hsep i j hji.symm e.1 htail (quotientEdgeHead e) hjhead hrel
            · rcases hj with hjtail | hjhead
              · exact hsep i j hji.symm (quotientEdgeHead e) hhead e.1 hjtail
                  (quotientSqStarAdj_symm hrel)
              · exact hsep i j hji.symm (quotientEdgeHead e) hhead
                  (quotientEdgeHead e) hjhead (Or.inl rfl)
          have hcols := combineQuotientPatches_columns_on_edge Q h D I hsep
            (fun j => hsupport j) i e hi
          have harr : arrMin (combineQuotientPatches Q h D I)
              (quotientEdgeLift Q e) = arrMin (I i) (quotientEdgeLift Q e) := by
            simp [arrMin, arrows, arrowLevels, hcols.1, hcols.2]
          have hsum : (∑ j : Fin k,
              if quotientEdgeTouchesSupport (D j) e then
                arrMin (I j) (quotientEdgeLift Q e) else 0) =
              arrMin (I i) (quotientEdgeLift Q e) := by
            calc
              _ = (if quotientEdgeTouchesSupport (D i) e then
                  arrMin (I i) (quotientEdgeLift Q e) else 0) :=
                Fintype.sum_eq_single i (fun j hji => by simp [huniq j hji])
              _ = arrMin (I i) (quotientEdgeLift Q e) := by simp [hi]
          rw [if_pos he, harr, hsum]
        · have hnone : ∀ i, ¬ quotientEdgeTouchesSupport (D i) e := by
            intro i hi
            exact he (by
              rcases hi with htail | hhead
              · exact Or.inl (Set.mem_iUnion.mpr ⟨i, htail⟩)
              · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hhead⟩))
          simp [he, hnone]
      _ = ∑ i, ∑ e : QuotientEdgeOrbit Q,
          if quotientEdgeTouchesSupport (D i) e then
            arrMin (I i) (quotientEdgeLift Q e) else 0 := Finset.sum_comm
  unfold quotientPreimageExcessOn
  rw [hvertices, hedges]
  calc
    (∑ i, ∑ v : TransverseQuotientSites Q,
        if v ∈ D i then dots (I i) (quotientSiteRepresentative Q v) - 1 else 0) +
      2 * (∑ i, ∑ e : QuotientEdgeOrbit Q,
        if quotientEdgeTouchesSupport (D i) e then
          arrMin (I i) (quotientEdgeLift Q e) else 0) =
      ∑ i, ((∑ v : TransverseQuotientSites Q,
          if v ∈ D i then dots (I i) (quotientSiteRepresentative Q v) - 1 else 0) +
        2 * (∑ e : QuotientEdgeOrbit Q,
          if quotientEdgeTouchesSupport (D i) e then
            arrMin (I i) (quotientEdgeLift Q e) else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    _ = ∑ i, quotientPreimageExcessOn Q (I i) (D i) := by
      simp [quotientPreimageExcessOn]

private theorem combineQuotientPatches_periodic {k : ℕ}
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Set (TransverseQuotientSites Q)) (I : Fin k → Cube → Bool)
    (hsep : QuotientPairwiseSeparatedSupports Q D)
    (hpatch : ∀ i, IsQuotientPeriodicConfig Q (I i)) :
    IsQuotientPeriodicConfig Q (combineQuotientPatches Q h D I) := by
  intro p c
  have hclass := quotientTranslate_squareClass Q p c
  by_cases hc : ∃ i, QuotientAddGroup.mk (squareOfCube c) ∈ D i
  · obtain ⟨i, hi⟩ := hc
    have htranslated : QuotientAddGroup.mk
        (squareOfCube (quotientTranslateCube Q p c)) ∈ D i := by
      rw [hclass]
      exact hi
    rw [combineQuotientPatches_on_support Q h D I hsep hi,
      combineQuotientPatches_on_support Q h D I hsep htranslated]
    exact hpatch i p c
  · have hc' : ∀ i, QuotientAddGroup.mk (squareOfCube c) ∉ D i := by
      intro i hi
      exact hc ⟨i, hi⟩
    have htranslated : ∀ i,
        QuotientAddGroup.mk (squareOfCube (quotientTranslateCube Q p c)) ∉ D i := by
      intro i hi
      apply hc'
      rw [← hclass]
      exact hi
    rw [combineQuotientPatches_eq_reference Q h D I c hc',
      combineQuotientPatches_eq_reference Q h D I (quotientTranslateCube Q p c)
        htranslated]
    exact quotientGraphSpin_periodic Q h p c

/-- Insertion of pairwise separated modifications on a finite transverse quotient. This is the
quotient form of the insertion clause of `lem:polymer-factorization` and establishes the support,
charge, and no-bubble inputs needed before its excess identity
(the proof of Lemma 2.11 [`lem:polymer-factorization`]; Lemma 2.15 [`lem:quotient-one-step`]).

```lean
theorem quotient_polymer_insertion {k: ℕ} (Q: FiniteTransverseQuotient)
 (h: QuotientPeriodicHeight Q) (D: Fin k → Set (TransverseQuotientSites Q))
 (I: Fin k → Cube → Bool)
 (hsep: QuotientPairwiseSeparatedSupports Q D)
 (hpatch: ∀ i, IsQuotientModification Q (I i) h (D i)):
 IsQuotientModification Q (combineQuotientPatches Q h D I) h
 (⋃ i, D i) ∧
 PlaneDiffSupport (combineQuotientPatches Q h D I) h.1 =
 quotientSupportLift Q (⋃ i, D i)
```
* `Q` and `h` are the finite transverse quotient and its prescribed periodic height.
* `D` and `I` are the quotient supports and their modifications; `hsep` is non-adjacency.
* `hpatch` supplies periodicity, no bubbles, charges, and exact support for every patch.
* The conclusion is that the combined patch is a quotient modification with exactly the union
 support. -/
theorem quotient_polymer_insertion {k : ℕ} (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Fin k → Set (TransverseQuotientSites Q))
    (I : Fin k → Cube → Bool)
    (hsep : QuotientPairwiseSeparatedSupports Q D)
    (hpatch : ∀ i, IsQuotientModification Q (I i) h (D i)) :
    IsQuotientModification Q (combineQuotientPatches Q h D I) h
      (⋃ i, D i) ∧
    PlaneDiffSupport (combineQuotientPatches Q h D I) h.1 =
      quotientSupportLift Q (⋃ i, D i) := by
  classical
  have hnoBubble := quotient_noBubbleFirstExit Q h D I hsep
    (fun i => ⟨(hpatch i).2.1, (hpatch i).2.2.2⟩)
  have hperiodic := combineQuotientPatches_periodic Q h D I hsep
    (fun i => (hpatch i).1)
  have hcharge : ∀ x, charge (column (combineQuotientPatches Q h D I) x) = h.1 x := by
    intro x
    by_cases hx : ∃ i, QuotientAddGroup.mk x ∈ D i
    · obtain ⟨i, hi⟩ := hx
      rw [combineQuotientPatches_column_on_support Q h D I hsep hi]
      exact (hpatch i).2.2.1 x
    · have hout : ∀ i, QuotientAddGroup.mk x ∉ D i := by
        intro i hi
        exact hx ⟨i, hi⟩
      rw [combineQuotientPatches_column_outside Q h D I hout]
      exact charge_quotientGraph_column Q h x
  have hsupport : PlaneDiffSupport (combineQuotientPatches Q h D I) h.1 =
      quotientSupportLift Q (⋃ i, D i) := by
    ext x
    constructor
    · intro hdiff
      by_contra hnot
      have hout : ∀ i, QuotientAddGroup.mk x ∉ D i := by
        intro i hi
        exact hnot (Set.mem_iUnion.mpr ⟨i, hi⟩)
      have hcol := combineQuotientPatches_column_outside Q h D I hout
      exact hdiff hcol
    · intro hx
      rcases Set.mem_iUnion.mp (by simpa [quotientSupportLift] using hx) with ⟨i, hi⟩
      have hcol := combineQuotientPatches_column_on_support Q h D I hsep hi
      have hpatchDiff : x ∈ PlaneDiffSupport (I i) h.1 := by
        rw [(hpatch i).2.2.2]
        exact hi
      change column (combineQuotientPatches Q h D I) x ≠ column (sosSpin h.1) x
      rw [hcol]
      exact hpatchDiff
  exact ⟨⟨hperiodic, hnoBubble.2, hcharge, by simpa using hsupport⟩, hsupport⟩

/-- Isolate one quotient support of a configuration, completing its complement by the reference
graph. The membership test is on quotient classes, so this is well defined across wrapping
seams. -/
noncomputable def isolateQuotientPatch (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q))
    (σ : Cube → Bool) (c : Cube) : Bool := by
  classical
  exact if QuotientAddGroup.mk (squareOfCube c) ∈ D then σ c else sosSpin h.1 c

private theorem isolateQuotientPatch_on_support (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q))
    (σ : Cube → Bool) {c : Cube}
    (hc : QuotientAddGroup.mk (squareOfCube c) ∈ D) :
    isolateQuotientPatch Q h D σ c = σ c := by
  simp [isolateQuotientPatch, hc]

private theorem isolateQuotientPatch_outside_support (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q))
    (σ : Cube → Bool) {c : Cube}
    (hc : QuotientAddGroup.mk (squareOfCube c) ∉ D) :
    isolateQuotientPatch Q h D σ c = sosSpin h.1 c := by
  simp [isolateQuotientPatch, hc]

/-- Deleting other quotient supports preserves each coordinate monotonicity of the input
(the proof of Lemma 2.11 [`lem:polymer-factorization`]; Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotient_isolate_preserves_antitone {k : ℕ}
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Set (TransverseQuotientSites Q)) (σ : Cube → Bool)
    (hsep : QuotientPairwiseSeparatedSupports Q D)
    (hsupport : PlaneDiffSupport σ h.1 = quotientSupportLift Q (⋃ i, D i))
    (j : Fin 3) (hbase : AntitoneIn j (sosSpin h.1)) (hσ : AntitoneIn j σ)
    (i : Fin k) :
    AntitoneIn j (isolateQuotientPatch Q h (D i) σ) := by
  intro c
  let c' := stepCube c j
  let x := squareOfCube c
  let y := squareOfCube c'
  have hstep : TiltedIsing.StarAdj c c' := by
    rcases c with ⟨a, b, d⟩
    fin_cases j
    · change (a, b, d) ≠ (a + 1, b, d) ∧
        (a - (a + 1)) ^ 2 + (b - b) ^ 2 + (d - d) ^ 2 ≤ 2
      constructor
      · intro heq
        have ha : a = a + 1 := congrArg Prod.fst heq
        omega
      · have ha : a - (a + 1) = -1 := by omega
        rw [ha]
        norm_num
    · change (a, b, d) ≠ (a, b + 1, d) ∧
        (a - a) ^ 2 + (b - (b + 1)) ^ 2 + (d - d) ^ 2 ≤ 2
      constructor
      · intro heq
        have hb : b = b + 1 := congrArg (fun c : Cube => c.2.1) heq
        omega
      · have hb : b - (b + 1) = -1 := by omega
        rw [hb]
        norm_num
    · change (a, b, d) ≠ (a, b, d + 1) ∧
        (a - a) ^ 2 + (b - b) ^ 2 + (d - (d + 1)) ^ 2 ≤ 2
      constructor
      · intro heq
        have hd : d = d + 1 := congrArg (fun c : Cube => c.2.2) heq
        omega
      · have hd : d - (d + 1) = -1 := by omega
        rw [hd]
        norm_num
  have hrel := quotient_projection_starAdj Q hstep
  have hout : QuotientAddGroup.mk y ∉ D i →
      (QuotientAddGroup.mk x ∈ D i →
        ∀ l, QuotientAddGroup.mk y ∉ D l) := by
    intro hy hx l hl
    by_cases hil : i = l
    · subst l
      exact hy hl
    · exact hsep i l hil _ hx _ hl (by simpa [x, y] using hrel)
  have hback : QuotientAddGroup.mk x ∉ D i →
      (QuotientAddGroup.mk y ∈ D i →
        ∀ l, QuotientAddGroup.mk x ∉ D l) := by
    intro hx hy l hl
    by_cases hil : i = l
    · subst l
      exact hx hl
    · exact hsep i l hil _ hy _ hl
        (quotientSqStarAdj_symm (by simpa [x, y] using hrel))
  have hσRef (z : Cube) (hz : ∀ l,
      QuotientAddGroup.mk (squareOfCube z) ∉ D l) : σ z = sosSpin h.1 z := by
    apply eq_sosSpin_of_not_mem_diffSupport
    rw [hsupport]
    have hnot : QuotientAddGroup.mk (squareOfCube z) ∉ ⋃ l, D l := by
      intro hmem
      rcases Set.mem_iUnion.mp hmem with ⟨l, hl⟩
      exact hz l hl
    simpa [quotientSupportLift] using hnot
  by_cases hx : QuotientAddGroup.mk x ∈ D i
  · by_cases hy : QuotientAddGroup.mk y ∈ D i
    · rw [isolateQuotientPatch_on_support Q h (D i) σ
        (c := c') (by simpa [y, squareOfCube] using hy),
      isolateQuotientPatch_on_support Q h (D i) σ (by simpa [x, squareOfCube] using hx)]
      exact hσ c
    · have hnone := hout hy (by simpa [x] using hx)
      have hσy : σ c' = sosSpin h.1 c' := hσRef c' (by simpa [y, squareOfCube] using hnone)
      rw [isolateQuotientPatch_outside_support Q h (D i) σ
          (by simpa [y, squareOfCube] using hy),
        isolateQuotientPatch_on_support Q h (D i) σ (by simpa [x, squareOfCube] using hx),
        ← hσy]
      exact hσ c
  · by_cases hy : QuotientAddGroup.mk y ∈ D i
    · have hnone := hback (by simpa [x] using hx) hy
      have hσx : σ c = sosSpin h.1 c := hσRef c (by simpa [x, squareOfCube] using hnone)
      rw [isolateQuotientPatch_on_support Q h (D i) σ
          (c := c') (by simpa [y, squareOfCube] using hy),
        isolateQuotientPatch_outside_support Q h (D i) σ
          (by simpa [x, squareOfCube] using hx),
        ← hσx]
      exact hσ c
    · rw [isolateQuotientPatch_outside_support Q h (D i) σ
        (by simpa [y, squareOfCube] using hy),
      isolateQuotientPatch_outside_support Q h (D i) σ
        (by simpa [x, squareOfCube] using hx)]
      exact hbase c

private theorem isolateQuotientPatch_periodic (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q))
    (σ : Cube → Bool) (hσ : IsQuotientPeriodicConfig Q σ) :
    IsQuotientPeriodicConfig Q (isolateQuotientPatch Q h D σ) := by
  intro p c
  have hclass := quotientTranslate_squareClass Q p c
  by_cases hc : QuotientAddGroup.mk (squareOfCube c) ∈ D
  · have htranslated : QuotientAddGroup.mk
        (squareOfCube (quotientTranslateCube Q p c)) ∈ D := by
      rw [hclass]
      exact hc
    rw [isolateQuotientPatch_on_support Q h D σ hc,
      isolateQuotientPatch_on_support Q h D σ htranslated]
    exact hσ p c
  · have htranslated : QuotientAddGroup.mk
        (squareOfCube (quotientTranslateCube Q p c)) ∉ D := by
      intro hi
      apply hc
      rw [← hclass]
      exact hi
    rw [isolateQuotientPatch_outside_support Q h D σ hc,
      isolateQuotientPatch_outside_support Q h D σ htranslated]
    exact quotientGraphSpin_periodic Q h p c

private theorem quotientFirstExit_isolate {k : ℕ}
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Set (TransverseQuotientSites Q)) (σ : Cube → Bool)
    (hsep : QuotientPairwiseSeparatedSupports Q D)
    (hsupport : PlaneDiffSupport σ h.1 = quotientSupportLift Q (⋃ i, D i))
    (i : Fin k) {c : Cube}
    (hc : QuotientAddGroup.mk (squareOfCube c) ∈ D i) :
    ((∃ d, OccupiedPath σ c d ∧ InOccupiedLowerTail σ d) ↔
      (∃ d, OccupiedPath (isolateQuotientPatch Q h (D i) σ) c d ∧
        InOccupiedLowerTail (isolateQuotientPatch Q h (D i) σ) d)) ∧
    ((∃ d, VacantPath σ c d ∧ InVacantUpperTail σ d) ↔
      (∃ d, VacantPath (isolateQuotientPatch Q h (D i) σ) c d ∧
        InVacantUpperTail (isolateQuotientPatch Q h (D i) σ) d)) := by
  let DS : Fin k → Set Square := fun j => quotientSupportLift Q (D j)
  have hsepSet : ∀ a b, a ≠ b → ∀ x ∈ DS a, ∀ y ∈ DS b,
      ¬ (x = y ∨ SqStarAdj x y) := by
    intro a b hab x hx y hy
    exact quotientLift_pairwiseSeparated Q D hsep hab hx hy
  have hcSet : squareOfCube c ∈ DS i := by simpa [DS, quotientSupportLift] using hc
  have heq : ∀ q, squareOfCube q ∈ DS i →
      σ q = isolateQuotientPatch Q h (D i) σ q := by
    intro q hq
    apply (isolateQuotientPatch_on_support Q h (D i) σ ?_).symm
    simpa [DS, quotientSupportLift] using hq
  have hout : ∀ q, (∀ j, squareOfCube q ∉ DS j) →
      σ q = sosSpin h.1 q ∧ isolateQuotientPatch Q h (D i) σ q = sosSpin h.1 q := by
    intro q hq
    constructor
    · apply eq_sosSpin_of_not_mem_diffSupport
      have hnot : squareOfCube q ∉ quotientSupportLift Q (⋃ j, D j) := by
        intro hmem
        rcases Set.mem_iUnion.mp (by simpa [quotientSupportLift] using hmem) with ⟨j, hj⟩
        exact hq j (by simpa [DS, quotientSupportLift] using hj)
      rw [hsupport]
      exact hnot
    · apply isolateQuotientPatch_outside_support Q h (D i) σ
      intro hi
      exact hq i (by simpa [DS, quotientSupportLift] using hi)
  have hocc := firstExit_occupiedPath_iff h.1 DS hsepSet i σ
    (isolateQuotientPatch Q h (D i) σ) hcSet heq hout
  have hvac := firstExit_vacantPath_iff h.1 DS hsepSet i σ
    (isolateQuotientPatch Q h (D i) σ) hcSet heq hout
  exact ⟨hocc, hvac⟩

/-- Restriction/deletion for a quotient modification. The isolated patch is periodic, preserves
the prescribed charge, has its exact quotient support, and has no bubbles by first exit
(the proof of Lemma 2.11 [`lem:polymer-factorization`]; the proof of Lemma 2.15 [`lem:quotient-one-step`]).

```lean
theorem quotient_polymer_deletion {k: ℕ}
 (Q: FiniteTransverseQuotient) (h: QuotientPeriodicHeight Q)
 (D: Fin k → Set (TransverseQuotientSites Q)) (σ : Cube → Bool)
 (hsep: QuotientPairwiseSeparatedSupports Q D)
 (hσ : IsQuotientModification Q σ h (⋃ i, D i)) (i: Fin k):
 IsQuotientModification Q (isolateQuotientPatch Q h (D i) σ) h (D i)
```
* `Q`, `h`, and the finite family `D` specify the carrier, reference graph, and supports.
* `hsep` requires distinct supports to be non-star-adjacent.
* `σ` is a modification of their union; `i` selects the retained support.
* The conclusion is that the isolated patch is a quotient modification on `D i`. -/
theorem quotient_polymer_deletion {k : ℕ}
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Set (TransverseQuotientSites Q)) (σ : Cube → Bool)
    (hsep : QuotientPairwiseSeparatedSupports Q D)
    (hσ : IsQuotientModification Q σ h (⋃ i, D i)) (i : Fin k) :
    IsQuotientModification Q (isolateQuotientPatch Q h (D i) σ) h (D i) := by
  classical
  have hperiodic := isolateQuotientPatch_periodic Q h (D i) σ (hσ.1)
  have hnoBubble : PlaneNoBubble (isolateQuotientPatch Q h (D i) σ) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      by_cases hx : QuotientAddGroup.mk x ∈ D i
      · have hcol : column (isolateQuotientPatch Q h (D i) σ) x = column σ x := by
          funext z
          exact isolateQuotientPatch_on_support Q h (D i) σ hx
        rw [hcol]
        exact hσ.2.1.1 x
      · have hcol : column (isolateQuotientPatch Q h (D i) σ) x =
          column (sosSpin h.1) x := by
          funext z
          exact isolateQuotientPatch_outside_support Q h (D i) σ hx
        rw [hcol]
        exact sosSpin_hasVerticalEnds h.1 x
    · intro c hc
      by_cases hx : QuotientAddGroup.mk (squareOfCube c) ∈ D i
      · have hstart := isolateQuotientPatch_on_support Q h (D i) σ hx
        have hσstart : σ c = true := by rw [← hstart]; exact hc
        obtain ⟨d, hp, ht⟩ := hσ.2.1.2.1 c hσstart
        exact (quotientFirstExit_isolate Q h D σ hsep hσ.2.2.2 i hx).1.mp
          ⟨d, hp, ht⟩
      · have hstart := isolateQuotientPatch_outside_support Q h (D i) σ hx
        have hsos : sosSpin h.1 c = true := by rw [← hstart]; exact hc
        have hcolumn : ∀ z,
            sosSpin h.1 (c.1, c.2.1, z) =
              isolateQuotientPatch Q h (D i) σ (c.1, c.2.1, z) := by
          intro z
          exact (isolateQuotientPatch_outside_support Q h (D i) σ (by
            simpa [squareOfCube] using hx)).symm
        exact ⟨c, Relation.ReflTransGen.refl,
          quotientOccupiedTail_transfer hcolumn (sosSpin_occupiedTail h.1 hsos)⟩
    · intro c hc
      by_cases hx : QuotientAddGroup.mk (squareOfCube c) ∈ D i
      · have hstart := isolateQuotientPatch_on_support Q h (D i) σ hx
        have hσstart : σ c = false := by
          cases hv : σ c with
          | false => rfl
          | true => rw [hstart, hv] at hc; cases hc
        obtain ⟨d, hp, ht⟩ := hσ.2.1.2.2 c hσstart
        exact (quotientFirstExit_isolate Q h D σ hsep hσ.2.2.2 i hx).2.mp
          ⟨d, hp, ht⟩
      · have hstart := isolateQuotientPatch_outside_support Q h (D i) σ hx
        have hsos : sosSpin h.1 c = false := by
          cases hv : sosSpin h.1 c with
          | false => rfl
          | true => rw [hstart, hv] at hc; cases hc
        have hcolumn : ∀ z,
            sosSpin h.1 (c.1, c.2.1, z) =
              isolateQuotientPatch Q h (D i) σ (c.1, c.2.1, z) := by
          intro z
          exact (isolateQuotientPatch_outside_support Q h (D i) σ (by
            simpa [squareOfCube] using hx)).symm
        exact ⟨c, Relation.ReflTransGen.refl,
          quotientVacantTail_transfer hcolumn (sosSpin_vacantTail h.1 hsos)⟩
  have hcharge : ∀ x, charge (column (isolateQuotientPatch Q h (D i) σ) x) = h.1 x := by
    intro x
    by_cases hx : QuotientAddGroup.mk x ∈ D i
    · rw [show column (isolateQuotientPatch Q h (D i) σ) x = column σ x from by
        funext z; exact isolateQuotientPatch_on_support Q h (D i) σ hx]
      exact hσ.2.2.1 x
    · rw [show column (isolateQuotientPatch Q h (D i) σ) x =
        column (sosSpin h.1) x from by
          funext z; exact isolateQuotientPatch_outside_support Q h (D i) σ hx]
      exact charge_quotientGraph_column Q h x
  have hsupport : PlaneDiffSupport (isolateQuotientPatch Q h (D i) σ) h.1 =
      quotientSupportLift Q (D i) := by
    ext x
    by_cases hx : QuotientAddGroup.mk x ∈ D i
    · have hcol : column (isolateQuotientPatch Q h (D i) σ) x = column σ x := by
        funext z
        exact isolateQuotientPatch_on_support Q h (D i) σ hx
      have hσmem : x ∈ PlaneDiffSupport σ h.1 := by
        rw [hσ.2.2.2]
        apply Set.mem_iUnion.mpr ⟨i, ?_⟩
        simpa [quotientSupportLift] using hx
      change column (isolateQuotientPatch Q h (D i) σ) x ≠
        column (sosSpin h.1) x ↔ QuotientAddGroup.mk x ∈ D i
      rw [hcol]
      constructor
      · intro _
        exact hx
      · intro _
        exact hσmem
    · have hcol : column (isolateQuotientPatch Q h (D i) σ) x =
        column (sosSpin h.1) x := by
        funext z
        exact isolateQuotientPatch_outside_support Q h (D i) σ hx
      change column (isolateQuotientPatch Q h (D i) σ) x ≠
        column (sosSpin h.1) x ↔ QuotientAddGroup.mk x ∈ D i
      rw [hcol]
      simp [hx]
  exact ⟨hperiodic, hnoBubble, hcharge, hsupport⟩

private theorem combineQuotientPatches_isolate {k : ℕ}
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Set (TransverseQuotientSites Q)) (σ : Cube → Bool)
    (hsep : QuotientPairwiseSeparatedSupports Q D)
    (hsupport : PlaneDiffSupport σ h.1 = quotientSupportLift Q (⋃ i, D i)) :
    combineQuotientPatches Q h D (fun i => isolateQuotientPatch Q h (D i) σ) = σ := by
  classical
  funext c
  by_cases hc : ∃ i, QuotientAddGroup.mk (squareOfCube c) ∈ D i
  · obtain ⟨i, hi⟩ := hc
    rw [combineQuotientPatches_on_support Q h D
      (fun j => isolateQuotientPatch Q h (D j) σ) hsep hi]
    exact isolateQuotientPatch_on_support Q h (D i) σ hi
  · have hout : ∀ i, QuotientAddGroup.mk (squareOfCube c) ∉ D i := by
      intro i hi
      exact hc ⟨i, hi⟩
    rw [combineQuotientPatches_eq_reference Q h D
      (fun i => isolateQuotientPatch Q h (D i) σ) c hout]
    have hnot : squareOfCube c ∉ PlaneDiffSupport σ h.1 := by
      rw [hsupport]
      simpa [quotientSupportLift] using hout
    exact (eq_sosSpin_of_not_mem_diffSupport hnot).symm

/-- Unique quotient polymer decomposition: deletion gives each isolated patch, and insertion
reassembles them. This is the support and admissibility part of the quotient factorization clause
(the proof of Lemma 2.11 [`lem:polymer-factorization`]; the proof of Lemma 2.15 [`lem:quotient-one-step`]).

```lean
theorem quotient_polymer_unique_decomposition {k: ℕ}
 (Q: FiniteTransverseQuotient) (h: QuotientPeriodicHeight Q)
 (D: Fin k → Set (TransverseQuotientSites Q)) (σ : Cube → Bool)
 (hsep: QuotientPairwiseSeparatedSupports Q D)
 (hσ : IsQuotientModification Q σ h (⋃ i, D i)):
 ∃! I: Fin k → Cube → Bool,
 (∀ i, IsQuotientModification Q (I i) h (D i)) ∧
 combineQuotientPatches Q h D I = σ
```
* `Q`, `h`, and the finite family `D` specify the quotient carrier and quotient supports.
* `hsep` imposes pairwise non-star-adjacency on distinct supports.
* `σ` is a quotient modification whose exact disagreement support is the union of the `D i`.
* There is a unique family of quotient modifications on each `D i` whose combined patches equal
 `σ`.
- This is the polymer support decomposition; it does not prove reconstruction from equal quotient
 decorations.
-/
theorem quotient_polymer_unique_decomposition {k : ℕ}
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Set (TransverseQuotientSites Q)) (σ : Cube → Bool)
    (hsep : QuotientPairwiseSeparatedSupports Q D)
    (hσ : IsQuotientModification Q σ h (⋃ i, D i)) :
    ∃! I : Fin k → Cube → Bool,
      (∀ i, IsQuotientModification Q (I i) h (D i)) ∧
        combineQuotientPatches Q h D I = σ := by
  classical
  let I := fun i => isolateQuotientPatch Q h (D i) σ
  refine ⟨I, ⟨?_, ?_⟩, ?_⟩
  · intro i
    exact quotient_polymer_deletion Q h D σ hsep hσ i
  · exact combineQuotientPatches_isolate Q h D σ hsep hσ.2.2.2
  · intro J hJ
    funext i
    funext c
    by_cases hc : QuotientAddGroup.mk (squareOfCube c) ∈ D i
    · have hcombined := combineQuotientPatches_on_support Q h D J hsep hc
      calc
        J i c = combineQuotientPatches Q h D J c := hcombined.symm
        _ = σ c := congrFun hJ.2 c
        _ = isolateQuotientPatch Q h (D i) σ c :=
          (isolateQuotientPatch_on_support Q h (D i) σ hc).symm
    · have hJref : J i c = sosSpin h.1 c := by
        apply eq_sosSpin_of_not_mem_diffSupport
        have hnot : squareOfCube c ∉ quotientSupportLift Q (D i) := by
          simpa [quotientSupportLift] using hc
        rw [(hJ.1 i).2.2.2]
        exact hnot
      change J i c = isolateQuotientPatch Q h (D i) σ c
      rw [isolateQuotientPatch_outside_support Q h (D i) σ hc]
      exact hJref

/-- The `n × n` tilted torus is the generic quotient carrier with period subgroup
`nℤ × nℤ` and offset homomorphism taking the two positive period generators to `-Θ₁` and
`-Θ₂` (Definition 1.1 [`def:3dIsing`]).

* `n, Θ₁, Θ₂` are the torus periods and winding offsets.
* The first clause identifies the generic transverse period subgroup.
* The next two clauses give the physical lifts of the two generators, including their negative
 height offsets.
-/
theorem quotientOneStep_torusCarrierData (n Θ₁ Θ₂ : ℕ+) :
    (tiltedTorusQuotientCarrier n Θ₁ Θ₂).periods = tiltedTorusPeriodSubgroup n ∧
    quotientPhysicalPeriod (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      (tiltedTorusPeriodClass n (1, 0)) =
        (((n : ℕ) : ℤ), 0, -((Θ₁ : ℕ) : ℤ)) ∧
    quotientPhysicalPeriod (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      (tiltedTorusPeriodClass n (0, 1)) =
        (0, ((n : ℕ) : ℤ), -((Θ₂ : ℕ) : ℤ)) := by
  exact ⟨rfl, tiltedTorusQuotientCarrier_firstPeriod n Θ₁ Θ₂,
    tiltedTorusQuotientCarrier_secondPeriod n Θ₁ Θ₂⟩

/-- The insertion/deletion part of the quotient one-step argument on the tilted square
torus (the proof of Lemma 2.15 [`lem:quotient-one-step`]). This is the torus specialization: it does not
claim the source's quantification over every finite transverse quotient. -/
theorem quotientOneStep_torusInsertionDeletion {k : ℕ}
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (h : Square → ℤ)
    (hbase : sosSpin h ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (D : Fin k → Set Square)
    (hperiod : ∀ i, TorusPeriodicSupport n (D i))
    (hconnected : ∀ i, TorusConnectedSupport n (D i))
    (hsep : TorusPairwiseSeparatedSupports D) :
    (∀ I : Fin k → Cube → Bool,
      (∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i)) →
      IsTorusModification n Θ₁ Θ₂ M (combineTorusPatches h D I) h (⋃ i, D i)) ∧
    (∀ σ : Cube → Bool,
      IsTorusModification n Θ₁ Θ₂ M σ h (⋃ i, D i) →
      ∃! I : Fin k → Cube → Bool,
        (∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i)) ∧
          combineTorusPatches h D I = σ) := by
  exact polymerFactorization_torus_admissibility n Θ₁ Θ₂ M h hbase D
    hperiod hconnected hsep

/-- The simple support graph on quotient vertices. Quotient `*`-adjacency may identify distinct
covering edges, so this graph forgets edge multiplicity; the energy excess retains each
direction-labelled edge orbit separately. -/
def quotientSupportGraph (Q : FiniteTransverseQuotient) :
    SimpleGraph (TransverseQuotientSites Q) where
  Adj v w := v ≠ w ∧ quotientSqStarAdj Q v w
  symm := ⟨by
    intro v w h
    exact ⟨h.1.symm, quotientSqStarAdj_symm h.2⟩⟩
  loopless := ⟨by
    intro v h
    exact h.1 rfl⟩

private def quotientSquareStarOffsets : Finset Square :=
  (({(-1 : ℤ), 0, 1} : Finset ℤ).product
    ({(-1 : ℤ), 0, 1} : Finset ℤ)).erase (0, 0)

private theorem quotient_int_mem_starOffsets {z : ℤ} (hz : z.natAbs ≤ 1) :
    z ∈ ({(-1 : ℤ), 0, 1} : Finset ℤ) := by
  have hz' : z.natAbs ≤ (1 : ℤ).natAbs := by simpa using hz
  have hsquare : z ^ 2 ≤ 1 := by
    have h := (Int.natAbs_le_iff_sq_le).mp hz'
    simpa using h
  have hlo : -1 ≤ z := by nlinarith
  have hhi : z ≤ 1 := by nlinarith
  simp
  omega

/-- Every quotient `*`-neighbor is represented by one of the eight covering offsets. -/
private theorem quotientStarAdj_neighbor_mem (Q : FiniteTransverseQuotient)
    (v w : TransverseQuotientSites Q) (hne : v ≠ w)
    (hvw : quotientSqStarAdj Q v w) :
    ∃ d ∈ quotientSquareStarOffsets,
      QuotientAddGroup.mk (quotientSiteRepresentative Q v + d) = w := by
  classical
  rcases hvw with heq | ⟨x, y, hx, hy, hadj⟩
  · exact False.elim (hne heq)
  · rcases hadj with ⟨hneXY, hdist⟩
    let d : Square := y - x
    have hxbound : (x.1 - y.1).natAbs ≤ 1 := by
      calc
        _ ≤ max (x.1 - y.1).natAbs (x.2 - y.2).natAbs := le_max_left _ _
        _ = 1 := hdist
    have hybound : (x.2 - y.2).natAbs ≤ 1 := by
      calc
        _ ≤ max (x.1 - y.1).natAbs (x.2 - y.2).natAbs := le_max_right _ _
        _ = 1 := hdist
    have hdx : d.1 ∈ ({(-1 : ℤ), 0, 1} : Finset ℤ) := by
      apply quotient_int_mem_starOffsets
      dsimp [d]
      rw [show y.1 - x.1 = -(x.1 - y.1) by omega, Int.natAbs_neg]
      exact hxbound
    have hdy : d.2 ∈ ({(-1 : ℤ), 0, 1} : Finset ℤ) := by
      apply quotient_int_mem_starOffsets
      dsimp [d]
      rw [show y.2 - x.2 = -(x.2 - y.2) by omega, Int.natAbs_neg]
      exact hybound
    have hdne : d ≠ (0, 0) := by
      intro hd
      apply hneXY
      apply Prod.ext
      · have hh := congrArg Prod.fst hd
        dsimp [d] at hh
        omega
      · have hh := congrArg Prod.snd hd
        dsimp [d] at hh
        omega
    have hdoff : d ∈ quotientSquareStarOffsets := by
      simp [quotientSquareStarOffsets, Finset.mem_erase, Finset.mem_product,
        hdx, hdy, hdne]
    have hrepX : QuotientAddGroup.mk x =
        QuotientAddGroup.mk (quotientSiteRepresentative Q v) :=
      hx.trans (quotientSiteRepresentative_spec Q v).symm
    have hxd : x + d = y := by
      apply Prod.ext <;> dsimp [d] <;> omega
    have hclass : QuotientAddGroup.mk (quotientSiteRepresentative Q v + d) = w := by
      calc
        _ = QuotientAddGroup.mk (quotientSiteRepresentative Q v) +
            QuotientAddGroup.mk d := by rw [QuotientAddGroup.mk_add]
        _ = QuotientAddGroup.mk x + QuotientAddGroup.mk d :=
          congrArg (fun a => a + QuotientAddGroup.mk d) hrepX.symm
        _ = QuotientAddGroup.mk (x + d) := by rw [QuotientAddGroup.mk_add]
        _ = QuotientAddGroup.mk y := by rw [hxd]
        _ = w := hy
    exact ⟨d, hdoff, hclass⟩

private noncomputable instance quotientSupportGraphLocallyFinite
    (Q : FiniteTransverseQuotient) : (quotientSupportGraph Q).LocallyFinite := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  intro v
  let hfinite : ((quotientSupportGraph Q).neighborSet v).Finite := Set.toFinite _
  letI : Finite (↥((quotientSupportGraph Q).neighborSet v)) := hfinite.to_subtype
  exact Fintype.ofFinite _

private noncomputable instance quotientSupportGraphNeighborFintype
    (Q : FiniteTransverseQuotient) (v : TransverseQuotientSites Q) :
    Fintype ((quotientSupportGraph Q).neighborSet v) := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  let hfinite : ((quotientSupportGraph Q).neighborSet v).Finite := Set.toFinite _
  letI : Finite (↥((quotientSupportGraph Q).neighborSet v)) := hfinite.to_subtype
  exact Fintype.ofFinite _

/-- The quotient support graph has at most eight neighbors, independently of its period lattice. -/
theorem quotientSupportGraph_neighborCount_le_eight (Q : FiniteTransverseQuotient)
    (v : TransverseQuotientSites Q) :
    ((quotientSupportGraph Q).neighborSet v : Set (TransverseQuotientSites Q)).ncard ≤ 8 := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : (quotientSupportGraph Q).LocallyFinite := quotientSupportGraphLocallyFinite Q
  let neighbors : Finset (TransverseQuotientSites Q) :=
    quotientSquareStarOffsets.image fun d =>
      QuotientAddGroup.mk (quotientSiteRepresentative Q v + d)
  have hsub : (quotientSupportGraph Q).neighborSet v ⊆
      (neighbors : Set (TransverseQuotientSites Q)) := by
    intro w hw
    rcases quotientStarAdj_neighbor_mem Q v w hw.1 hw.2 with ⟨d, hd, hdw⟩
    exact Finset.mem_image.mpr ⟨d, hd, hdw⟩
  have hcard := Set.ncard_le_ncard hsub neighbors.finite_toSet
  calc
    ((quotientSupportGraph Q).neighborSet v : Set (TransverseQuotientSites Q)).ncard ≤
        (neighbors : Set (TransverseQuotientSites Q)).ncard := hcard
    _ = neighbors.card := by rw [Set.ncard_coe_finset]
    _ ≤ quotientSquareStarOffsets.card := Finset.card_image_le
    _ = 8 := by norm_num [quotientSquareStarOffsets]

/-- Nonempty connected quotient supports of size `m` meeting a finite root set `W`.
The quotient support-count clause of `lem:quotient-one-step` uses reference-dot vertices in `W`
as roots (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
def quotientAllowedDefectSupports (Q : FiniteTransverseQuotient)
    (W : Finset (TransverseQuotientSites Q)) (m : ℕ) : Set (Finset (TransverseQuotientSites Q)) :=
  {D | D.card = m ∧ D.Nonempty ∧
    ((quotientSupportGraph Q).induce (D : Set (TransverseQuotientSites Q))).Connected ∧
    ∀ v ∈ D, v ∈ W}

/-- The quotient rooted support count in the `64^m` form used by the positive-budget estimate.
Direction labels remain in the carrier, while the simple support graph has degree at most eight
(the proof of Lemma 2.15 [`lem:quotient-one-step`]).

* `Q` is any finite-index transverse quotient with prescribed height offsets.
* `W` is the finite set of quotient reference-dot roots.
* `m` is the support size.
* The conclusion is at most `|W| 64^m` nonempty connected quotient supports meeting `W`.
-/
theorem quotientSupportCount (Q : FiniteTransverseQuotient)
    (W : Finset (TransverseQuotientSites Q)) (m : ℕ) :
    (quotientAllowedDefectSupports Q W m).ncard ≤ W.card * 64 ^ m := by
  classical
  let G := quotientSupportGraph Q
  letI : (G).LocallyFinite := quotientSupportGraphLocallyFinite Q
  have hsub : quotientAllowedDefectSupports Q W m ⊆
      TiltedIsing.Impl.Combinatorics.connectedVertexSetsMeetingRoots G W m := by
    intro D hD
    rcases hD with ⟨hcard, hne, hconn, hroot⟩
    rcases hne with ⟨v, hv⟩
    exact ⟨hcard, hconn, v, hroot v hv, hv⟩
  have hfinite :=
    TiltedIsing.Impl.Combinatorics.connectedVertexSetsMeetingRoots_finite G W m
  have hncard := Set.ncard_le_ncard hsub hfinite
  have hdegree : ∀ v : TransverseQuotientSites Q, G.degree v ≤ 8 := by
    intro v
    letI : Fintype (G.neighborSet v) := quotientSupportGraphNeighborFintype Q v
    have hcount := quotientSupportGraph_neighborCount_le_eight Q v
    calc
      G.degree v = Fintype.card (G.neighborSet v) :=
        (SimpleGraph.card_neighborSet_eq_degree (G := G) v).symm
      _ = (G.neighborSet v : Set (TransverseQuotientSites Q)).ncard := by simp
      _ ≤ 8 := hcount
  have hrootBound :=
    TiltedIsing.Impl.Combinatorics.connectedSetCountOnRoots G 8
      hdegree W m
  have hpower : 8 ^ (2 * (m - 1)) ≤ 64 ^ m := by
    have heq : 8 ^ (2 * (m - 1)) = 64 ^ (m - 1) := by
      rw [show 64 = 8 ^ 2 by norm_num, ← pow_mul]
    rw [heq]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le m 1)
  calc
    (quotientAllowedDefectSupports Q W m).ncard ≤
        (TiltedIsing.Impl.Combinatorics.connectedVertexSetsMeetingRoots G W m).ncard :=
      hncard
    _ ≤ W.card * 8 ^ (2 * (m - 1)) := hrootBound
    _ ≤ W.card * 64 ^ m := Nat.mul_le_mul_left W.card hpower

end TiltedIsing.Impl.Tetris

end
