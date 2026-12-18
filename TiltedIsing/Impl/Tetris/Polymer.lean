-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.FirstExit
public import TiltedIsing.Impl.Tetris.PhaseTreePlane

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- Finite column support and vertical ends imply finite cube support. This supplies the
finite-perturbation carrier of the plane phase-tree theorem in the insertion and deletion
argument (the proof of Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem finiteSOSPerturbation_of_finite_column_support (σ : Cube → Bool)
    (h : Square → ℤ) (hends : HasVerticalEnds σ)
    (hfinite : (PlaneDiffSupport σ h).Finite) : FiniteSOSPerturbation σ h := by
  have hcolumn (x : Square) : {z : ℤ | σ (x.1, x.2, z) ≠ sosSpin h (x.1, x.2, z)}.Finite := by
    obtain ⟨⟨L, hL⟩, ⟨R, hR⟩⟩ := hends x
    apply (Set.finite_Icc (min L (h x)) (max R (h x))).subset
    intro z hz
    constructor
    · by_contra hn
      have hzL : z < L := (lt_of_not_ge hn).trans_le (min_le_left _ _)
      have hzh : z < h x := (lt_of_not_ge hn).trans_le (min_le_right _ _)
      exact hz (by simpa [column, fiber, setCubeCoord, sosSpin, hzh] using hL z hzL)
    · by_contra hn
      have hzR : R ≤ z := (le_max_left _ _).trans (le_of_lt (lt_of_not_ge hn))
      have hzh : h x ≤ z := (le_max_right _ _).trans (le_of_lt (lt_of_not_ge hn))
      exact hz (by simpa [column, fiber, setCubeCoord, sosSpin, not_lt.mpr hzh] using hR z hzR)
  have hf := hfinite.biUnion (fun x _ =>
    (hcolumn x).image (fun z => (x.1, x.2, z)))
  apply hf.subset
  intro c hc
  have hx : squareOfCube c ∈ PlaneDiffSupport σ h := by
    intro heq
    exact hc (by simpa [column, fiber, setCubeCoord, squareOfCube]
      using congrFun heq c.2.2)
  exact Set.mem_biUnion hx (Set.mem_image_of_mem _ hc)

private theorem combinePatches_eq_on_support {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Finset Square) (I : Fin k → Cube → Bool)
    (hsep : PairwiseSeparatedSupports D) {i : Fin k} {c : Cube}
    (hc : squareOfCube c ∈ D i) : combinePatches h D I c = I i c := by
  classical
  unfold combinePatches
  by_cases he : ∃ j, squareOfCube c ∈ D j
  · simp only [dif_pos he]
    have hj : squareOfCube c ∈ D (Classical.choose he) := Classical.choose_spec he
    have hi : Classical.choose he = i := by
      by_contra hne
      exact hsep (Classical.choose he) i hne (squareOfCube c) hj
        (squareOfCube c) hc (Or.inl rfl)
    rw [hi]
  · exact False.elim (he ⟨i, hc⟩)

private theorem combinePatches_eq_reference_outside {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Finset Square) (I : Fin k → Cube → Bool) {c : Cube}
    (hc : ∀ i, squareOfCube c ∉ D i) : combinePatches h D I c = sosSpin h c := by
  classical
  unfold combinePatches
  have hn : ¬ ∃ i, squareOfCube c ∈ D i := by
    rintro ⟨i, hi⟩
    exact hc i hi
  simp [hn]

/-- The combined patch has exactly the union of its isolated defect supports
(Lemma 2.11 [`lem:polymer-factorization`]). This is the support clause of independent insertion. -/
theorem polymerFactorization_plane_support {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Finset Square) (I : Fin k → Cube → Bool)
    (hsep : PairwiseSeparatedSupports D)
    (hpatch : ∀ i, IsPlaneModification (I i) h (D i)) :
    PlaneDiffSupport (combinePatches h D I) h = ⋃ i, (D i : Set Square) := by
  classical
  ext x
  constructor
  · intro hx
    by_contra hout
    have hall : ∀ i, x ∉ D i := by
      intro i hi
      exact hout (Set.mem_iUnion.mpr ⟨i, hi⟩)
    have hcol : column (combinePatches h D I) x = column (sosSpin h) x := by
      funext z
      exact combinePatches_eq_reference_outside h D I
        (c := (x.1, x.2, z)) (by
          intro i
          simpa [squareOfCube] using hall i)
    exact hx hcol
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    have hcol : column (combinePatches h D I) x = column (I i) x := by
      funext z
      exact combinePatches_eq_on_support h D I hsep (c := (x.1, x.2, z)) hi
    change column (combinePatches h D I) x ≠ column (sosSpin h) x
    rw [hcol]
    have hx' : x ∈ PlaneDiffSupport (I i) h := by
      rw [(hpatch i).2]
      exact hi
    exact hx'

/-- Independent insertion on the plane preserves admissibility, the prescribed charges,
and the exact union support (Lemma 2.11 [`lem:polymer-factorization`]; the proof of Lemma 2.11 [`lem:polymer-factorization`]).
The energy clause is separate. -/
theorem polymerFactorization_plane_insertion {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Finset Square) (I : Fin k → Cube → Bool)
    (hconnected : ∀ i, SqStarConnected (D i : Set Square))
    (hsep : PairwiseSeparatedSupports D)
    (hpatch : ∀ i, IsPlaneModification (I i) h (D i)) :
    IsAdmissiblePreimage (combinePatches h D I) h ∧
      PlaneDiffSupport (combinePatches h D I) h = ⋃ i, (D i : Set Square) := by
  have hsupport := polymerFactorization_plane_support h D I hsep hpatch
  have hnb := (polymerFactorization_noBubbleFirstExit h D I hconnected hsep hpatch).2
  have hf : (PlaneDiffSupport (combinePatches h D I) h).Finite := by
    rw [hsupport]
    exact Set.finite_iUnion (fun i => (D i).finite_toSet)
  have hpert := finiteSOSPerturbation_of_finite_column_support _ h hnb.1 hf
  refine ⟨⟨((phaseTree_plane_case h _ hpert).2.2.2.2 hnb).2.1, ?_⟩, hsupport⟩
  intro x
  classical
  by_cases hx : ∃ i, x ∈ D i
  · obtain ⟨i, hi⟩ := hx
    have hcol : fiber 2 (combinePatches h D I) (x.1, x.2, 0) =
        fiber 2 (I i) (x.1, x.2, 0) := by
      funext z
      exact combinePatches_eq_on_support h D I hsep (c := (x.1, x.2, z)) hi
    rw [hcol]
    exact (hpatch i).1.2 x
  · have hcol : fiber 2 (combinePatches h D I) (x.1, x.2, 0) =
        fun z => decide (z < h x) := by
      funext z
      exact combinePatches_eq_reference_outside h D I (c := (x.1, x.2, z))
        (fun i hi => hx ⟨i, hi⟩)
    rw [hcol]
    exact charge_graphColumn (h x)

private theorem combineTorusPatches_eq_on_support {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Set Square) (I : Fin k → Cube → Bool)
    (hsep : TorusPairwiseSeparatedSupports D) {i : Fin k} {c : Cube}
    (hc : D i (squareOfCube c)) : combineTorusPatches h D I c = I i c := by
  classical
  unfold combineTorusPatches
  by_cases he : ∃ j, D j (squareOfCube c)
  · simp only [dif_pos he]
    have hj : D (Classical.choose he) (squareOfCube c) := Classical.choose_spec he
    have hi : Classical.choose he = i := by
      by_contra hne
      exact hsep (Classical.choose he) i hne (squareOfCube c) hj
        (squareOfCube c) hc (Or.inl rfl)
    rw [hi]
  · exact False.elim (he ⟨i, hc⟩)

private theorem combineTorusPatches_eq_reference_outside {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Set Square) (I : Fin k → Cube → Bool) {c : Cube}
    (hc : ∀ i, ¬ D i (squareOfCube c)) :
    combineTorusPatches h D I c = sosSpin h c := by
  classical
  unfold combineTorusPatches
  have hn : ¬ ∃ i, D i (squareOfCube c) := by
    rintro ⟨i, hi⟩
    exact hc i hi
  simp [hn]

/-- The combined periodic patch has exactly the union of its isolated defect supports
(Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem polymerFactorization_torus_support {k : ℕ} (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (h : Square → ℤ)
    (D : Fin k → Set Square) (I : Fin k → Cube → Bool)
    (hsep : TorusPairwiseSeparatedSupports D)
    (hpatch : ∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i)) :
    PlaneDiffSupport (combineTorusPatches h D I) h = ⋃ i, D i := by
  classical
  ext x
  constructor
  · intro hx
    by_contra hout
    have hall : ∀ i, ¬ D i x := by
      intro i hi
      exact hout (Set.mem_iUnion.mpr ⟨i, hi⟩)
    have hcol : column (combineTorusPatches h D I) x = column (sosSpin h) x := by
      funext z
      exact combineTorusPatches_eq_reference_outside h D I
        (c := (x.1, x.2, z)) (by intro i; simpa [squareOfCube] using hall i)
    exact hx hcol
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    have hcol : column (combineTorusPatches h D I) x = column (I i) x := by
      funext z
      exact combineTorusPatches_eq_on_support h D I hsep
        (c := (x.1, x.2, z)) hi
    change column (combineTorusPatches h D I) x ≠ column (sosSpin h) x
    rw [hcol]
    have hI : x ∈ PlaneDiffSupport (I i) h := by
      rw [(hpatch i).2.2.2]
      exact hi
    exact hI

private theorem combineTorusPatches_mem_tiltedConfigs {k : ℕ} (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (h : Square → ℤ) (hbase : sosSpin h ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (D : Fin k → Set Square) (I : Fin k → Cube → Bool)
    (hperiod : ∀ i, TorusPeriodicSupport n (D i))
    (hsep : TorusPairwiseSeparatedSupports D)
    (hpatch : ∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i)) :
    combineTorusPatches h D I ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  classical
  have hb := hbase
  simp only [TiltedIsing.tiltedConfigs, Set.mem_setOf_eq] at hb
  rcases hb with ⟨hbper, hbbottom, hbtop⟩
  have hiper : ∀ i c,
      I i (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = I i c ∧
      I i (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = I i c := by
    intro i c
    have hi := (hpatch i).1
    simp only [TiltedIsing.tiltedConfigs, Set.mem_setOf_eq] at hi
    exact hi.1 c
  have hfirst : ∀ c,
      combineTorusPatches h D I
        (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) =
        combineTorusPatches h D I c := by
    intro c
    let c' : Cube :=
      (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ))
    have hD (i : Fin k) :
        D i (squareOfCube c') ↔ D i (squareOfCube c) := by
      simpa [c', squareOfCube] using (hperiod i).1 (squareOfCube c)
    by_cases he : ∃ i, D i (squareOfCube c)
    · obtain ⟨i, hi⟩ := he
      have hi' : D i (squareOfCube c') := (hD i).2 hi
      rw [combineTorusPatches_eq_on_support h D I hsep hi',
        combineTorusPatches_eq_on_support h D I hsep hi]
      exact (hiper i c).1
    · have he' : ∀ i, ¬ D i (squareOfCube c') := by
        intro i hi
        exact he ⟨i, (hD i).1 hi⟩
      rw [combineTorusPatches_eq_reference_outside h D I (c := c') he',
        combineTorusPatches_eq_reference_outside h D I (c := c) (by simpa using he)]
      exact (hbper c).1
  have hsecond : ∀ c,
      combineTorusPatches h D I
        (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) =
        combineTorusPatches h D I c := by
    intro c
    let c' : Cube :=
      (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ))
    have hD (i : Fin k) :
        D i (squareOfCube c') ↔ D i (squareOfCube c) := by
      simpa [c', squareOfCube] using (hperiod i).2 (squareOfCube c)
    by_cases he : ∃ i, D i (squareOfCube c)
    · obtain ⟨i, hi⟩ := he
      have hi' : D i (squareOfCube c') := (hD i).2 hi
      rw [combineTorusPatches_eq_on_support h D I hsep hi',
        combineTorusPatches_eq_on_support h D I hsep hi]
      exact (hiper i c).2
    · have he' : ∀ i, ¬ D i (squareOfCube c') := by
        intro i hi
        exact he ⟨i, (hD i).1 hi⟩
      rw [combineTorusPatches_eq_reference_outside h D I (c := c') he',
        combineTorusPatches_eq_reference_outside h D I (c := c) (by simpa using he)]
      exact (hbper c).2
  have hbottom : ∀ c, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c →
      combineTorusPatches h D I c = true := by
    intro c hc
    by_cases he : ∃ i, D i (squareOfCube c)
    · obtain ⟨i, hi⟩ := he
      rw [combineTorusPatches_eq_on_support h D I hsep hi]
      have hcfg := (hpatch i).1
      simp only [TiltedIsing.tiltedConfigs, Set.mem_setOf_eq] at hcfg
      exact hcfg.2.1 c hc
    · rw [combineTorusPatches_eq_reference_outside h D I (c := c) (by simpa using he)]
      exact hbbottom c hc
  have htop : ∀ c, TiltedIsing.InTopSlab n Θ₁ Θ₂ M c →
      combineTorusPatches h D I c = false := by
    intro c hc
    by_cases he : ∃ i, D i (squareOfCube c)
    · obtain ⟨i, hi⟩ := he
      rw [combineTorusPatches_eq_on_support h D I hsep hi]
      have hcfg := (hpatch i).1
      simp only [TiltedIsing.tiltedConfigs, Set.mem_setOf_eq] at hcfg
      exact hcfg.2.2 c hc
    · rw [combineTorusPatches_eq_reference_outside h D I (c := c) (by simpa using he)]
      exact hbtop c hc
  change
    (∀ c, combineTorusPatches h D I
      (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) =
        combineTorusPatches h D I c ∧
      combineTorusPatches h D I
        (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) =
          combineTorusPatches h D I c) ∧
      (∀ c, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c →
        combineTorusPatches h D I c = true) ∧
      ∀ c, TiltedIsing.InTopSlab n Θ₁ Θ₂ M c →
        combineTorusPatches h D I c = false
  exact ⟨fun c => ⟨hfirst c, hsecond c⟩, hbottom, htop⟩


/-- Independent insertion on the torus preserves period/slab admissibility, no-bubble,
charges and the exact lifted support, including a support equal to the whole torus
(the proof of Lemma 2.11 [`lem:polymer-factorization`]). The energy and deletion clauses are separate. -/
theorem polymerFactorization_torus_insertion {k : ℕ} (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (h : Square → ℤ)
    (hbase : sosSpin h ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (D : Fin k → Set Square) (I : Fin k → Cube → Bool)
    (hperiod : ∀ i, TorusPeriodicSupport n (D i))
    (hconnected : ∀ i, TorusConnectedSupport n (D i))
    (hsep : TorusPairwiseSeparatedSupports D)
    (hpatch : ∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i)) :
    IsTorusModification n Θ₁ Θ₂ M (combineTorusPatches h D I) h (⋃ i, D i) := by
  refine ⟨combineTorusPatches_mem_tiltedConfigs n Θ₁ Θ₂ M h hbase D I hperiod hsep hpatch,
    (polymerFactorization_noBubbleFirstExit_torus n Θ₁ Θ₂ M h hbase D I
      hperiod hconnected hsep hpatch).2, ?_,
    polymerFactorization_torus_support n Θ₁ Θ₂ M h D I hsep hpatch⟩
  intro x
  classical
  by_cases hx : ∃ i, x ∈ D i
  · obtain ⟨i, hi⟩ := hx
    have hcol : fiber 2 (combineTorusPatches h D I) (x.1, x.2, 0) =
        fiber 2 (I i) (x.1, x.2, 0) := by
      funext z
      exact combineTorusPatches_eq_on_support h D I hsep (c := (x.1, x.2, z)) hi
    rw [hcol]
    exact (hpatch i).2.2.1 x
  · have hcol : fiber 2 (combineTorusPatches h D I) (x.1, x.2, 0) =
        fun z => decide (z < h x) := by
      funext z
      exact combineTorusPatches_eq_reference_outside h D I (c := (x.1, x.2, z))
        (fun i hi => hx ⟨i, hi⟩)
    rw [hcol]
    exact charge_graphColumn (h x)

end TiltedIsing.Impl.Tetris

end
