-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.PolymerDeletion
public import TiltedIsing.Impl.Tetris.Sorting

@[expose] public section

namespace TiltedIsing.Impl.Tetris

private theorem patch_column_outside {h : Square → ℤ} {D : Finset Square}
    {I : Cube → Bool} (hI : IsPlaneModification I h D) {x : Square} (hx : x ∉ D) :
    column I x = column (sosSpin h) x := by
  have hn : x ∉ PlaneDiffSupport I h := by rw [hI.2]; exact hx
  exact Classical.not_not.mp hn

private theorem combined_column {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Finset Square) (I : Fin k → Cube → Bool)
    (hsep : PairwiseSeparatedSupports D) {x : Square} {i : Fin k} (hx : x ∈ D i) :
    column (combinePatches h D I) x = column (I i) x := by
  classical
  funext z
  change combinePatches h D I (x.1, x.2, z) = I i (x.1, x.2, z)
  unfold combinePatches
  have he : ∃ j, squareOfCube (x.1, x.2, z) ∈ D j := ⟨i, hx⟩
  rw [dif_pos he]
  have hi : Classical.choose he = i := by
    by_contra hn
    exact hsep _ i hn _ (Classical.choose_spec he) _ hx (Or.inl rfl)
  rw [hi]

private theorem combined_column_outside {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Finset Square) (I : Fin k → Cube → Bool) {x : Square}
    (hx : ∀ i, x ∉ D i) : column (combinePatches h D I) x = column (sosSpin h) x := by
  classical
  funext z
  unfold column fiber setCubeCoord combinePatches
  simp [squareOfCube, show ¬ ∃ i, x ∈ D i from not_exists.mpr hx]

private theorem sqStarAdj_symm {x y : Square} (hxy : SqStarAdj x y) : SqStarAdj y x := by
  rcases hxy with ⟨hne, hd⟩
  refine ⟨Ne.symm hne, ?_⟩
  rw [show y.1 - x.1 = -(x.1 - y.1) by omega,
    show y.2 - x.2 = -(x.2 - y.2) by omega, Int.natAbs_neg, Int.natAbs_neg]
  exact hd

/-- A functional depending on two neighboring columns has additive difference under
independent patch insertion. This is the locality argument for changed bonds in
the proof of Lemma 2.11 [`lem:polymer-factorization`]. -/
theorem polymerFactorization_columnPair_additive {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Finset Square) (I : Fin k → Cube → Bool)
    (hsep : PairwiseSeparatedSupports D)
    (hpatch : ∀ i, IsPlaneModification (I i) h (D i))
    (x y : Square) (hxy : x = y ∨ SqStarAdj x y)
    (F : (ℤ → Bool) → (ℤ → Bool) → ℤ) :
    F (column (combinePatches h D I) x) (column (combinePatches h D I) y) -
        F (column (sosSpin h) x) (column (sosSpin h) y) =
      ∑ i, (F (column (I i) x) (column (I i) y) -
        F (column (sosSpin h) x) (column (sosSpin h) y)) := by
  classical
  have hrev : y = x ∨ SqStarAdj y x := hxy.elim (fun h => Or.inl h.symm)
    (fun h => Or.inr (sqStarAdj_symm h))
  by_cases he : ∃ i, x ∈ D i ∨ y ∈ D i
  · obtain ⟨i, hi⟩ := he
    have hother (j : Fin k) (hji : j ≠ i) : x ∉ D j ∧ y ∉ D j := by
      rcases hi with hx | hy
      · refine ⟨fun hj => hsep i j (Ne.symm hji) x hx x hj (Or.inl rfl),
          fun hj => hsep i j (Ne.symm hji) x hx y hj hxy⟩
      · refine ⟨fun hj => hsep i j (Ne.symm hji) y hy x hj hrev,
          fun hj => hsep i j (Ne.symm hji) y hy y hj (Or.inl rfl)⟩
    have hcol (z : Square) (hz : z = x ∨ z = y) :
        column (combinePatches h D I) z = column (I i) z := by
      by_cases hzi : z ∈ D i
      · exact combined_column h D I hsep hzi
      · rw [patch_column_outside (hpatch i) hzi]
        apply combined_column_outside
        intro j
        by_cases hji : j = i
        · simpa [hji] using hzi
        · rcases hz with rfl | rfl
          · exact (hother j hji).1
          · exact (hother j hji).2
    rw [hcol x (Or.inl rfl), hcol y (Or.inr rfl)]
    symm
    apply Finset.sum_eq_single i
    · intro j _ hji
      rw [patch_column_outside (hpatch j) (hother j hji).1,
        patch_column_outside (hpatch j) (hother j hji).2, sub_self]
    · simp
  · have hx (i : Fin k) : x ∉ D i := fun hi => he ⟨i, Or.inl hi⟩
    have hy (i : Fin k) : y ∉ D i := fun hi => he ⟨i, Or.inr hi⟩
    rw [combined_column_outside h D I hx, combined_column_outside h D I hy, sub_self]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [patch_column_outside (hpatch i) (hx i), patch_column_outside (hpatch i) (hy i),
      sub_self]

private theorem incident_edge_star {S : Set Square} {hS : S.Finite}
    {e : Square × Square} (he : e ∈ incidentDirectedEdges S hS) : SqStarAdj e.1 e.2 := by
  have hneighbor {x y : Square} (hy : y ∈ squareNeighbors x) : SqStarAdj x y := by
    simp only [squareNeighbors, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp [SqStarAdj, Prod.ext_iff] <;> omega
  simp only [incidentDirectedEdges, Finset.mem_biUnion] at he
  obtain ⟨x, _, he⟩ := he
  simp only [directedEdgesAt, Finset.mem_union, Finset.mem_image] at he
  rcases he with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · exact hneighbor hy
  · exact sqStarAdj_symm (hneighbor hy)

/-- Excess energies add on every finite plane region, with its incident bonds counted once,
under independent insertion (Lemma 2.11 [`lem:polymer-factorization`]; the proof of Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem polymerFactorization_plane_energy {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Finset Square) (I : Fin k → Cube → Bool)
    (hconnected : ∀ i, SqStarConnected (D i : Set Square))
    (hsep : PairwiseSeparatedSupports D)
    (hpatch : ∀ i, IsPlaneModification (I i) h (D i))
    (S : Set Square) (hS : S.Finite) :
    (interfaceEnergyOn (combinePatches h D I) S hS
        (polymerFactorization_plane_insertion h D I hconnected hsep hpatch).1.1.1 : ℤ) -
        interfaceEnergyOn (sosSpin h) S hS (sosSpin_hasVerticalEnds h) =
      ∑ i, ((interfaceEnergyOn (I i) S hS (hpatch i).1.1.1 : ℤ) -
        interfaceEnergyOn (sosSpin h) S hS (sosSpin_hasVerticalEnds h)) := by
  classical
  have hd (x : Square) :
      (dots (combinePatches h D I) x : ℤ) - dots (sosSpin h) x =
        ∑ i, ((dots (I i) x : ℤ) - dots (sosSpin h) x) := by
    exact polymerFactorization_columnPair_additive h D I hsep hpatch x x (Or.inl rfl)
      (fun ω _ => ({z : ℤ | ω z ≠ ω (z + 1)}.ncard : ℤ))
  have ha (e : Square × Square) (he : e ∈ incidentDirectedEdges S hS) :
      (arrows (combinePatches h D I) e.1 e.2 : ℤ) - arrows (sosSpin h) e.1 e.2 =
        ∑ i, ((arrows (I i) e.1 e.2 : ℤ) - arrows (sosSpin h) e.1 e.2) := by
    exact polymerFactorization_columnPair_additive h D I hsep hpatch e.1 e.2
      (Or.inr (incident_edge_star he))
      (fun ω ν => ({z : ℤ | ω z = false ∧ ν z = true}.ncard : ℤ))
  have hds : (dotsOn (combinePatches h D I) S hS : ℤ) - dotsOn (sosSpin h) S hS =
      ∑ i, ((dotsOn (I i) S hS : ℤ) - dotsOn (sosSpin h) S hS) := by
    simp only [dotsOn, Nat.cast_sum, ← Finset.sum_sub_distrib]
    simp_rw [hd]
    exact Finset.sum_comm
  have has : (arrowsOn (combinePatches h D I) S hS : ℤ) - arrowsOn (sosSpin h) S hS =
      ∑ i, ((arrowsOn (I i) S hS : ℤ) - arrowsOn (sosSpin h) S hS) := by
    simp only [arrowsOn, Nat.cast_sum, ← Finset.sum_sub_distrib]
    calc
      _ = ∑ e ∈ incidentDirectedEdges S hS,
          ∑ i, ((arrows (I i) e.1 e.2 : ℤ) - arrows (sosSpin h) e.1 e.2) := by
        apply Finset.sum_congr rfl
        intro e he
        exact ha e he
      _ = _ := Finset.sum_comm
  simp_rw [energy_eq_dots_add_arrows, Nat.cast_add]
  simp_rw [show ∀ a b c d : ℤ, a + b - (c + d) = (a - c) + (b - d) from
    fun a b c d => by ring]
  rw [hds, has, Finset.sum_add_distrib]

/-- Independent insertion retains any additional coordinate monotonicity required of the
later SOS/HMSOS input classes (Lemma 2.11 [`lem:polymer-factorization`]; the proof of Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem polymerFactorization_plane_antitone_insertion {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Finset Square) (I : Fin k → Cube → Bool)
    (hsep : PairwiseSeparatedSupports D)
    (hpatch : ∀ i, IsPlaneModification (I i) h (D i)) (j : Fin 3)
    (hbase : AntitoneIn j (sosSpin h)) (hmono : ∀ i, AntitoneIn j (I i)) :
    AntitoneIn j (combinePatches h D I) := by
  classical
  intro c
  let d := stepCube c j
  let x := squareOfCube c
  let y := squareOfCube d
  have hxy : x = y ∨ SqStarAdj x y := by
    dsimp [x, y, d]
    fin_cases j <;> simp [stepCube, setCubeCoord, cubeCoord, squareOfCube, SqStarAdj,
      Prod.ext_iff]
  let F : (ℤ → Bool) → (ℤ → Bool) → ℤ :=
    fun ω ν => if ν d.2.2 ≤ ω c.2.2 then 0 else 1
  have hb : F (column (sosSpin h) x) (column (sosSpin h) y) = 0 := by
    have hh := hbase c
    change (if sosSpin h (stepCube c j) ≤ sosSpin h c then (0 : ℤ) else 1) = 0
    simp [hh]
  have hi (i : Fin k) : F (column (I i) x) (column (I i) y) = 0 := by
    have hh := hmono i c
    change (if I i (stepCube c j) ≤ I i c then (0 : ℤ) else 1) = 0
    simp [hh]
  have heq := polymerFactorization_columnPair_additive h D I hsep hpatch x y hxy F
  rw [hb] at heq
  simp only [hi, sub_self, Finset.sum_const_zero, sub_zero] at heq
  change (if combinePatches h D I (stepCube c j) ≤ combinePatches h D I c
    then (0 : ℤ) else 1) = 0 at heq
  split_ifs at heq with hc
  · exact hc
  · norm_num at heq

/-- Independent deletion retains additional coordinate monotonicities of the input
(Lemma 2.11 [`lem:polymer-factorization`]; the proof of Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem polymerFactorization_plane_antitone_deletion {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Finset Square) (σ : Cube → Bool)
    (hsep : PairwiseSeparatedSupports D)
    (hsupport : PlaneDiffSupport σ h = ⋃ i, (D i : Set Square))
    (j : Fin 3) (hbase : AntitoneIn j (sosSpin h)) (hmono : AntitoneIn j σ)
    (i : Fin k) : AntitoneIn j (isolatePatch h (D i) σ) := by
  classical
  intro c
  have hxy : squareOfCube c = squareOfCube (stepCube c j) ∨
      SqStarAdj (squareOfCube c) (squareOfCube (stepCube c j)) := by
    fin_cases j <;> simp [stepCube, setCubeCoord, cubeCoord, squareOfCube, SqStarAdj,
      Prod.ext_iff]
  have hout {a b : Square} (hab : a = b ∨ SqStarAdj a b)
      (ha : a ∈ D i) (hb : b ∉ D i) : b ∉ PlaneDiffSupport σ h := by
    rw [hsupport]
    intro hm
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hm
    by_cases hil : i = l
    · subst l
      exact hb hl
    · exact hsep i l hil a ha b hl hab
  by_cases hc : squareOfCube c ∈ D i <;>
    by_cases hd : squareOfCube (stepCube c j) ∈ D i
  · simpa [isolatePatch, hc, hd] using hmono c
  · have hdref := eq_sosSpin_of_not_mem_diffSupport (c := stepCube c j) (hout hxy hc hd)
    simpa [isolatePatch, hc, hd, ← hdref] using hmono c
  · have hrev := hxy.elim (fun h => Or.inl h.symm) (fun h => Or.inr (sqStarAdj_symm h))
    have hcref := eq_sosSpin_of_not_mem_diffSupport (c := c) (hout hrev hd hc)
    simpa [isolatePatch, hc, hd, ← hcref] using hmono c
  · simpa [isolatePatch, hc, hd] using hbase c

end TiltedIsing.Impl.Tetris

end
