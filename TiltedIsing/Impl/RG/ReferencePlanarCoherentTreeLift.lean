-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCellLift
import Mathlib.Tactic

/-! # A common continuum lift along the selected contraction tree -/

public section

namespace TiltedIsing.Impl.RG

section
variable {n : ℕ} (L : ℝ) [Fact (0 < L)] (root : Fin (n+1))
  (rank : Fin (n+1) → ℕ)
  (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1)) (hp : ∀ i, rank (p i) < rank i.val)
  (fwd : {i : Fin (n+1) // i ≠ root} → Bool)

local notation "Vertex" => Fin (n+1)
local notation "Child" => {i : Vertex // i ≠ root}
local notation "Torus" => ReferenceUVSquareTorus L

/-- Reconstruct the vertex translations from a rooted tree. The prescribed
offset `d` comes from the line's two incoming occurrences before translating
the vertices. For a forward line the child comes first, and for a backward
line the parent comes first. -/
noncomputable def referencePlanar_coherentTreeLift
    (rank : Vertex → ℕ) (p : Child → Vertex) (hp : ∀ i, rank (p i) < rank i.val)
    (fwd : Child → Bool) (y : Vertex → Torus) (d : Child → ℝ × ℝ) (i : Vertex) : ℝ × ℝ :=
  if hi : i = root then referenceUV_squareCellLift L (y root)
  else
    let j : Child := ⟨i, hi⟩
    let q := referenceUV_toSquareTorus L (d j)
    let a := referencePlanar_coherentTreeLift rank p hp fwd y d (p j)
    if fwd j then a + (referenceUV_squareCellLift L (y i + (q - y (p j))) - d j)
    else a + (d j - referenceUV_squareCellLift L (y (p j) + (q - y i)))
termination_by rank i
decreasing_by exact hp ⟨i, hi⟩

/-- The common translation is fixed by the lift of the root. -/
theorem referencePlanar_coherentTreeLift_root
    (y : Vertex → Torus) (d : Child → ℝ × ℝ) :
    referencePlanar_coherentTreeLift L root rank p hp fwd y d root =
      referenceUV_squareCellLift L (y root) := by
  rw [referencePlanar_coherentTreeLift, dite_eq_left rfl]

/-- For each selected line the actual oriented difference of the two lifted
occurrences is its central representative. All lines and all residual
entries can therefore use the same vertex translations. -/
theorem referencePlanar_coherentTreeLift_line
    (y : Vertex → Torus) (d : Child → ℝ × ℝ) (i : Child) :
    let Z := referencePlanar_coherentTreeLift L root rank p hp fwd y d
    let q := referenceUV_toSquareTorus L (d i)
    (if fwd i then Z i.val + (d i - Z (p i)) else Z (p i) + (d i - Z i.val)) =
      referenceUV_squareCellLift L
        (if fwd i then y i.val + (q - y (p i)) else y (p i) + (q - y i.val)) := by
  intro Z q
  have hi : Z i.val =
    if fwd i then Z (p i) + (referenceUV_squareCellLift L (y i.val + (q - y (p i))) - d i)
    else Z (p i) + (d i - referenceUV_squareCellLift L (y (p i) + (q - y i.val))) := by
    change referencePlanar_coherentTreeLift L root rank p hp fwd y d i.val = _
    rw [referencePlanar_coherentTreeLift, dite_eq_right i.property]
  split_ifs at hi ⊢ <;> rw [hi] <;> abel

/-- Coherent lifting changes only the period representatives of the
translations supplied by the torus integral. -/
theorem referencePlanar_coherentTreeLift_quotient
    (y : Vertex → Torus) (d : Child → ℝ × ℝ) (i : Vertex) :
    referenceUV_toSquareTorus L (referencePlanar_coherentTreeLift L root rank p hp fwd y d i) = y i := by
  let Z := referencePlanar_coherentTreeLift L root rank p hp fwd y d
  let Q := referenceUV_toSquareTorus L
  have hadd (u v : ℝ × ℝ) : Q (u+v) = Q u + Q v := rfl
  have hsub (u v : ℝ × ℝ) : Q (u-v) = Q u - Q v := rfl
  have hcell (v : Torus) : Q (referenceUV_squareCellLift L v) = v :=
    referenceUV_squareCellLift_quotient L v
  change Q (Z i) = y i
  induction i using (measure rank).wf.induction with
  | h i ih =>
    by_cases hi : i = root
    · subst i
      rw [show Z root = referenceUV_squareCellLift L (y root) from
        referencePlanar_coherentTreeLift_root L root rank p hp fwd y d]
      exact referenceUV_squareCellLift_quotient L _
    · let j : Child := ⟨i, hi⟩
      have hpj : Q (Z (p j)) = y (p j) := ih (p j) (hp j)
      have hl := referencePlanar_coherentTreeLift_line L root rank p hp fwd y d j
      by_cases hdir : fwd j = true
      · simp only [hdir, ite_true] at hl
        have he := congrArg Q hl
        rw [hadd, hsub, hpj, hcell] at he
        change Q (Z i) + (Q (d j) - y (p j)) = y i + (Q (d j) - y (p j)) at he
        exact add_right_cancel he
      · simp only [hdir, Bool.false_eq_true, ite_false] at hl
        have he := congrArg Q hl
        rw [hadd, hsub, hpj, hcell] at he
        change y (p j) + (Q (d j) - Q (Z i)) = y (p j) + (Q (d j) - y i) at he
        exact sub_right_injective (add_left_cancel he)

/-- The coherent vertex translations depend measurably on the torus
translations and all the incoming line offsets. -/
theorem referencePlanar_coherentTreeLift_measurable {X : Type*} [MeasurableSpace X]
    (y : Vertex → X → Torus) (hy : ∀ i, Measurable (y i))
    (d : Child → X → ℝ × ℝ) (hd : ∀ i, Measurable (d i)) (i : Vertex) :
    Measurable (fun x => referencePlanar_coherentTreeLift L root rank p hp fwd
      (fun i => y i x) (fun i => d i x) i) := by
  have hQ : Measurable (referenceUV_toSquareTorus L) :=
    (((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' L).comp continuous_snd)).measurable
  induction i using (measure rank).wf.induction with
  | h i ih =>
    by_cases hi : i = root
    · subst i
      simp only [referencePlanar_coherentTreeLift_root]
      exact (referenceUV_squareCellLift_measurable L).comp (hy root)
    · let j : Child := ⟨i, hi⟩
      have hpj := ih (p j) (hp j)
      have hq := hQ.comp (hd j)
      have hl := referenceUV_squareCellLift_measurable L
      by_cases hf : fwd j = true
      · have he := hpj.add ((hl.comp ((hy i).add (hq.sub (hy (p j))))).sub (hd j))
        convert he using 1
        funext x
        rw [referencePlanar_coherentTreeLift, dite_eq_right hi]
        simp only [j, hf, ite_true]
        rfl
      · have he := hpj.add ((hd j).sub (hl.comp ((hy (p j)).add (hq.sub (hy i)))))
        convert he using 1
        funext x
        rw [referencePlanar_coherentTreeLift, dite_eq_right hi]
        simp only [j, hf, Bool.false_eq_true, ite_false]
        rfl

end

end TiltedIsing.Impl.RG
