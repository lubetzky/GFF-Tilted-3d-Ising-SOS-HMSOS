-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarCoherentTreeLift
public import TiltedIsing.Impl.RG.ReferencePlanarCentralTreeChart
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # The common real placement from the selected line differences -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG MeasureTheory

section
variable {n : ℕ} (root : Fin (n + 1)) (rank : Fin (n + 1) → ℕ)
  (p : {i : Fin (n + 1) // i ≠ root} → Fin (n + 1))
  (hp : ∀ i, rank (p i) < rank i.val)
  (fwd : {i : Fin (n + 1) // i ≠ root} → Bool)

local notation "Vertex" => Fin (n + 1)
local notation "Child" => {i : Vertex // i ≠ root}

/-- Recover the anchored vertex positions from the oriented differences
of the chosen lines and their occurrence offsets. The same real placement
can be used on the plane and on the lifted central torus cell. -/
noncomputable def continuumTreeTranslation
    (rank : Vertex → ℕ) (p : Child → Vertex) (hp : ∀ i, rank (p i) < rank i.val)
    (fwd : Child → Bool) (a : ℝ × ℝ) (y d : Child → ℝ × ℝ) (i : Vertex) : ℝ × ℝ :=
  if hi : i = root then a
  else
    let k : Child := ⟨i, hi⟩
    let b := continuumTreeTranslation rank p hp fwd a y d (p k)
    if fwd k then b + (y k - d k) else b + (d k - y k)
termination_by rank i
decreasing_by exact hp ⟨i, hi⟩

/-- The reconstructed positions have the prescribed oriented line differences. -/
theorem continuumTreeTranslation_difference (a : ℝ × ℝ) (y d : Child → ℝ × ℝ)
    (i : Child) :
    let z := continuumTreeTranslation root rank p hp fwd a y d
    (if fwd i then z i.val + (d i - z (p i)) else z (p i) + (d i - z i.val)) = y i := by
  intro z
  have hz : z i.val = if fwd i then z (p i) + (y i - d i) else z (p i) + (d i - y i) := by
    change continuumTreeTranslation root rank p hp fwd a y d i.val = _
    rw [continuumTreeTranslation, dite_eq_right i.property]
  split_ifs at hz ⊢ <;> rw [hz] <;> abel

/-- The placement is measurable jointly in the line differences,
the incoming occurrence offsets, and the root. -/
theorem continuumTreeTranslation_measurable {X : Type*} [MeasurableSpace X]
    (a : X → ℝ × ℝ) (ha : Measurable a)
    (y d : Child → X → ℝ × ℝ) (hy : ∀ i, Measurable (y i)) (hd : ∀ i, Measurable (d i))
    (i : Vertex) :
    Measurable (fun x => continuumTreeTranslation root rank p hp fwd
      (a x) (fun k => y k x) (fun k => d k x) i) := by
  induction i using (measure rank).wf.induction with
  | h i ih =>
    by_cases hi : i = root
    · subst i
      convert ha using 1
      funext x
      rw [continuumTreeTranslation, dite_eq_left rfl]
    · let k : Child := ⟨i, hi⟩
      have hparent := ih (p k) (hp k)
      by_cases hf : fwd k = true
      · convert hparent.add ((hy k).sub (hd k)) using 1
        funext x
        rw [continuumTreeTranslation, dite_eq_right hi, ite_eq_left hf]
        rfl
      · convert hparent.add ((hd k).sub (hy k)) using 1
        funext x
        rw [continuumTreeTranslation, dite_eq_right hi, ite_eq_right hf]
        rfl

/-- The planar placement in central line coordinates is exactly the
coherent lift of the finite placement. This identifies the residual entries
and the retained slots together on the common real placement
(the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem continuumTreeTranslation_eq_coherentLift (L : ℝ) [Fact (0 < L)]
    (y : Vertex → ReferenceUVSquareTorus L) (d : Child → ℝ × ℝ) (i : Vertex) :
    let Q := referenceUV_toSquareTorus L
    let Y (k : Child) := referenceUV_squareCellLift L
      (if fwd k then y k.val + (Q (d k) - y (p k)) else y (p k) + (Q (d k) - y k.val))
    continuumTreeTranslation root rank p hp fwd (referenceUV_squareCellLift L (y root)) Y d i =
      referencePlanar_coherentTreeLift L root rank p hp fwd y d i := by
  intro Q Y
  induction i using (measure rank).wf.induction with
  | h i ih =>
    by_cases hi : i = root
    · subst i
      rw [continuumTreeTranslation, dite_eq_left rfl, referencePlanar_coherentTreeLift_root]
    · let k : Child := ⟨i, hi⟩
      have hk := ih (p k) (hp k)
      let C := referencePlanar_coherentTreeLift L root rank p hp fwd y d
      have hline : (if fwd k then C k.val + (d k - C (p k))
          else C (p k) + (d k - C k.val)) = Y k :=
        referencePlanar_coherentTreeLift_line L root rank p hp fwd y d k
      rw [continuumTreeTranslation, dite_eq_right hi]
      dsimp only
      rw [hk]
      change (if fwd k then C (p k) + (Y k - d k) else C (p k) + (d k - Y k)) = C k.val
      split_ifs at hline ⊢ <;> rw [← hline] <;> abel

/-- A tested signed placement on the coherent torus lift can be integrated
in the same real oriented coordinates as the planar placement. The target
uses ordinary Lebesgue measure restricted to the central square on each
selected difference (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem integral_continuumTreeTranslation_central (L : ℝ) [Fact (0 < L)]
    (a : ReferenceUVSquareTorus L) (hr : ∀ i, i ≠ root → rank root < rank i)
    (d : Child → ℝ × ℝ) (F : (Vertex → ℝ × ℝ) → ℂ) (hF : Measurable F) :
    let G := ReferenceUVSquareTorus L
    let extend (v : Child → G) (i : Vertex) := if hi : i ≠ root then v ⟨i, hi⟩ else a
    (∫ v, F (referencePlanar_coherentTreeLift L root rank p hp fwd (extend v) d)
      ∂Measure.pi (fun _ : Child => (volume : Measure G))) =
    ∫ x in Set.univ.pi (fun _ : Child => Metric.closedBall (0 : ℝ × ℝ) (L / 2)),
      F (continuumTreeTranslation root rank p hp fwd (referenceUV_squareCellLift L a) x d)
      ∂Measure.pi (fun _ : Child => (volume : Measure (ℝ × ℝ))) := by
  intro G extend
  let Q := referenceUV_toSquareTorus L
  let Δ (v : Child → G) (i : Child) := referenceUV_squareCellLift L
    (if fwd i then v i + (Q (d i) - extend v (p i))
      else extend v (p i) + (Q (d i) - v i))
  have hΔ := referencePlanar_measurePreserving_centralTreeChart L root a rank hr p hp (Q ∘ d) fwd
  let f (x : Child → ℝ × ℝ) :=
    F (continuumTreeTranslation root rank p hp fwd (referenceUV_squareCellLift L a) x d)
  have hf : Measurable f := hF.comp (Measurable.of_eval fun i =>
    continuumTreeTranslation_measurable root rank p hp fwd
      _ measurable_const _ _ measurable_pi_apply (fun _ => measurable_const) i)
  have htest (v : Child → G) :
      F (referencePlanar_coherentTreeLift L root rank p hp fwd (extend v) d) = f (Δ v) := by
    have ha : extend v root = a := by simp [extend]
    have hv (i : Child) : extend v i.val = v i := by simp [extend, i.property]
    unfold f
    congr 1
    funext i
    have hi := continuumTreeTranslation_eq_coherentLift root rank p hp fwd L (extend v) d i
    rw [ha] at hi
    simp only [hv] at hi
    exact hi.symm
  simp_rw [htest]
  have he := integral_map (μ := Measure.pi (fun _ : Child => (volume : Measure G)))
    hΔ.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hΔ.map_eq] at he
  exact he.symm

end

end TiltedIsing.Impl.Reference.Packet7R1
