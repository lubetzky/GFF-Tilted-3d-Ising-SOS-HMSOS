-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarTreeCoordinates
public import TiltedIsing.Impl.RG.ReferenceUVTorusCellLift
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic

/-! # Common chart for planar and torus history integrals -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- Haar measure in the pinned tree chart for either orientation of
each line. Reversing orientations only negates individual displacements
after adjusting the offsets. -/
theorem referencePlanar_measurePreserving_orientedTreeCoordinates
    {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G]
    [MeasurableSub₂ G] [MeasurableNeg G]
    (μ : Measure G) [SigmaFinite μ] [μ.IsAddRightInvariant] [μ.IsNegInvariant]
    {n : ℕ} (root : Fin (n+1)) (a : G) (rank : Fin (n+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (d : {i : Fin (n+1) // i ≠ root} → G)
    (fwd : {i : Fin (n+1) // i ≠ root} → Bool) :
    let I := {i : Fin (n+1) // i ≠ root}
    let Q := Measure.pi (fun _ : I => μ)
    let extend (y : I → G) (j : Fin (n+1)) := if hj : j ≠ root then y ⟨j, hj⟩ else a
    MeasurePreserving (fun (y : I → G) (i : I) =>
      if fwd i then y i + (d i - extend y (p i)) else extend y (p i) + (d i - y i)) Q Q := by
  classical
  intro I Q extend
  let flip (i : I) (x : G) := if fwd i then x else -x
  have hflip (i : I) : MeasurePreserving (flip i) μ μ := by
    cases e : fwd i
    · simpa only [flip, e, Bool.false_eq_true, ite_false] using Measure.measurePreserving_neg μ
    · have he : flip i = id := by funext x; simp [flip, e]
      rw [he]
      exact MeasurePreserving.id μ
  have hπ : MeasurePreserving (fun (z : I → G) i => flip i (z i)) Q Q := by
    refine ⟨Measurable.of_eval (fun i => (hflip i).measurable.comp (measurable_pi_apply i)), ?_⟩
    change (Measure.pi (fun _ : I => μ)).map (fun z i => flip i (z i)) = _
    have (i : I) : SigmaFinite (μ.map (flip i)) := by
      rw [(hflip i).map_eq]
      infer_instance
    rw [Measure.pi_map_pi (μ := fun _ : I => μ) (f := flip)
      (fun i => (hflip i).measurable.aemeasurable)]
    exact congrArg Measure.pi (funext fun i => (hflip i).map_eq)
  have h := hπ.comp (referencePlanar_measurePreserving_treeCoordinates μ root a rank hr p hp
    (fun i => flip i (d i)))
  convert h using 1
  funext y i
  change (if fwd i then y i + (d i - extend y (p i)) else extend y (p i) + (d i - y i)) =
    flip i (y i + (flip i (d i) - extend y (p i)))
  cases e : fwd i <;> simp only [flip, e, Bool.false_eq_true, ite_false, ite_true]
  abel

/-- The central line displacements of a pinned torus history have the
same measure as the planar line displacements restricted to the
central square in every tree coordinate. The map takes the actual
oriented, offset displacements and lifts each to its representative. -/
theorem referencePlanar_measurePreserving_centralTreeChart
    (L : ℝ) [Fact (0 < L)] {n : ℕ} (root : Fin (n+1))
    (a : ReferenceUVSquareTorus L) (rank : Fin (n+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (d : {i : Fin (n+1) // i ≠ root} → ReferenceUVSquareTorus L)
    (fwd : {i : Fin (n+1) // i ≠ root} → Bool) :
    let I := {i : Fin (n+1) // i ≠ root}
    let G := ReferenceUVSquareTorus L
    let extend (y : I → G) (j : Fin (n+1)) := if hj : j ≠ root then y ⟨j, hj⟩ else a
    MeasurePreserving (fun (y : I → G) (i : I) =>
      referenceUV_squareCellLift L
        (if fwd i then y i + (d i - extend y (p i)) else extend y (p i) + (d i - y i)))
      (Measure.pi (fun _ : I => (volume : Measure G)))
      ((Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))).restrict
        (Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (L/2)))) := by
  intro I G extend
  have : (volume : Measure G).IsAddRightInvariant := by
    change ((volume : Measure (AddCircle L)).prod volume).IsAddRightInvariant
    infer_instance
  have : (volume : Measure G).IsNegInvariant := by
    constructor
    have hneg := Measure.measurePreserving_neg (volume : Measure (AddCircle L))
    exact (hneg.prod hneg).map_eq
  rw [Measure.restrict_pi_pi]
  let ιL := referenceUV_squareCellLift L
  have hL := referenceUV_squareCellLift_preserving L
  have hπ : MeasurePreserving (fun (z : I → G) i => ιL (z i))
      (Measure.pi (fun _ : I => (volume : Measure G)))
      (Measure.pi (fun _ : I => volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2)))) := by
    refine ⟨Measurable.of_eval (fun i => hL.measurable.comp (measurable_pi_apply i)), ?_⟩
    change (Measure.pi (fun _ : I => (volume : Measure G))).map (fun z i => ιL (z i)) = _
    have (_ : I) : SigmaFinite ((volume : Measure G).map ιL) := by
      change SigmaFinite ((volume : Measure G).map (referenceUV_squareCellLift L))
      rw [hL.map_eq]
      infer_instance
    rw [Measure.pi_map_pi (μ := fun _ : I => (volume : Measure G)) (f := fun _ => ιL)
      (fun _ => hL.measurable.aemeasurable)]
    exact congrArg Measure.pi (funext fun _ => hL.map_eq)
  exact hπ.comp (referencePlanar_measurePreserving_orientedTreeCoordinates
    (volume : Measure G) root a rank hr p hp d fwd)

end TiltedIsing.Impl.RG
