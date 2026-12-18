-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarCentralTreeChart
public import TiltedIsing.Impl.RG.ReferencePlanarCoherentTreeLift
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic

/-! # Measure of the coherent lift of a pinned history -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- With the root translation fixed, the original coherent lift sends the
torus history measure to planar vertex translations restricted to histories
whose selected tree lines all lie in the central square. Incoming line
offsets and orientations are kept in both charts. -/
theorem referencePlanar_measurePreserving_coherentTreeLift
    (L : ℝ) [Fact (0 < L)] {n : ℕ} (root : Fin (n+1))
    (a : ReferenceUVSquareTorus L) (rank : Fin (n+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (d : {i : Fin (n+1) // i ≠ root} → ℝ × ℝ)
    (fwd : {i : Fin (n+1) // i ≠ root} → Bool) :
    let I := {i : Fin (n+1) // i ≠ root}
    let G := ReferenceUVSquareTorus L
    let extendT (y : I → G) (j : Fin (n+1)) := if hj : j ≠ root then y ⟨j, hj⟩ else a
    let extendP (y : I → ℝ × ℝ) (j : Fin (n+1)) :=
      if hj : j ≠ root then y ⟨j, hj⟩ else referenceUV_squareCellLift L a
    let D (y : I → ℝ × ℝ) (i : I) :=
      if fwd i then y i + (d i - extendP y (p i)) else extendP y (p i) + (d i - y i)
    let Z (y : I → G) (i : I) :=
      referencePlanar_coherentTreeLift L root rank p hp fwd (extendT y) d i.val
    let central := Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (L/2))
    MeasurePreserving Z (Measure.pi (fun _ : I => (volume : Measure G)))
      ((Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))).restrict (D ⁻¹' central)) := by
  classical
  intro I G extendT extendP D Z central
  let μ := Measure.pi (fun _ : I => (volume : Measure G))
  let ν := Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
  have : (volume : Measure (ℝ × ℝ)).IsNegInvariant := by
    constructor
    have hn := Measure.measurePreserving_neg (volume : Measure ℝ)
    exact (hn.prod hn).map_eq
  have hD : MeasurePreserving D ν ν :=
    referencePlanar_measurePreserving_orientedTreeCoordinates (volume : Measure (ℝ × ℝ))
      root (referenceUV_squareCellLift L a) rank hr p hp d fwd
  have hExtendT (j : Fin (n+1)) : Measurable (fun y => extendT y j) := by
    by_cases hj : j ≠ root
    · simpa only [extendT, dite_eq_left hj] using (measurable_pi_apply (⟨j, hj⟩ : I))
    · simp only [extendT, dite_eq_right hj]
      exact measurable_const
  have hZ : Measurable Z := Measurable.of_eval fun i =>
    referencePlanar_coherentTreeLift_measurable L root rank p hp fwd
      (fun j y => extendT y j) hExtendT (fun j _ => d j) (fun _ => measurable_const) i.val
  have hLift (y : I → G) (j : Fin (n+1)) :
      extendP (Z y) j = referencePlanar_coherentTreeLift L root rank p hp fwd (extendT y) d j := by
    by_cases hj : j ≠ root
    · simp only [extendP, dite_eq_left hj, Z]
    · have hj' : j = root := not_ne_iff.mp hj
      subst j
      rw [referencePlanar_coherentTreeLift_root]
      simp [extendP, extendT]
  have hT : MeasurePreserving (D ∘ Z) μ (ν.restrict central) := by
    convert referencePlanar_measurePreserving_centralTreeChart L root a rank hr p hp
      (fun i => referenceUV_toSquareTorus L (d i)) fwd using 1
    funext y i
    simp only [Function.comp_apply, D, hLift]
    simpa only [Z, extendT, dite_eq_left i.property] using
      referencePlanar_coherentTreeLift_line L root rank p hp fwd (extendT y) d i
  have hCont : Continuous D := by
    apply continuous_pi
    intro i
    have hP : Continuous (fun y => extendP y (p i)) := by
      by_cases hj : p i ≠ root
      · simpa only [extendP, dite_eq_left hj] using (continuous_apply (⟨p i, hj⟩ : I))
      · simp only [extendP, dite_eq_right hj]
        exact continuous_const
    cases hd : fwd i
    · simpa only [D, hd, Bool.false_eq_true, ite_false, Pi.add_def, Pi.sub_def] using
        hP.add (continuous_const.sub (continuous_apply i))
    · simpa only [D, hd, ite_true, Pi.add_def, Pi.sub_def] using
        (continuous_apply i).add (continuous_const.sub hP)
  have hInj : Function.Injective D := by
    intro y z he
    have hv (j : Fin (n+1)) : extendP y j = extendP z j := by
      induction j using (measure rank).wf.induction with
      | h j ih =>
        by_cases hj : j ≠ root
        · let i : I := ⟨j, hj⟩
          have hPar : extendP y (p i) = extendP z (p i) := ih (p i) (hp i)
          have hi := congrFun he i
          change extendP y i.val = extendP z i.val
          simp only [extendP, dite_eq_left i.property]
          cases hd : fwd i
          · simp only [D, hd, Bool.false_eq_true, ite_false, hPar] at hi
            exact sub_right_injective (add_left_cancel hi)
          · simp only [D, hd, ite_true, hPar] at hi
            exact add_right_cancel hi
        · simp only [extendP, dite_eq_right hj]
    funext i
    simpa only [extendP, dite_eq_left i.property] using hv i.val
  refine ⟨hZ, (hCont.measurableEmbedding hInj).map_injective ?_⟩
  have hs : MeasurableSet central := MeasurableSet.univ_pi fun _ => measurableSet_closedBall
  rw [Measure.map_map hD.measurable hZ, hT.map_eq, (hD.restrict_preimage hs).map_eq]

end TiltedIsing.Impl.RG
