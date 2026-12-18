-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarCoherentTreeMeasure
public import TiltedIsing.Impl.RG.ReferencePlanarHistorySigns
import TiltedIsing.Impl.RG.ReferencePlanarTorusLift
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientMeasures
import Mathlib.Tactic

/-! # Signed torus history tests on the central planar chart -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The signed torus BBF term, tested after wrapped re-anchoring, can be
integrated on the same central translation chart as its planar term.
The incoming positions are held fixed. The even-word identities cancel
the representative signs before transferring the integral. -/
theorem referencePlanar_torusHistory_integral_eq_centralChart
    {r q n q' d : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (ha : ∀ v, Even (a.words v).length) (hn : Even n)
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (N : ℕ)
    (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ)
    (j : Fin n ⊕ Fin q') (out : (Fin n ⊕ Fin q') → ℝ × ℝ) (own : Fin q' → Fin (r+1))
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (root : Fin (r+1)) (z₀ : ReferenceUVSquareTorus L) (rank : Fin (r+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (r+1) // i ≠ root} → Fin (r+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (offset : {i : Fin (r+1) // i ≠ root} → ℝ × ℝ)
    (fwd : {i : Fin (r+1) // i ≠ root} → Bool) :
    let I := {i : Fin (r+1) // i ≠ root}
    let G := ReferenceUVSquareTorus L
    let extendT (z : I → G) (v : Fin (r+1)) := if hv : v ≠ root then z ⟨v, hv⟩ else z₀
    let extendP (z : I → ℝ × ℝ) (v : Fin (r+1)) :=
      if hv : v ≠ root then z ⟨v, hv⟩ else referenceUV_squareCellLift L z₀
    let D (z : I → ℝ × ℝ) (i : I) := if fwd i then z i + (offset i - extendP z (p i))
      else extendP z (p i) + (offset i - z i)
    let central := Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let owner := Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) own
    let pair (z : Fin (r+1) → ℝ × ℝ) :=
      let v := fun i => out i + z (owner i)
      let C := referenceUV_torusOccurrenceCovariance L hL M h N χ ψ
        (fun i => x i + z (a.blackVertex i)) (fun k => y k + z (a.whiteVertex k))
      (referenceUV_liftSign (referenceUV_wrapImages L j v) * F (referenceUV_wrapReanchor L j v)) *
        referenceUV_markedDensity a id id e C u S H
    (∫ z : I → G, pair (fun v => referenceUV_squareCellLift L (extendT z v))
      ∂Measure.pi (fun _ : I => (volume : Measure G))) =
      ∫ z : I → ℝ × ℝ in D ⁻¹' central, pair (extendP z)
        ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ))) := by
  classical
  intro I G extendT extendP D central owner pair
  let Z (z : I → G) (i : I) :=
    referencePlanar_coherentTreeLift L root rank p hp fwd (extendT z) offset i.val
  let μ := Measure.pi (fun _ : I => (volume : Measure G))
  let ν := (Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))).restrict (D ⁻¹' central)
  have hZ : MeasurePreserving Z μ ν :=
    referencePlanar_measurePreserving_coherentTreeLift L root z₀ rank hr p hp offset fwd
  have hLift (z : I → G) (v : Fin (r+1)) :
      extendP (Z z) v = referencePlanar_coherentTreeLift L root rank p hp fwd (extendT z) offset v := by
    by_cases hv : v ≠ root
    · simp only [extendP, dite_eq_left hv, Z]
    · have hv' : v = root := not_ne_iff.mp hv
      subst v
      rw [referencePlanar_coherentTreeLift_root]
      simp [extendP, extendT]
  have hpair : Measurable pair := by
    let v (z : Fin (r+1) → ℝ × ℝ) (i : Fin n ⊕ Fin q') := out i + z (owner i)
    let C (z : Fin (r+1) → ℝ × ℝ) := referenceUV_torusOccurrenceCovariance L hL M h N χ ψ
        (fun i => x i + z (a.blackVertex i)) (fun k => y k + z (a.whiteVertex k))
    have hv : Measurable v := Measurable.of_eval fun i => measurable_const.add (measurable_pi_apply _)
    have hs : Measurable (fun z => referenceUV_liftSign (referenceUV_wrapImages L j (v z))) :=
      (measurable_of_countable referenceUV_liftSign).comp ((referenceUV_wrapImages_measurable L j).comp hv)
    have hC (i k : Fin q) : Continuous (fun z => C z i k) := by
      simp only [C, referenceUV_torusOccurrenceCovariance_eq_band,
        referenceUV_bandOccurrenceCovariance, Matrix.of_apply]
      split_ifs
      · exact (referencePlanar_torusSpatialBand_continuous L hL M h N (χ i)).neg.comp (by fun_prop)
      · exact continuous_const
    exact (hs.mul (hF.comp ((referenceUV_wrapReanchor_measurable L j).comp hv))).mul
      (referenceUV_markedDensity_continuous a e u C hC S hS H).measurable
  have hExtendP : Measurable extendP := Measurable.of_eval fun v => by
    by_cases hv : v ≠ root
    · simpa only [extendP, dite_eq_left hv] using (measurable_pi_apply (⟨v, hv⟩ : I))
    · simp only [extendP, dite_eq_right hv]
      exact measurable_const
  change (∫ z, pair (fun v => referenceUV_squareCellLift L (extendT z v)) ∂μ) =
    ∫ z, pair (extendP z) ∂ν
  calc
    _ = ∫ z, pair (extendP (Z z)) ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      let A := fun v => referenceUV_squareCellLift L (extendT z v)
      let B := extendP (Z z)
      have hq (v : Fin (r+1)) : referenceUV_toSquareTorus L (B v) =
          referenceUV_toSquareTorus L (A v) := by
        dsimp only [A, B]
        rw [hLift, referencePlanar_coherentTreeLift_quotient, referenceUV_squareCellLift_quotient]
      have hsign := referencePlanar_torusHistory_wrappedTest_eq_of_quotientTranslations
        a ha hn e u S H L hL M h N χ ψ x y j out own F A B hq
      change pair B = pair A at hsign
      exact hsign.symm
    _ = _ := by
      have he := integral_map (μ := μ) hZ.measurable.aemeasurable
        (hpair.comp hExtendP).aestronglyMeasurable
      rw [hZ.map_eq] at he
      exact he.symm

end TiltedIsing.Impl.RG
