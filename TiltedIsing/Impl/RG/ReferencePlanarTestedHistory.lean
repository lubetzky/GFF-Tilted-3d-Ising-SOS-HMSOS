-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarHistoryChartIntegral
public import TiltedIsing.Impl.RG.ReferencePlanarHistoryLift
import Mathlib.Tactic

/-! # Tested shell history on a common translation chart -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem enorm_integral_sub_le_of_chart
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {s : Set Y}
    {f : X → ℂ} {g p : Y → ℂ} (hs : MeasurableSet s)
    (hg : IntegrableOn g s ν) (hp : Integrable p ν)
    (he : (∫ x, f x ∂μ) = ∫ y in s, g y ∂ν) :
    ‖(∫ x, f x ∂μ) - ∫ y, p y ∂ν‖ₑ ≤
      (∫⁻ y in s, ‖g y - p y‖ₑ ∂ν) + ∫⁻ y in sᶜ, ‖p y‖ₑ ∂ν := by
  rw [he, ← integral_add_compl hs hp, sub_add_eq_sub_sub,
    ← integral_sub hg hp.integrableOn]
  exact enorm_sub_le.trans
    (add_le_add (enorm_integral_le_lintegral_enorm _) (enorm_integral_le_lintegral_enorm _))

/-- The tested torus history differs from the wrapped planar history
by the signed covariance replacement on the coherent lift and
the planar integral over the complement of the central chart. The same output test is used
on both sides, including its antiperiodic sign. -/
theorem referencePlanar_testedShellHistory_sub_le_of_integrable
    {r q n q' d : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (ha : ∀ v, Even (a.words v).length) (hn : Even n)
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ)
    (χ ψ : Fin q → Bool) (v : Fin (q+q+n) → ℝ × ℝ)
    (j : Fin n ⊕ Fin q') (out : (Fin n ⊕ Fin q') → ℝ × ℝ) (own : Fin q' → Fin (r+1))
    (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (root : Fin (r+1)) (z₀ : ReferenceUVSquareTorus L) :
    let S := H.1.val
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
    let hc := (wickSpanningTrees_isTree H.1.property).connected
    let I := {i : Fin (r+1) // i ≠ root}
    let T₀ := ReferenceUVSquareTorus L
    let p := renormalizedAnchorParent G hc root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let ib := jetKernelOneStepHistoryBlackEmbedding H.2.val
    let iw := jetKernelOneStepHistoryWhiteEmbedding H.2.val
    let b (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
    let w (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
    let offset (i : I) := v (b (ib (k i))) - v (w (iw (k i)))
    let fwd (i : I) : Bool := decide (a.blackVertex (ib (k i)) = i.val)
    let extendT (z : I → T₀) (i : Fin (r+1)) :=
      if hi : i ≠ root then z ⟨i, hi⟩ else z₀
    let extendP (z : I → ℝ × ℝ) (i : Fin (r+1)) :=
      if hi : i ≠ root then z ⟨i, hi⟩ else referenceUV_squareCellLift L z₀
    let Z := referencePlanar_coherentTreeLift L root (fun i => G.dist i root) p
      (renormalizedAnchorParent_decreases G hc root) fwd
    let lift (z : I → T₀) := Z (extendT z) offset
    let D (z : I → ℝ × ℝ) (i : I) := if fwd i then z i + (offset i - extendP z (p i))
      else extendP z (p i) + (offset i - z i)
    let central := D ⁻¹' (Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (L/2)))
    let μ := Measure.pi (fun _ : I => (volume : Measure T₀))
    let ν := Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
    let owner := Sum.elim (fun i : Fin n => a.owner (Fin.natAdd (q+q) i)) own
    let test (z : Fin (r+1) → ℝ × ℝ) :=
      let o := fun i => out i + z (owner i)
      referenceUV_liftSign (referenceUV_wrapImages L j o) * F (referenceUV_wrapReanchor L j o)
    let bx (z : Fin (r+1) → ℝ × ℝ) (i : Fin q) := v (b i) + z (a.blackVertex i)
    let wy (z : Fin (r+1) → ℝ × ℝ) (i : Fin q) := v (w i) + z (a.whiteVertex i)
    let T z := referenceUV_torusOccurrenceCovariance L hL M (h-1) 1 χ ψ (bx z) (wy z)
    let P z : Matrix (Fin q) (Fin q) ℂ := fun i l => if χ i = ψ l then
      -shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h (χ i))
        (-(bx z i - wy z l)) else 0
    let density C := referenceUV_markedDensity a id id e C u S H.2.val
    let torus z := test z * density (T z)
    let planar z := test z * density (P z)
    IntegrableOn (torus ∘ extendP) central ν →
    Integrable (planar ∘ extendP) ν →
    ‖(∫ z, torus (fun i => referenceUV_squareCellLift L (extendT z i)) ∂μ) -
        ∫ z, planar (extendP z) ∂ν‖ₑ ≤
      (∫⁻ z : I → T₀, ‖test (lift z) *
        (density (T (lift z)) - density (P (lift z)))‖ₑ ∂μ) +
      ∫⁻ z in centralᶜ, ‖planar (extendP z)‖ₑ ∂ν := by
  classical
  intro S G hc I T₀ p k ib iw b w offset fwd extendT extendP Z lift D central μ ν owner test bx wy
    T P density torus planar hT hP
  let rank (i : Fin (r+1)) := G.dist i root
  have hr (i : Fin (r+1)) (hi : i ≠ root) : rank root < rank i := by
    change G.dist root root < G.dist i root
    rw [SimpleGraph.dist_self]
    exact hc.pos_dist_of_ne hi
  have hp := renormalizedAnchorParent_decreases G hc root
  have hchart := referencePlanar_torusHistory_integral_eq_centralChart a ha hn e u S H.1.property
    H.2.val L hL M (h-1) 1 χ ψ (fun i => v (b i)) (fun i => v (w i)) j out own F hF
    root z₀ rank hr p hp offset fwd
  have hDm : Measurable D := Measurable.of_eval fun i => by
    have he : Measurable (fun z => extendP z (p i)) := by
      by_cases hi : p i ≠ root
      · simpa only [extendP, dite_eq_left hi] using (measurable_pi_apply (⟨p i, hi⟩ : I))
      · simp only [extendP, dite_eq_right hi]
        exact measurable_const
    cases hi : fwd i
    · simpa only [D, hi, Bool.false_eq_true, ite_false, Pi.add_def, Pi.sub_def] using
        he.add (measurable_const.sub (measurable_pi_apply i))
    · simpa only [D, hi, ite_true, Pi.add_def, Pi.sub_def] using
        (measurable_pi_apply i).add (measurable_const.sub he)
  have hs : MeasurableSet central :=
    hDm (MeasurableSet.univ_pi fun _ => measurableSet_closedBall)
  refine (enorm_integral_sub_le_of_chart hs hT hP hchart).trans (add_le_add ?_ le_rfl)
  have hpIntegrable : IntegrableOn (planar ∘ extendP) central ν := hP.integrableOn
  let η (z : I → T₀) (i : I) := lift z i.val
  have hη : MeasurePreserving η μ (ν.restrict central) :=
    referencePlanar_measurePreserving_coherentTreeLift L root z₀ rank hr p hp offset fwd
  let A (z : I → ℝ × ℝ) := ‖(torus ∘ extendP) z - (planar ∘ extendP) z‖ₑ
  have hA : AEMeasurable A (Measure.map η μ) := by
    rw [hη.map_eq]
    exact (hT.aestronglyMeasurable.sub hpIntegrable.aestronglyMeasurable).aemeasurable.enorm
  rw [← hη.map_eq, lintegral_map' hA hη.measurable.aemeasurable]
  apply le_of_eq
  apply lintegral_congr
  intro z
  have hlift (i : Fin (r+1)) : extendP (η z) i = lift z i := by
    by_cases hi : i ≠ root
    · simp only [extendP, dite_eq_left hi, η]
    · have hi' : i = root := not_ne_iff.mp hi
      subst i
      simp only [extendP, dite_eq_right (not_not_intro rfl), lift, Z,
        referencePlanar_coherentTreeLift_root, extendT]
  change ‖torus (extendP (η z)) - planar (extendP (η z))‖ₑ = _
  rw [show extendP (η z) = lift z from funext hlift]
  simp only [torus, planar, mul_sub]

end TiltedIsing.Impl.RG
