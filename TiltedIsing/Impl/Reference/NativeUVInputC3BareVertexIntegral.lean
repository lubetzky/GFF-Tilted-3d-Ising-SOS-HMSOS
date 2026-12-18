-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3BareVertexHaar
public import TiltedIsing.Impl.Reference.NativeUVInputC3BareVertexSlots
import TiltedIsing.Impl.RG.ReferenceUVTorusSignedRestoration

/-! # Absolute product integrals for the original bare vertex chart -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The independent vertex translations recover the absolute integral
over the common bare position law. A test invariant under restoring the
common translation then gives precisely one free Haar area times the
globally pinned integral. The test may use the same density site more
than once. -/
theorem nativeUVC3BareVertexIntegral_eq_pinned
    {r q : ℕ} (L : ℝ) [Fact (0 < L)]
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (j : ∀ i : Fin (r+q), ReferenceUVBareFinVertexSites r q i)
    (a : Fin (2*r+q)) (F : ReferenceUVBarePositions r q → ℝ≥0∞)
    (hF : Measurable F)
    (hInv : ∀ p : ReferenceUVSquareTorus L × ReferenceUVBarePositions r q,
      F (referenceUV_restoreLift L p) = F p.2) :
    let G := ReferenceUVSquareTorus L
    let X (i : Fin (r+q)) := ReferenceUVBareFinVertexSites r q i → ℝ × ℝ
    let μ (i : Fin (r+q)) := (nativeUVC3BareVertexPinnedHaar L i (j i)).withDensity
      (fun x => ‖referenceUV_bareSpatialVertexWeight L v
        (fun _ _ => 1) ((finSumFinEquiv (m := r) (n := q)).symm i) x‖ₑ)
    let R (p : (Fin (r+q) → G) × (∀ i, X i)) (k : Fin (2*r+q)) :=
      let z := (nativeUVC3BareFinVertexSiteEquiv r q).symm k
      referenceUV_restoreLift L (p.1 z.1,p.2 z.1) z.2
    (∫⁻ p, F (R p) ∂(Measure.pi fun _ : Fin (r+q) => (volume : Measure G)).prod
        (Measure.pi μ)) =
      (volume : Measure G) Set.univ *
        ∫⁻ x, ‖referenceUV_barePotentialDensity L v x‖ₑ * F x
          ∂referenceUV_bareHaarOnLift L a := by
  intro G X μ R
  let e := nativeUVC3BareFinVertexSiteEquiv r q
  let regroup (p : (Fin (r+q) → G) × (∀ i, X i)) i :=
    referenceUV_restoreLift L (p.1 i,p.2 i)
  let flatten (y : ∀ i, X i) (k : Fin (2*r+q)) := y (e.symm k).1 (e.symm k).2
  let ν := (Measure.pi fun _ : Fin (r+q) => (volume : Measure G)).prod (Measure.pi μ)
  let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let full := Measure.pi fun _ : Fin (2*r+q) => cell
  let P (x : ReferenceUVBarePositions r q) := ‖referenceUV_barePotentialDensity L v x‖ₑ
  have hP : Measurable P := by
    unfold P referenceUV_barePotentialDensity
    apply Measurable.enorm
    apply Finset.measurable_prod
    intro k _
    exact hv.measurable.comp ((referenceUV_toSquareTorus_measurable L).comp
      ((measurable_pi_apply _).sub (measurable_pi_apply _)))
  have hR : Measurable regroup := Measurable.of_eval fun i =>
    (referenceUV_restoreLift_measurable L).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  have hflat : Measurable flatten := Measurable.of_eval fun k =>
    (measurable_pi_apply (e.symm k).2).comp (measurable_pi_apply (e.symm k).1)
  have hleft (x : ReferenceUVBarePositions r q) :
      flatten (referenceUV_barePositionByFinVertex x) = x := by
    funext k
    change x (e (e.symm k)) = x k
    rw [Equiv.apply_symm_apply]
  have hcell : IsFiniteMeasure cell :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  let pinnedFinite : IsFiniteMeasure (referenceUV_bareHaarOnLift L a) := by
    unfold referenceUV_bareHaarOnLift
    have finiteCoordinate (i : Fin (2*r+q)) :
        IsFiniteMeasure (if i = a then Measure.dirac (0 : ℝ × ℝ) else cell) := by
      split_ifs <;> infer_instance
    infer_instance
  have hgroup := referenceUV_barePositionByFinVertex_measurePreserving (r := r) (q := q) cell
  have hmap : ν.map regroup = (full.withDensity P).map referenceUV_barePositionByFinVertex :=
    nativeUVC3BareVertexRestore_weighted_map_eq_bare L v hv j
  have hare : (∫⁻ p, F (R p) ∂ν) = ∫⁻ x, P x * F x ∂full := by
    change (∫⁻ p, (F ∘ flatten) (regroup p) ∂ν) = _
    rw [← lintegral_map (hF.comp hflat) hR, hmap,
      lintegral_map (hF.comp hflat) hgroup.measurable]
    simp_rw [Function.comp_apply, hleft]
    exact lintegral_withDensity_eq_lintegral_mul _ hP hF
  rw [hare]
  have restore (n : ℕ) (pin : Fin n) : MeasurePreserving (referenceUV_restoreLift L)
      ((volume : Measure G).prod (referenceUV_bareHaarOnLift L pin))
      (Measure.pi fun _ : Fin n => cell) := by
    cases n with
    | zero => exact Fin.elim0 pin
    | succ n => exact referenceUV_restoreLift_measurePreserving L pin
  have hRestore := restore (2*r+q) a
  have hinv (p : G × ReferenceUVBarePositions r q) :
      P (referenceUV_restoreLift L p) * F (referenceUV_restoreLift L p) = P p.2 * F p.2 := by
    rw [hInv]
    unfold P
    rw [referenceUV_barePotentialDensity_restoreLift]
  change (∫⁻ x, P x * F x ∂(Measure.pi fun _ : Fin (2*r+q) => cell)) = _
  rw [← hRestore.map_eq, lintegral_map
    (show Measurable (fun x => P x * F x) from hP.mul hF) hRestore.measurable]
  simp_rw [hinv]
  simpa only [one_mul, lintegral_const] using
    (lintegral_prod_mul (μ := (volume : Measure G)) (ν := referenceUV_bareHaarOnLift L a)
      (f := fun _ : G => 1) (g := fun x => P x * F x)
      measurable_const.aemeasurable (hP.mul hF).aemeasurable)

end TiltedIsing.Impl.Reference
