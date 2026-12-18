-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeLineSymmetry
import all TiltedIsing.Impl.RG.FiniteWindowLiftProofs
import all TiltedIsing.Impl.RG.FiniteWindowPinnedMajorant
import TiltedIsing.Impl.RG.ReferencePlanarAdaptedSelectedMeasure
import all TiltedIsing.Impl.RG.ReferenceUVGaussianPotential
import all TiltedIsing.Impl.RG.ReferenceUVTorusBarePotentialChart
import all TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure
import all TiltedIsing.Impl.RG.ReferenceUVTorusTraceMultidegree

/-! # Quarter-turn covariance of every finite-window ordered UV coefficient -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private def quarterTurn : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  MeasurableEquiv.prodComm.trans ((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ))

private theorem quarterTurn_apply (x : ℝ × ℝ) : quarterTurn x = (-x.2,x.1) := rfl

private theorem bareHaarOnLift_measurePreserving_quarterTurn {n : ℕ} (L : ℝ) (a : Fin n) :
    MeasurePreserving (fun (x : Fin n → ℝ × ℝ) i => quarterTurn (x i))
      (referenceUV_bareHaarOnLift L a) (referenceUV_bareHaarOnLift L a) := by
  let m (i : Fin n) : Measure (ℝ × ℝ) :=
    if i = a then Measure.dirac 0 else volume.restrict (Metric.closedBall 0 (L/2))
  have (i : Fin n) : IsFiniteMeasure (m i) := by
    dsimp [m]
    split_ifs
    · infer_instance
    · exact isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have hVol : MeasurePreserving quarterTurn volume volume :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id volume)).comp Measure.measurePreserving_swap
  let B := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  have hB : quarterTurn ⁻¹' B = B := by
    ext x
    simp [B, quarterTurn_apply, dist_zero_right, Prod.norm_def, max_comm]
  have hRestrict : MeasurePreserving quarterTurn (volume.restrict B) (volume.restrict B) := by
    have h := hVol.restrict_preimage (measurableSet_closedBall : MeasurableSet B)
    rwa [hB] at h
  have hFactor (i : Fin n) : MeasurePreserving quarterTurn (m i) (m i) := by
    dsimp only [m]
    split_ifs
    · exact ⟨quarterTurn.measurable, by
        rw [Measure.map_dirac' quarterTurn.measurable, show quarterTurn 0 = 0 by
          rw [quarterTurn_apply]
          exact Prod.ext (neg_zero : -(0 : ℝ) = 0) rfl]⟩
    · exact hRestrict
  exact measurePreserving_pi m m hFactor

private theorem barePinnedMeasure_map_quarterTurn {r q : ℕ} (w : Window)
    (a : Fin (2*r+q)) :
    (referenceUV_barePinnedMeasure w.L (referenceUV_gaussianTorusPotential w.L) a).map
      (fun x i => quarterTurn (x i)) =
    (referenceUV_barePinnedMeasure w.L (referenceUV_gaussianTorusPotential w.L) a :
      VectorMeasure (ReferenceUVBarePositions r q) ℂ) := by
  let m := referenceUV_bareHaarOnLift w.L a
  let e : ReferenceUVBarePositions r q → ReferenceUVBarePositions r q := fun x i => quarterTurn (x i)
  let v := referenceUV_gaussianTorusPotential w.L
  let P := referenceUV_barePotentialDensity (r := r) (q := q) w.L v
  have hm : MeasurePreserving e m m := bareHaarOnLift_measurePreserving_quarterTurn w.L a
  have hP : Integrable P m :=
    barePotentialDensity_integrable w.L v ((packet9_gaussianPotential_continuous_and_bound w.L w.pos).1) a
  have hEq : P ∘ e = P := by
    funext x
    simp only [Function.comp_apply, P, referenceUV_barePotentialDensity]
    apply Finset.prod_congr rfl
    intro k _
    let y := x (referenceUV_barePair k 0)
    let z := x (referenceUV_barePair k 1)
    change v (referenceUV_toSquareTorus w.L (quarterTurn y - quarterTurn z)) =
      v (referenceUV_toSquareTorus w.L (y-z))
    rw [show quarterTurn y - quarterTurn z = quarterTurn (y-z) by
      apply Prod.ext
      · change -y.2 - -z.2 = -(y.2-z.2)
        ring
      · rfl]
    simp only [v, referenceUV_gaussianTorusPotential_toSquareTorus, quarterTurn_apply, theta_neg]
    ring
  change (m.withDensityᵥ P).map e = m.withDensityᵥ P
  have hPush := referencePlanar_weightedPushforward_of_integrable m e hm.measurable id measurable_id P
    (hm.map_eq.symm ▸ hP)
  simpa only [hEq, Function.id_comp, hm.map_eq, VectorMeasure.map_id] using hPush

/-- Rotating each position in an actual ordered UV coefficient measure
preserves the signed measure after multiplication by its chiral character. -/
theorem finiteWindow_ordered_quarterTurn (w : Window) (hL : 1 ≤ w.L) {r q f : ℕ}
    [Nonempty (Fin (r+q))] (η : Fin q → Bool) (β : Fin f → Bool × Bool) (j : Slots f q) :
    let c : Bool → ℂ := fun ω => if ω then -Complex.I else Complex.I
    let a := (∏ i, c (η i)) / (∏ i, if (β i).2 then c (β i).1 else 1)
    a • (ordered w r η β j).map (fun x i => (-(x i).2,(x i).1)) = ordered w r η β j := by
  classical
  intro c a
  let R : Pos f q → Pos f q := fun x i => quarterTurn (x i)
  have hR : Measurable R := Measurable.of_eval fun i => quarterTurn.measurable.comp (measurable_pi_apply i)
  let v := referenceUV_gaussianTorusPotential w.L
  let B := ContinuousLinearMap.mul ℝ ℂ
  let select (s : {s // s ∈ referenceUV_bareSelections r q f}) :=
    let A := referenceUV_bareSelectedCoefficient w.L v η s j
    (A.measure.withDensity (nativeWindowSelectionDensity w r η s j) B).map
      (referenceUV_reanchor j ∘ A.positions)
  have hSelect (s : {s // s ∈ referenceUV_bareSelections r q f})
      (hs : referenceUV_bareRetainedWord η s = β) :
      a • (select s).map R = select s := by
    let A := referenceUV_bareSelectedCoefficient w.L v η s j
    let D := nativeWindowSelectionDensity w r η s j
    let p := referenceUV_reanchor j ∘ A.positions
    let e : ReferenceUVBarePositions r q ≃ᵐ ReferenceUVBarePositions r q :=
      MeasurableEquiv.piCongrRight (fun _ => quarterTurn)
    have hμ : A.measure.map e = A.measure := barePinnedMeasure_map_quarterTurn w _
    have hD : A.measure.Integrable D :=
      nativeWindowPinnedIntegrable (f := f) (q := q) w hL _ D
        (nativeWindowSelectionDensity_continuous w r η s j inferInstance)
    have hScale : (fun x => D (e x)) = fun x => a * D x := by
      funext x
      have h := finiteWindow_bandLogDensity_quarterTurn w η s j x
      dsimp only at h
      rw [hs] at h
      change D (fun i => (-(x i).2,(x i).1)) = a * D x
      simpa only [D, nativeWindowSelectionDensity, ReferenceUVSelectedCoefficient.bandLogDensity,
        referenceUV_bandOccurrenceCovariance, neg_neg, Fintype.card_fin, Pi.zero_apply] using h
    have hp : Measurable p := (referenceUV_reanchor_measurable j).comp
      (Measurable.of_eval fun _ => measurable_pi_apply _)
    have he : p ∘ e = R ∘ p := by
      funext x i
      change quarterTurn (A.positions x i) - quarterTurn (A.positions x j) =
        quarterTurn (A.positions x i - A.positions x j)
      exact Prod.ext (by simp [quarterTurn_apply]; ring) rfl
    have hMap := map_withDensity_equiv A.measure e D
    rw [hμ, hScale, complexDensity_const_mul A.measure D hD a, VectorMeasure.map_smul] at hMap
    change a • (((A.measure.withDensity D B).map p).map R) = _
    rw [vmap_map _ hp hR, ← he, ← vmap_map _ e.measurable hp, ← VectorMeasure.map_smul, ← hMap]
  let k : ℂ := ((-((TiltedIsing.Impl.Reference.packet7C3Parameters w.D).Z : ℂ)⁻¹)^q) /
    ((r.factorial : ℂ) * q.factorial)
  change a • (k • ∑ s ∈ Finset.univ.filter
    (fun s => referenceUV_bareRetainedWord η s = β), select s).map R = _
  rw [VectorMeasure.map_smul, smul_comm, vmap_sum, Finset.smul_sum]
  exact congrArg (k • ·) (Finset.sum_congr rfl fun s hs => hSelect s (Finset.mem_filter.mp hs).2)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
