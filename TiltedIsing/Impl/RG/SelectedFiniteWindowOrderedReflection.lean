-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowBareDensityReflection
import all TiltedIsing.Impl.RG.FiniteWindowLiftProofs
import all TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure

/-! # Reflection of the native signed logarithm at a fixed bare selection -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- Reflecting the actual selected native UV coefficient is equivalent to
flipping the chirality of its line before taking the finite Gaussian
logarithm. Both measures are pinned at the same retained site. -/
theorem finiteWindow_nativeSelectedCoefficient_map_secondReflection
    (w : Window) {r f q : ℕ} (η : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Slots f q) :
    let a := referenceUV_bareSelectedCoefficient w.L
      (referenceUV_gaussianTorusPotential w.L) η s j
    let p := referenceUV_reanchor j ∘ a.positions
    let Q := ContinuousLinearMap.mul ℝ ℂ
    (((a.measure.withDensity (a.bandLogDensity (fun ω y => -nativeLine w ω y)) Q).map p).map
      (fun x i => ((x i).1,-(x i).2))) =
      (a.measure.withDensity (a.bandLogDensity (fun ω y => -nativeLine w (!ω) y)) Q).map p := by
  intro a p Q
  let R : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)
  let e := MeasurableEquiv.piCongrRight (fun _ : Fin (2*r+q) => R)
  let T : Pos f q → Pos f q := fun x i => ((x i).1,-(x i).2)
  let D := a.bandLogDensity (fun ω y => -nativeLine w ω y)
  let D' := a.bandLogDensity (fun ω y => -nativeLine w (!ω) y)
  have hT : Measurable T := Measurable.of_eval fun i =>
    R.measurable.comp (measurable_pi_apply i)
  have hp : Measurable p := (referenceUV_reanchor_measurable j).comp
    (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hComm : p ∘ e = T ∘ p := by
    funext x i
    change R (a.positions x i) - R (a.positions x j) =
      R (a.positions x i - a.positions x j)
    apply Prod.ext
    · rfl
    · change -(a.positions x i).2 - (-(a.positions x j).2) =
        -((a.positions x i).2 - (a.positions x j).2)
      abel
  have hPush := map_withDensity_equiv a.measure e D'
  have hμ : a.measure.map e = a.measure := finiteWindow_barePinnedMeasure_map_secondReflection w _
  have hD (x) : D (e x) = D' x :=
    finiteWindow_bandLogDensity_secondReflection w η s j x
  have hD' : (fun x => D' (e x)) = D := by
    funext x
    rw [← hD (e x)]
    congr 1
    funext i
    exact Prod.ext rfl (neg_neg _)
  rw [hμ, hD'] at hPush
  change (((a.measure.withDensity D Q).map p).map T) = (a.measure.withDensity D' Q).map p
  change a.measure.withDensity D' Q = (a.measure.withDensity D Q).map e at hPush
  rw [vmap_map _ hp hT, ← hComm, ← vmap_map _ e.measurable hp, ← hPush]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
