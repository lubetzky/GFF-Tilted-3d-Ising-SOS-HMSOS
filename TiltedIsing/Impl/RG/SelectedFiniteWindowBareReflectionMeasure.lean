-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrderedReflection
public import TiltedIsing.Impl.RG.SelectedFiniteWindowBareReflectionRoles
import all TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure
import all TiltedIsing.Impl.RG.ReferenceUVTorusTraceMultidegree
import all TiltedIsing.Impl.RG.FiniteWindowLiftProofs

/-! # Reflected selected measures with the transported pin -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private theorem reflectedBand_integrable
    (w : Window) (hL : 1 ≤ w.L) {r f : ℕ} [Nonempty (Fin (r+0))]
    (s : {s // s ∈ referenceUV_bareSelections r 0 f}) (j : Slots f 0) :
    let a := referenceUV_bareSelectedCoefficient w.L (referenceUV_gaussianTorusPotential w.L)
      Fin.elim0 s j
    a.measure.Integrable (a.bandLogDensity (fun ω y => -nativeLine w (!ω) y)) := by
  intro a
  let D := a.bandLogDensity (fun ω y => -nativeLine w ω y)
  let U := a.bandLogDensity (fun ω y => -nativeLine w (!ω) y)
  let R₀ : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)
  let S₀ := MeasurableEquiv.piCongrRight (fun _ : Fin (2*r+0) => R₀)
  have hMap : a.measure.map S₀ = a.measure :=
    finiteWindow_barePinnedMeasure_map_secondReflection w _
  have hIntD : a.measure.Integrable D := by
    have hD : D = nativeWindowSelectionDensity w r Fin.elim0 s j := by
      funext x
      simp only [D, a, ReferenceUVSelectedCoefficient.bandLogDensity, nativeWindowSelectionDensity,
        referenceUV_bandOccurrenceCovariance, neg_neg, Fintype.card_fin]
    rw [hD]
    exact nativeWindowPinnedIntegrable (f := f) w hL _ _
      (nativeWindowSelectionDensity_continuous w r Fin.elim0 s j inferInstance)
  have hU : D ∘ S₀ = U :=
    funext (finiteWindow_bandLogDensity_secondReflection w Fin.elim0 s j)
  have hInt := S₀.measurableEmbedding.integrable_map_vectorMeasure (μ := a.measure) (f := D)
  rw [hMap,hU] at hInt
  exact hInt.mp hIntD

/-- A signed identity of the finite logarithms at the two exchanged
selections transfers to the pinned coefficient measures. The output
permutation and the pin change use the same retained occurrence map. -/
theorem finiteWindow_nativeSelectedCoefficient_reflect_of_density
    (w : Window) (hL : 1 ≤ w.L) {r f : ℕ} [Nonempty (Fin (r+0))] (s : {s // s ∈ referenceUV_bareSelections r 0 f})
    (p : Equiv.Perm (Fin f))
    (hSlot : ∀ i, referenceUV_bareRetainedSlot (finiteWindow_bareReflectionSelection r f s) (p i) =
      finiteWindow_bareChiralitySwapSlots r (referenceUV_bareRetainedSlot s i))
    (j : Slots f 0) :
    let s' := finiteWindow_bareReflectionSelection r f s
    let E := finiteWindow_bareChiralitySwapSites r
    let e := p.sumCongr (Equiv.refl (Fin 0))
    let a := referenceUV_bareSelectedCoefficient w.L (referenceUV_gaussianTorusPotential w.L)
      Fin.elim0 s j
    let b := referenceUV_bareSelectedCoefficient w.L (referenceUV_gaussianTorusPotential w.L)
      Fin.elim0 s' (e j)
    let Q := ContinuousLinearMap.mul ℝ ℂ
    let D := a.bandLogDensity (fun ω y => -nativeLine w ω y)
    let D' := b.bandLogDensity (fun ω y => -nativeLine w ω y)
    (∀ x, D' (fun i => x (E.symm i)) =
      (p.sign : ℂ) * a.bandLogDensity (fun ω y => -nativeLine w (!ω) y) x) →
    (p.sign : ℂ) • (((a.measure.withDensity D Q).map
      (referenceUV_reanchor j ∘ a.positions)).map (fun x i => ((x i).1,-(x i).2))) =
      ((b.measure.withDensity D' Q).map (referenceUV_reanchor (e j) ∘ b.positions)).map
        (fun x => x ∘ e) := by
  intro s' E e a b Q D D' hDensity
  let S : ReferenceUVBarePositions r 0 ≃ᵐ ReferenceUVBarePositions r 0 :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ × ℝ) E
  let R : Pos f 0 → Pos f 0 := fun x => x ∘ e
  let F := referenceUV_reanchor j ∘ a.positions
  let G := referenceUV_reanchor (e j) ∘ b.positions
  let U := a.bandLogDensity (fun ω y => -nativeLine w (!ω) y)
  have hR : Measurable R := Measurable.of_eval fun i => measurable_pi_apply (e i)
  have hG : Measurable G := (referenceUV_reanchor_measurable (e j)).comp
    (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hS (x : ReferenceUVBarePositions r 0) (i : Fin (2*r+0)) : S x (E i) = x i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ × ℝ) E x i
  have hSite (i : Slots f 0) :
      referenceUV_bareOutputSite s' (e i) = E (referenceUV_bareOutputSite s i) := by
    rcases i with i | i
    · change referenceUV_bareSite (referenceUV_bareRetainedSlot s' (p i)) =
        E (referenceUV_bareSite (referenceUV_bareRetainedSlot s i))
      rw [hSlot, finiteWindow_bareSite_chiralitySwapSlots]
    · exact Fin.elim0 i
  have hPos (x : ReferenceUVBarePositions r 0) (i : Slots f 0) :
      b.positions (S x) (e i) = a.positions x i := by
    simp only [a, b, referencePlanar_bareSelection_positions, hSite, hS]
  have hPin : a.measure.map S = b.measure := by
    simp only [a, b, referencePlanar_bareSelection_measure, hSite]
    convert finiteWindow_barePinnedMeasure_map_chiralitySwapSites w
      (referenceUV_bareOutputSite s j) using 2
    funext x i
    obtain ⟨k,rfl⟩ := E.surjective i
    rw [hS, Equiv.symm_apply_apply]
  have hComm : (R ∘ G) ∘ S = F := by
    funext x i
    change b.positions (S x) (e i) - b.positions (S x) (e j) =
      a.positions x i - a.positions x j
    rw [hPos, hPos]
  have hDU : (fun x => D' (S x)) = fun x => (p.sign : ℂ) * U x := by
    funext x
    refine (congrArg D' ?_).trans (hDensity x)
    funext i
    obtain ⟨k,rfl⟩ := E.surjective i
    rw [hS, Equiv.symm_apply_apply]
  have hPush := map_withDensity_equiv a.measure S D'
  rw [hPin, hDU] at hPush
  have hInt : a.measure.Integrable U := reflectedBand_integrable w hL s j
  rw [complexDensity_const_mul a.measure U hInt (p.sign : ℂ), VectorMeasure.map_smul] at hPush
  rw [finiteWindow_nativeSelectedCoefficient_map_secondReflection w Fin.elim0 s j]
  change (p.sign : ℂ) • (a.measure.withDensity U Q).map F =
    ((b.measure.withDensity D' Q).map G).map R
  rw [vmap_map _ hG hR, hPush, VectorMeasure.map_smul,
    vmap_map _ S.measurable (hR.comp hG), hComm]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
