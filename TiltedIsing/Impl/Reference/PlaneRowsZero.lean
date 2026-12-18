-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneRowsVanishing
public import TiltedIsing.Impl.Reference.PositionShellTrim
import TiltedIsing.Impl.Reference.SquareChartQuadraticTrim
import TiltedIsing.Impl.Reference.SquareChartFirstTrim
import Mathlib.Tactic

/-! # Rows with a vanishing incoming coefficient

Step (b4-leaf), flavour charge conservation. If one of the incoming coefficients of a
retained subset is the zero measure, then the coefficient product vanishes
(`referenceUV_coefficientProduct_eq_zero_of_exists`), so does every plane history row
(`NativePositionRetainedSubset.coefficient_eq_zero_of_exists_zero`), and so does every Taylor trim
of the zero measure (`NativePositionTrim.measure_zero`). -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

theorem vectorMeasure_prod_zero_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : VectorMeasure Y ℂ) :
    (0 : VectorMeasure X ℂ).prod ν (ContinuousLinearMap.mul ℝ ℂ) = 0 :=
  VectorMeasure.prod_eq_of_forall_apply_prod fun s t _ _ => by simp

theorem vectorMeasure_prod_zero_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : VectorMeasure X ℂ) :
    μ.prod (0 : VectorMeasure Y ℂ) (ContinuousLinearMap.mul ℝ ℂ) = 0 :=
  VectorMeasure.prod_eq_of_forall_apply_prod fun s t _ _ => by simp

/-- A product of vector measures with a vanishing factor vanishes. -/
theorem referenceUV_coefficientProduct_eq_zero_of_exists :
    ∀ {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
      (μ : ∀ i, VectorMeasure (X i) ℂ) (v : Fin n), μ v = 0 →
        referenceUV_coefficientProduct μ = 0
  | 0, _, _, _, v, _ => v.elim0
  | n + 1, X, _, μ, v, hv => by
    rw [referenceUV_coefficientProduct]
    by_cases hv0 : v = 0
    · subst hv0
      rw [hv, vectorMeasure_prod_zero_left, VectorMeasure.map_zero]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hv0
      have ih := referenceUV_coefficientProduct_eq_zero_of_exists
        (fun i : Fin n => μ ((0 : Fin (n + 1)).succAbove i)) i hv
      rw [ih, vectorMeasure_prod_zero_right, VectorMeasure.map_zero]

/-- The pinned history pushforward of the zero measure is zero. -/
theorem pinnedHistoryPushforward_zero {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (m : Measure Y) (D : X × Y → ℂ) (keep : X × Y → Z) :
    pinnedHistoryPushforward (0 : VectorMeasure X ℂ) m D keep = 0 := by
  unfold pinnedHistoryPushforward
  rw [VectorMeasure.variation_zero, Measure.zero_prod]
  have : (0 : Measure (X × Y)).withDensityᵥ
      (fun p => D p * ComplexMeasure.rnDeriv (0 : VectorMeasure X ℂ) (0 : Measure X) p.1) = 0 := by
    refine VectorMeasure.ext fun s hs => ?_
    rw [withDensityᵥ_apply (integrable_zero_measure) hs]
    simp
  rw [this, VectorMeasure.map_zero]

/-- The segment measure of the zero measure is zero. -/
theorem referencePlanar_p115_taylorJetMeasure_zero {X E : Type*} [MeasurableSpace X]
    [MeasurableSpace E] [SMul ℝ E] (k : ℕ) (u : X → E) (m : X → ℝ) :
    referencePlanar_p115_taylorJetMeasure k (0 : VectorMeasure X ℂ) u m = 0 := by
  unfold referencePlanar_p115_taylorJetMeasure
  simp only [vectorMeasure_prod_zero_left, VectorMeasure.withDensity_zero_vectorMeasure,
    VectorMeasure.map_zero]

theorem nativePositionQuadraticTaylorRow_zero
    (reanchor : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ →+ VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (displacement : ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) → ℝ × ℝ) (power : ℕ) (moment : (ℝ × ℝ) → ℝ) :
    nativePositionQuadraticTaylorRow reanchor displacement power moment 0 = 0 := by
  unfold nativePositionQuadraticTaylorRow
  rw [map_zero, referencePlanar_p115_taylorJetMeasure_zero, VectorMeasure.map_zero]

theorem nativePositionFirstTaylorRow_zero {f m : ℕ}
    (u : ((Fin f ⊕ Fin m) → ℝ × ℝ) → ((Fin f ⊕ Fin m) → ℝ × ℝ)) (i : Fin f × Fin 2) :
    nativePositionFirstTaylorRow u 0 i = 0 := by
  unfold nativePositionFirstTaylorRow
  rw [referencePlanar_p115_taylorJetMeasure_zero]

theorem NativePositionTrim.measure_zero_quadratic {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (hf : f = 2) (hm : m = 0) (h : ordinaryJetOrder dirs = 0)
    (geometry : NativePositionTrimGeometry) (b : (NativePositionTrim.quadratic hf hm h).Branch) :
    (NativePositionTrim.quadratic hf hm h).measure geometry 0 b = 0 := by
  subst f m
  change nativePositionQuadraticTaylorRow geometry.quadraticReanchor
    geometry.quadraticDisplacement 1 (fun v => nativePositionQuadraticComponent v
      (show Fin 2 × Fin 2 from b).1 * nativePositionQuadraticComponent v
        (show Fin 2 × Fin 2 from b).2) 0 = 0
  exact nativePositionQuadraticTaylorRow_zero _ _ _ _

theorem NativePositionTrim.measure_zero_slope {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (hf : f = 2) (hm : m = 0) (h : ordinaryJetOrder dirs = 1)
    (geometry : NativePositionTrimGeometry) (b : (NativePositionTrim.slope hf hm h).Branch) :
    (NativePositionTrim.slope hf hm h).measure geometry 0 b = 0 := by
  subst f m
  change nativePositionQuadraticTaylorRow geometry.quadraticReanchor
    geometry.quadraticDisplacement 0 (fun v => nativePositionQuadraticComponent v
      (show Fin 2 from b)) 0 = 0
  exact nativePositionQuadraticTaylorRow_zero _ _ _ _

theorem NativePositionTrim.measure_zero_quartic {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (hf : f = 4) (hm : m = 0) (h : ordinaryJetOrder dirs = 0)
    (geometry : NativePositionTrimGeometry) (b : (NativePositionTrim.quartic hf hm h).Branch) :
    (NativePositionTrim.quartic hf hm h).measure geometry 0 b = 0 := by
  change nativePositionFirstTaylorRow _ (geometry.firstSigned _ 0) b = 0
  rw [map_zero]
  exact nativePositionFirstTaylorRow_zero _ _

theorem NativePositionTrim.measure_zero_marked {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (hf : f = 2) (hm : m = 1) (h : ordinaryJetOrder dirs = 0)
    (geometry : NativePositionTrimGeometry) (b : (NativePositionTrim.marked hf hm h).Branch) :
    (NativePositionTrim.marked hf hm h).measure geometry 0 b = 0 := by
  change nativePositionFirstTaylorRow _ (geometry.firstSigned _ 0) b = 0
  rw [map_zero]
  exact nativePositionFirstTaylorRow_zero _ _

/-- Every Taylor trim of the zero measure vanishes. -/
theorem NativePositionTrim.measure_zero {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs) (geometry : NativePositionTrimGeometry)
    (b : trim.Branch) : trim.measure geometry 0 b = 0 := by
  cases trim with
  | keep h => rfl
  | quadratic hf hm h => exact NativePositionTrim.measure_zero_quadratic hf hm h geometry b
  | slope hf hm h => exact NativePositionTrim.measure_zero_slope hf hm h geometry b
  | quartic hf hm h => exact NativePositionTrim.measure_zero_quartic hf hm h geometry b
  | marked hf hm h => exact NativePositionTrim.measure_zero_marked hf hm h geometry b

section

variable {r q t m : ℕ} {f src : Fin (r + 1) → ℕ}

/-- The summed plane history row vanishes if one of the incoming coefficients does. -/
theorem planeHistoryRowSum_eq_zero_of_exists_zero
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) (factor : ℂ)
    (v : Fin (r + 1)) (hv : U v = 0) :
    planeHistoryRowSum D g j A pick root χ ψ dirs keepSource anchor U factor = 0 := by
  unfold planeHistoryRowSum
  refine Finset.sum_eq_zero fun H _ => ?_
  rw [nativePositionPlacedHistoryRow_plane, referenceUV_coefficientProduct_eq_zero_of_exists U v hv,
    pinnedHistoryPushforward_zero]

end

end TiltedIsing.Impl.Reference.Packet7R1
