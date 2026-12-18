-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.PatternAlgebraMoments
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Integrating finite occupation records

A finite-window observable has a genuine Bochner integral; equality of occupation
moments suffices to identify it with a complex signed finite functional.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory

/-- Every function of a finite measurable record is integrable under a finite measure. -/
theorem integrable_finiteOccupationRecord {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (R : Ω → Finset ι) (hR : ∀ T, MeasurableSet {x | R x = T}) (f : Finset ι → ℂ) :
    Integrable (fun x => f (R x)) μ := by
  classical
  have heq : (fun x => f (R x)) =
      ∑ T : Finset ι, ({x | R x = T} : Set Ω).indicator (fun _ => f T) := by
    funext x
    simp [Finset.sum_apply, Set.indicator_apply, eq_comm]
  rw [heq]
  convert integrable_finsetSum Finset.univ
      (fun T _ => (integrable_const (μ := μ) (f T)).indicator (hR T)) using 1
  funext x
  simp only [Finset.sum_apply]

/-- Integration of functions of a finite record as a complex linear functional. -/
noncomputable def finiteOccupationIntegral {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (R : Ω → Finset ι) (hR : ∀ T, MeasurableSet {x | R x = T}) :
    (Finset ι → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ x, f (R x) ∂μ
  map_add' f g := integral_add
    (integrable_finiteOccupationRecord μ R hR f) (integrable_finiteOccupationRecord μ R hR g)
  map_smul' c f := integral_const_mul c _

/-- A signed finite sum of functions of a record. -/
noncomputable def signedOccupationFunctional {ι α : Type*} [Fintype α]
    (a : α → ℂ) (R : α → Finset ι) : (Finset ι → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∑ x, a x * f (R x)
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum, mul_left_comm]

/-- Moment comparison upgraded to the actual integral of every finite-window observable. -/
theorem finiteOccupationIntegral_eq_signed_of_moments {Ω ι α : Type*}
    [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (R : Ω → Finset ι) (hR : ∀ T, MeasurableSet {x | R x = T})
    (a : α → ℂ) (Q : α → Finset ι)
    (hmom : ∀ S, (∫ x, occupationMonomial S (R x) ∂μ) =
      ∑ y, a y * occupationMonomial S (Q y)) (f : Finset ι → ℂ) :
    (∫ x, f (R x) ∂μ) = ∑ y, a y * f (Q y) := by
  have h := occupationMoments_determine_linearMap
    (finiteOccupationIntegral μ R hR) (signedOccupationFunctional a Q) hmom
  exact congrArg (fun L : (Finset ι → ℂ) →ₗ[ℂ] ℂ => L f) h

end TiltedIsing.Impl.Dimers
