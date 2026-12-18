-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingWickColumns
import TiltedIsing.Impl.Reference.W4MarkedConservedSumsAssembly

/-! # The centered test of a complete marked Wick coefficient -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Read a full marked coefficient after forgetting the source position.
At degree two the centered test subtracts the zero-momentum value. -/
@[expose] noncomputable def routeBMarkedWickCenteredTest
    (D : AdaptedInfraredCutoffData) (n : ℕ) (β : Fin (n+2) → Fin 4)
    (p : Fin (n+2) → ℝ × ℝ) : RouteBMarkedWickTest ℂ :=
  fun d c dirs U =>
    let read := planeLabelTerm D (fun _ : Unit => d) (fun _ => c) (fun _ => dirs)
      (markedPush (fun _ : Unit => d) (fun _ => U)) (n+2) () β
    read p - if n = 0 then read 0 else 0

/-- On a conserving probe the sum over Taylor branches of a Wick
coefficient is its centered test. This works term by term before
summing either marked column. -/
theorem routeB_markedWick_trimBranchSum_eq_centeredTest
    {I : Fin 2 → Type*} (L : NativePositionWordLabels I) (U : NativePositionWords L)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j n : ℕ) (β : Fin (n+2) → Fin 4)
    (p : Fin (n+2) → ℝ × ℝ) (a : NativePositionMarkedWickIndex L)
    (hcons : ∑ k, infraredPhysicalMomenta D.shell.p β p k = 0) :
    let deg := nativePositionMarkedUntrimmedDegree L
    let col := nativePositionMarkedUntrimmedColors L
    let dirs := nativePositionMarkedUntrimmedDirections L
    let M := nativePositionMarkedUntrimmedRows L D g j U
    let trim := nativePositionMarkedUntrimmedTrim L
    (PlaneFlavourNeutral D (col (.inr a)) ∨ M (.inr a) = 0) →
    (∀ l : Fin (deg (.inr a)), Integrable
      (fun x : (Fin (deg (.inr a)) ⊕ Fin 1) → ℝ × ℝ => ‖x (.inl l) - x (Sum.inr 0)‖)
        (M (.inr a)).variation) →
    (∑ b : (trim (.inr a)).Branch,
      planeLabelTerm D (fun x : MarkedTrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
        (markedTrimDirs deg dirs trim) (markedTrimRows deg dirs M trim)
        (n+2) ⟨.inr a,b⟩ β p) =
      routeBTestMarkedWick L U D g j (routeBMarkedWickCenteredTest D n β p) a := by
  intro deg col dirs M trim hNeutral hMoment
  let _ : IsFiniteMeasure (M (.inr a)).variation := complexMeasure_isFiniteMeasure_variation _
  rw [planeLabelTerm_markedTrim_sum_of_neutral_or_zero D deg col dirs M trim
    (n+2) (.inr a) β p hcons hNeutral hMoment]
  cases n with
  | zero =>
    rw [← markedTrimLoc_eq_planeLabelTerm_zero D deg col dirs M trim β (.inr a)]
    rfl
  | succ n =>
    rw [markedTrimLoc_eq_zero_of_ne_two D deg col dirs M trim (n+1+2) (by omega) (.inr a) β]
    rfl

/-- Collapse the summed Taylor branches before comparing
the two native columns' centered coefficients. -/
theorem routeB_centeredWick_hasSum_of_trimmedBranches
    {I : Fin 2 → Type*} (L : NativePositionWordLabels I) (U : NativePositionWords L)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j n : ℕ) (β : Fin (n+2) → Fin 4)
    (p : Fin (n+2) → ℝ × ℝ) (hcons : ∑ k, infraredPhysicalMomenta D.shell.p β p k = 0)
    (weight : NativePositionMarkedWickIndex L → ℂ) {x : ℂ} :
    let deg := nativePositionMarkedUntrimmedDegree L
    let col := nativePositionMarkedUntrimmedColors L
    let dirs := nativePositionMarkedUntrimmedDirections L
    let M := nativePositionMarkedUntrimmedRows L D g j U
    let trim := nativePositionMarkedUntrimmedTrim L
    (∀ a : NativePositionMarkedWickIndex L, PlaneFlavourNeutral D (col (.inr a)) ∨ M (.inr a) = 0) →
    (∀ (a : NativePositionMarkedWickIndex L) (l : Fin (deg (.inr a))), Integrable
      (fun x : (Fin (deg (.inr a)) ⊕ Fin 1) → ℝ × ℝ => ‖x (.inl l) - x (Sum.inr 0)‖)
        (M (.inr a)).variation) →
    HasSum (fun y : Σ a : NativePositionMarkedWickIndex L, (trim (.inr a)).Branch =>
      weight y.1 * planeLabelTerm D (fun x : MarkedTrimLabel deg dirs trim => deg x.1)
        (fun x => col x.1) (markedTrimDirs deg dirs trim) (markedTrimRows deg dirs M trim)
        (n+2) ⟨.inr y.1,y.2⟩ β p) x →
    HasSum (fun a => weight a * routeBTestMarkedWick L U D g j
      (routeBMarkedWickCenteredTest D n β p) a) x := by
  intro deg col dirs M trim hNeutral hMoment hSum
  have h := hSum.sigma fun a => hasSum_fintype fun b : (trim (.inr a)).Branch =>
    weight a * planeLabelTerm D (fun x : MarkedTrimLabel deg dirs trim => deg x.1)
      (fun x => col x.1) (markedTrimDirs deg dirs trim) (markedTrimRows deg dirs M trim)
      (n+2) ⟨.inr a,b⟩ β p
  refine h.congr_fun fun a => ?_
  rw [← Finset.mul_sum,
    routeB_markedWick_trimBranchSum_eq_centeredTest L U D g j n β p a hcons (hNeutral a) (hMoment a)]

end TiltedIsing.Impl.Reference.Packet7R1
