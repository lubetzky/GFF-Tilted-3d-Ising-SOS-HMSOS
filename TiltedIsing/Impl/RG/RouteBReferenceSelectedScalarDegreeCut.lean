-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedScalarFixedCut
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedScalarExchangedCut
import TiltedIsing.Impl.RG.RouteBReferenceSelectedScalarRegroupInstance
import TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumDegree
import TiltedIsing.Impl.RG.RouteBReferenceScalarShapeFourier

/-! # The finite scalar shape sum at fixed incoming degrees and source owners -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- Restricting the actual zero-field scalar shapes to incoming degrees and
ordered source owners leaves a finite sum over the complete field labels. -/
theorem routeB_occurrenceFourier_degreeOwner_eq_fixedCuts
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (R : SelectedPlaneWords)
    (col : Colour) (q : ReferenceSamplingPlane) {n : ℕ}
    (d : Fin (n+1) → ℕ) (owner : Fin 2 → Fin (n+1)) :
    let key (s : SelectedP180ScalarShape) :
        Σ a : ℕ, SourceRGVacuumColorDatum (a+1) × (Fin 2 → Fin (a+1)) :=
      ⟨s.r, packet9RouteBVacuumDatum s, fun l => (s.sourceSlots l).1⟩
    let A := {a : SourceRGVacuumColorDatum (n+1) × (Fin 2 → Fin (n+1)) //
      (a.1.degree,a.2) = (d,owner)}
    let test (x : Pos 0 2) := packet8ForwardPhase q (displacement D x)
    let scale := ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2
    (∑' a : A, ∑' o : {o : SelectedP180ShapeHistory // key o.1 = ⟨n,a.val⟩},
      scale * ∫ᵛ x, test x ∂[ContinuousLinearMap.mul ℝ ℂ;
        selectedP180PlaneOccurrenceTerm D g j R col (.inr 1) o.val]) =
      scale * ∑ a : {a : SourceRGVacuumColorDatum (n+1) // a.degree = d},
        ∑ l : {legs : ∀ v, Fin (a.val.degree v + 2) → SelectedPlaneLeg //
            ∀ v k, (legs v k).1.2 = a.val.color v k},
          ∫ᵛ x, test x ∂[ContinuousLinearMap.mul ℝ ℂ; selectedPlaneOccurrenceRow
            ((packet9RouteBVacuumShapeFibreEquiv a.val owner l).val) D g j R col (.inr 1)] := by
  classical
  intro key A test scale
  let C := {a : SourceRGVacuumColorDatum (n+1) // a.degree = d}
  let e : C ≃ A :=
    { toFun := fun a => ⟨(a.val,owner), Prod.ext a.property rfl⟩
      invFun := fun a => ⟨a.val.1, congrArg Prod.fst a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun a => Subtype.ext (Prod.ext rfl (congrArg Prod.snd a.property).symm) }
  rw [← e.tsum_eq, tsum_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ =>
    routeB_occurrenceFourier_allocation_eq_fixedCut D g j R col q a.val owner

/-- The signed finite matching sum with the two fast blocks exchanged.
The source test is fixed in its original order. -/
@[expose] noncomputable def routeB_scalarDegreeOwnerExchangedSum
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (R : SelectedPlaneWords)
    (col : Colour) (q : ReferenceSamplingPlane) {n : ℕ}
    (d : Fin (n+1) → ℕ) (owner : Fin 2 → Fin (n+1)) : ℂ :=
  let p : ReferenceSamplingPlane := (2 * Real.pi)⁻¹ • q
  let k : Fin 0 ⊕ Fin 2 → ReferenceSamplingPlane := Sum.elim Fin.elim0 ![p,-p]
  ∑ a : {a : SourceRGVacuumColorDatum (n+1) // a.degree = d},
    ∑ l : {legs : ∀ v, Fin (a.val.degree v + 2) → SelectedPlaneLeg //
        ∀ v k, (legs v k).1.2 = a.val.color v k},
      let s := (packet9RouteBVacuumShapeFibreEquiv a.val owner l).val
      let A := exchangedFamily (selectedPlaneOccurrenceFamily s)
      selectedPlaneOccurrenceFactor s * (A.wickSign * ∑ σ,
        planeRoutedReadoutTerm D g j A (exchangedPick s.pick) 0
          (selectedPlaneWhiteColour s) (selectedPlaneBlackColour s)
          (fun v k => selectedPlaneDirections (s.legs v k)) s.sourceSlots
          (selectedPlaneVertexInput s R col) k σ)

/-- The grouped scalar Fourier sum has the finite exchanged matching form
at the actual neutral test momenta. -/
theorem routeB_occurrenceFourier_degreeOwner_eq_exchangedSum
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (R : SelectedPlaneWords)
    (col : Colour) (q : ReferenceSamplingPlane) {n : ℕ}
    (d : Fin (n+1) → ℕ) (owner : Fin 2 → Fin (n+1))
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (hFin : ∀ (s : SelectedP180ScalarShape) v,
      IsFiniteMeasure (selectedPlaneVertexInput s R col v).variation)
    (hInt : ∀ s : SelectedP180ScalarShape, routeBReceiverHistoryIntegrable D g j R s col) :
    let key (s : SelectedP180ScalarShape) :
        Σ a : ℕ, SourceRGVacuumColorDatum (a+1) × (Fin 2 → Fin (a+1)) :=
      ⟨s.r, packet9RouteBVacuumDatum s, fun l => (s.sourceSlots l).1⟩
    let A := {a : SourceRGVacuumColorDatum (n+1) × (Fin 2 → Fin (n+1)) //
      (a.1.degree,a.2) = (d,owner)}
    let scale := ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2
    (∑' a : A, ∑' o : {o : SelectedP180ShapeHistory // key o.1 = ⟨n,a.val⟩},
      scale * ∫ᵛ x, packet8ForwardPhase q (displacement D x)
        ∂[ContinuousLinearMap.mul ℝ ℂ;
          selectedP180PlaneOccurrenceTerm D g j R col (.inr 1) o.val]) =
      scale * routeB_scalarDegreeOwnerExchangedSum D g j R col q d owner := by
  classical
  intro key A scale
  refine (routeB_occurrenceFourier_degreeOwner_eq_fixedCuts D g j R col q d owner).trans ?_
  unfold routeB_scalarDegreeOwnerExchangedSum
  refine congrArg (scale * ·) (Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun l _ => ?_)
  let s : SelectedP180ScalarShape := (packet9RouteBVacuumShapeFibreEquiv a.val owner l).val
  let (v : Fin (s.r+1)) : IsFiniteMeasure (selectedPlaneVertexInput s R col v).variation := hFin s v
  let p : ReferenceSamplingPlane := (2 * Real.pi)⁻¹ • q
  let k : Fin 0 ⊕ Fin 2 → ReferenceSamplingPlane := Sum.elim Fin.elim0 ![p,-p]
  have hk : ∑ v, k v = 0 := by simp [k, Fintype.sum_sum_type, Fin.sum_univ_two]
  have h := routeB_vacuumFourier_at_exchanged_cut D g j hz s R col (.inr 1) k hk (hInt s)
  simpa only [k, p, routeB_scalarRetainedTest_eq_forwardPhase] using h

/-- The finite scalar regrouping gives the connected-order Fourier
transport consumed by the prepared allocation comparison. -/
theorem routeB_scalarOrderTransport_of_exchangedRegroup
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j n : ℕ) (R B : SelectedPlaneWords)
    (col : Colour) (q : ReferenceSamplingPlane)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (hFin : ∀ W ∈ ({R, B} : Set SelectedPlaneWords), ∀ (s : SelectedP180ScalarShape) v,
      IsFiniteMeasure (selectedPlaneVertexInput s W col v).variation)
    (hInt : ∀ W ∈ ({R, B} : Set SelectedPlaneWords), ∀ s : SelectedP180ScalarShape,
      routeBReceiverHistoryIntegrable D g j W s col) :
    let A := SourceRGVacuumColorDatum (n+1) × (Fin 2 → Fin (n+1))
    let key (o : SelectedP180ShapeHistory) :
        Σ a : ℕ, SourceRGVacuumColorDatum (a+1) × (Fin 2 → Fin (a+1)) :=
      ⟨o.1.r, packet9RouteBVacuumDatum o.1, fun l => (o.1.sourceSlots l).1⟩
    let test (W : SelectedPlaneWords) (o : SelectedP180ShapeHistory) :=
      ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 * ∫ᵛ x, packet8ForwardPhase q (displacement D x)
        ∂[ContinuousLinearMap.mul ℝ ℂ;
          selectedP180PlaneOccurrenceTerm D g j W col (.inr 1) o]
    Summable (fun o : {o : SelectedP180ShapeHistory // o.1.r = n} => test R o.val) →
    Summable (fun a : A => ∑' o : {o // key o = ⟨n,a⟩}, test B o.val) →
    (hRegroup : ∀ (d : Fin (n+1) → ℕ) (owner : Fin 2 → Fin (n+1)),
      routeB_scalarDegreeOwnerExchangedSum D g j R col q d owner =
        routeB_scalarDegreeOwnerExchangedSum D g j B col q d owner) →
    (∑' o : {o : SelectedP180ShapeHistory // o.1.r = n}, test R o.val) =
      ∑' a : A, ∑' o : {o // key o = ⟨n,a⟩}, test B o.val := by
  intro A key test hR hB hRegroup
  refine routeB_scalarOrderTransport_of_groupedTransport n (test R) (test B) hR hB ?_
  intro d owner
  have hR' := routeB_occurrenceFourier_degreeOwner_eq_exchangedSum D g j R col q d owner
    hz (hFin R (by simp)) (hInt R (by simp))
  have hB' := routeB_occurrenceFourier_degreeOwner_eq_exchangedSum D g j B col q d owner
    hz (hFin B (by simp)) (hInt B (by simp))
  exact hR'.trans ((congrArg (((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 * ·)
    (hRegroup d owner)).trans hB'.symm)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
