-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceQuadraticCarryContactSum
public import TiltedIsing.Impl.RG.RouteBReferenceContractedContactSum

/-! # The grouped quadratic series on the native ordinary contact table -/

public section

open MeasureTheory Set
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The full grouped quadratic contact has the native undivided value.
The pairless and contracted summation arguments use the same incoming
spatial price and hold on the native selected chart. -/
theorem packet9RouteB_groupedQuadratic_hasSum_nativeContact
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∃ θ > 0, ∃ Γ ≥ 1, ∀ (i : W.weights × DressedSourceParameter s.val b)
      (g : ℝ) (j : ℕ) (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 16 * Real.sqrt Γ ≤ ρ →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 →
      ∀ {I : Fin 2 → Type} [Countable (I 0)] (L : NativePositionWordLabels I)
        (Y : NativePositionWords L) (U : SelectedPlaneWords)
        (hd : ∀ t k, (L.directions 0 t k).length ≤ 2),
      let tag := nativePositionGroupedWordIndex L hd
      let x (q : SelectedScalarInputWord) (t : {t // tag t = q}) : VM q.1.val 0 :=
        cast (congrArg (fun q : SelectedScalarInputWord => VM q.1.val 0) t.property) (Y 0 t.val)
      let A (t : I 0) := nativePositionPlaneLabelMass κ ρ R (L.directions 0 t) (Y 0 t)
      let Q := Σ r, FiniteWindowGroupedCutIndex r
      let K (q : Q) := finiteWindowGroupedCut q.2.1 q.2.2
      let row (q : Q) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryP D g j) U q.2
      (∀ q, PlaneFlavourNeutral D (K q).colors ∨ row q = 0) →
      (∀ q k l, Integrable (fun x : Pos (K q).degree 0 => ‖x k - x l‖) (row q).variation) →
      (∀ t, PlaneFlavourNeutral D (L.colors 0 t) ∨ Y 0 t = 0) →
      (∀ t k l, Integrable (fun x : Pos (L.degree 0 t) 0 => ‖x k - x l‖) (Y 0 t).variation) →
      (∀ t, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(Y 0 t).variation) < ⊤) →
      (∑' t, A t) < ⊤ → ENNReal.ofReal θ * (∑' t, A t) ≤ 1/2 →
      (∀ q, (∑' t, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(x q t).variation) < ⊤) →
      (∀ q E, MeasurableSet E → HasSum (fun t => x q t E) (U q.1.val 0 q.2 Fin.elim0 E)) →
      (∀ (β : ReceiverLegs 2) a b, Integrable (fun x => ‖x a - x b‖) (U 2 0 β Fin.elim0).variation) →
      ∀ l : (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2),
        HasSum (finiteWindowGroupedPlaneOrdinaryContact D (nativeStepRatio D g j) 1 j U (.inl l))
          (nativePositionShellTaylorContacts L (nativePositionShellGeometryP D g j)
            nativePositionTrimGeometryP (nativeDivisor D g j) 1 Y 0 (.inl l)) := by
  obtain ⟨κ₀,hκ₀,θ,hθ,Γ,hΓ,H⟩ := packet9RouteB_contractedContact_hasSum_of_activity P
  refine ⟨κ₀,hκ₀,θ,hθ,Γ,hΓ,?_⟩
  intro i g j κ ρ hκ hcap hρ D R hz I _ L Y U hd tag x A Q K row hN hm hYN hYM hY hA ha hF hSet hU l
  let lab : NativePositionLocalLabel 0 := .inl l
  let c := finiteWindowGroupedPlaneOrdinaryContact D (nativeStepRatio D g j) 1 j U lab
  let positive : Set Q := {q | 0 < (K q).pairs}
  let e : positive ≃ Σ r, Σ p : Fin (r+1) → SelectedScalarInputWord, ContractedCut p :=
    { toFun := fun q => ⟨q.val.1,q.val.2.1,⟨q.val.2.2,q.property⟩⟩
      invFun := fun q => ⟨⟨q.1,q.2.1,q.2.2.val⟩,q.2.2.property⟩
      left_inv := by rintro ⟨⟨r,p,b⟩,hb⟩; rfl
      right_inv := by rintro ⟨r,p,b⟩; rfl }
  have hPos := H i g j κ ρ hκ hcap hρ hz L Y U hd lab (Or.inr rfl) hY hA ha hF hSet
  obtain ⟨v,hNeg,hCarry⟩ := packet9RouteB_quadraticCarry_have_common_contact_sums L Y hd D g j U
    R κ (by dsimp [R]; positivity) hκ hN hm hYN hYM hF hSet hU l
  have hCutSeries := nativePositionPlaneOrdinaryShellContact_eq_cutSeries
    L (nativePositionShellGeometryP D g j) lab Y (nativeDivisor D g j)
  change HasSum c (nativePositionShellTaylorContacts L (nativePositionShellGeometryP D g j)
    nativePositionTrimGeometryP (nativeDivisor D g j) 1 Y 0 lab)
  rw [hCutSeries, hCarry.tsum_eq]
  have hPos' := e.hasSum_iff.mpr hPos
  simpa only [add_comm] using (hPos'.add_compl (s := positive) hNeg)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
