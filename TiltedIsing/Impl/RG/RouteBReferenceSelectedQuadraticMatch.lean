-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceQuadraticNativeRegroup
import TiltedIsing.Impl.Reference.PositionContactAmplitudeLimit

/-! # Quadratic cancellation on the selected ordinary reference track -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

local notation "QuadLabel" => (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2)

/-- The prepared generated table has zero quadratic local read after
regrouping its bare and slope contacts on the selected ordinary track. -/
theorem packet9RouteB_selectedPreparedQuadraticLocal_zero
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∃ θ > 0, ∃ Γ ≥ 1, ∀ (i : W.weights × DressedSourceParameter s.val b)
      (g : ℝ) (j : ℕ) (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 16 * Real.sqrt Γ ≤ ρ →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 →
      ∀ {I : Fin 2 → Type} [Countable (I 0)] (L : NativePositionWordLabels I)
        (Y : NativePositionWords L) (U W : SelectedPlaneWords)
        (hd : ∀ t k, (L.directions 0 t k).length ≤ 2),
      let tag := nativePositionGroupedWordIndex L hd
      let x (q : SelectedScalarInputWord) (t : {t // tag t = q}) : VM q.1.val 0 :=
        cast (congrArg (fun q : SelectedScalarInputWord => VM q.1.val 0) t.property) (Y 0 t.val)
      let A (t : I 0) := nativePositionPlaneLabelMass κ ρ R (L.directions 0 t) (Y 0 t)
      let Q := Σ r, FiniteWindowGroupedCutIndex r
      let K (q : Q) := finiteWindowGroupedCut q.2.1 q.2.2
      let row (q : Q) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryP D g j) U q.2
      let C (ζ : ℂ) (l : QuadLabel) := nativePositionShellTaylorContacts L
        (nativePositionShellGeometryP D g j) nativePositionTrimGeometryP (nativeDivisor D g j) ζ
        Y 0 (.inl l)
      (∀ q, PlaneFlavourNeutral D (K q).colors ∨ row q = 0) →
      (∀ q k l, Integrable (fun x : Pos (K q).degree 0 => ‖x k - x l‖) (row q).variation) →
      (∀ t, PlaneFlavourNeutral D (L.colors 0 t) ∨ Y 0 t = 0) →
      (∀ t k l, Integrable (fun x : Pos (L.degree 0 t) 0 => ‖x k - x l‖) (Y 0 t).variation) →
      (∀ t, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(Y 0 t).variation) < ⊤) →
      (∑' t, A t) < ⊤ → ENNReal.ofReal θ * (∑' t, A t) ≤ 1/2 →
      (∀ q, (∑' t, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(x q t).variation) < ⊤) →
      (∀ q E, MeasurableSet E → HasSum (fun t => x q t E) (U q.1.val 0 q.2 Fin.elim0 E)) →
      (∀ (β : ReceiverLegs 2) a b, Integrable (fun x => ‖x a - x b‖) (U 2 0 β Fin.elim0).variation) →
      (∀ (β : ReceiverLegs 2) a b, Integrable (fun x => ‖x a - x b‖) (W 2 0 β Fin.elim0).variation) →
      (∀ l, C (nativeDivisor D g (j+1)) l =
        nativePositionKineticContacts D g (j+1) 0 (.inl l)) →
      ∀ (α : Fin 2 → Bool × Bool) (μ : Slots 2 0 → Plane), ∑ k, μ k = 0 →
      HasSum (fun q : {q : Q // (K q).degree = 2} =>
        packet9RouteB_ordinaryCutLocal D g j U q.val
          (cast (congrArg (fun n => Fin n → Bool × Bool) q.property.symm) α)
          (cast (congrArg (fun n => Slots n 0 → Plane) q.property.symm) μ))
        (receiverLocalAction D W Fin.elim0 α μ) →
      receiverLocalAction D (prepared D g (j+1) W) Fin.elim0 α μ = 0 := by
  obtain ⟨κ₀,hκ₀,θ,hθ,Γ,hΓ,H⟩ := packet9RouteB_groupedQuadratic_hasSum_nativeContact P
  refine ⟨κ₀,hκ₀,θ,hθ,Γ,hΓ,?_⟩
  intro i g j κ ρ hκ hcap hρ D R hz I _ L Y U W hd tag x A Q K row C
    hN hm hYN hYM hY hA ha hF hSet hU hW hContact α μ hμ hRead
  have hc := H i g j κ ρ hκ hcap hρ hz L Y U hd hN hm hYN hYM hY hA ha hF hSet hU
  have hRaw := packet9RouteB_generatedQuadraticLocal_eq_of_cutSums D g j U W α μ hμ (C 1) hN hm hc hRead
  refine packet9RouteB_preparedQuadraticLocal_zero_of_nativeContacts D g (j+1) W α μ
    (C 1) hW hRaw (fun l => ?_)
  have hs : C (nativeDivisor D g (j+1)) l =
      (nativeDivisor D g (j+1))⁻¹ * C 1 l := by
    simpa only [ite_true, show nativePositionLocalWordLabels.degree 0 (.inl l) = 2 from rfl,
      Nat.reduceDiv, pow_one, C] using
      nativePositionShellTaylorContacts_eq_rescale L (nativePositionShellGeometryP D g j)
        nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) Y 0 (.inl l)
  exact hs.symm.trans (hContact l)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
