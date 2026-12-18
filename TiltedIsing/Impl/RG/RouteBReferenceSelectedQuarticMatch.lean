-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceQuarticReceiverMatch

/-! # Quartic matching on the grouped selected reference track -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The generated degree-four Taylor series matches the native stored
quartic at the common field divisor on the selected chart. -/
theorem packet9RouteB_selectedPreparedQuarticLocal_eq
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∃ θ > 0, ∃ Γ ≥ 1, ∀ (i : W.weights × DressedSourceParameter s.val b)
      (g : ℝ) (j : ℕ) (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 16 * Real.sqrt Γ ≤ ρ →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 →
      ∀ {I : Fin 2 → Type} [Countable (I 0)] (L : NativePositionWordLabels I)
        (Y : NativePositionWords L) (U V W : SelectedPlaneWords)
        (hd : ∀ t k, (L.directions 0 t k).length ≤ 2),
      let tag := nativePositionGroupedWordIndex L hd
      let x (q : SelectedScalarInputWord) (t : {t // tag t = q}) : VM q.1.val 0 :=
        cast (congrArg (fun q : SelectedScalarInputWord => VM q.1.val 0) t.property) (Y 0 t.val)
      let A (t : I 0) := nativePositionPlaneLabelMass κ ρ R (L.directions 0 t) (Y 0 t)
      let canonical := nativePositionLocalQuarticColors
      (∀ t, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(Y 0 t).variation) < ⊤) →
      (∑' t, A t) < ⊤ → ENNReal.ofReal θ * (∑' t, A t) ≤ 1/2 →
      (∀ q, (∑' t, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(x q t).variation) < ⊤) →
      (∀ q E, MeasurableSet E → HasSum (fun t => x q t E) (U q.1.val 0 q.2 Fin.elim0 E)) →
      (∀ (β : ReceiverLegs 4) a b, Integrable (fun x => ‖x a - x b‖) (U 4 0 β Fin.elim0).variation) →
      (∀ α μ, ∑ k, μ k = 0 → HasSum (fun q : {q : Σ r, FiniteWindowGroupedCutIndex r //
          (finiteWindowGroupedCut q.2.1 q.2.2).degree = 4} =>
        packet9RouteB_ordinaryCutLocal D g j U q.val
          (cast (congrArg (fun n => Fin n → Bool × Bool) q.property.symm) α)
          (cast (congrArg (fun n => Slots n 0 → Plane) q.property.symm) μ))
        (receiverLocalAction D W Fin.elim0 α μ)) →
      nativePositionShellTaylorContacts L (nativePositionShellGeometryP D g j)
        nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) Y 0 (.inr canonical) =
        nativePositionPrescribedOrdinaryContacts D g (j+1) (.inr canonical) →
      (∀ α μ, receiverLocalAction D V Fin.elim0 α μ =
        ∑ π : Equiv.Perm (Fin 4), (π.sign : ℂ) *
          nativePositionPrescribedOrdinaryContacts D g (j+1) (.inr (α ∘ π))) →
      ∀ (α : Fin 4 → Bool × Bool) (μ : Slots 4 0 → Plane), ∑ k, μ k = 0 →
        receiverLocalAction D V Fin.elim0 α μ =
          receiverLocalAction D (prepared D g (j+1) W) Fin.elim0 α μ := by
  obtain ⟨κ₀,hκ₀,θ,hθ,Γ,hΓ,H⟩ := packet9RouteB_groupedQuartic_hasSum_nativeContact P
  refine ⟨κ₀,hκ₀,θ,hθ,Γ,hΓ,?_⟩
  intro i g j κ ρ hκ hcap hρ D R hz I _ L Y U V W hd tag x A canonical
    hY hA ha hMass hSet hm hRead hContact hV α μ hμ
  have hc : HasSum _ (receiverLocalAction D W Fin.elim0 canonical 0) :=
    packet9RouteB_groupedQuartic_hasSum_of_canonicalRead D g j U _ (hRead canonical 0 (by simp))
  have hNative := H i g j κ ρ hκ hcap hρ hz L Y U hd hY hA ha hMass hSet hm hc.summable
  exact packet9RouteB_preparedQuarticLocal_eq_of_nativeContact L Y D g j U V W α μ
    hNative (hRead α μ hμ) hContact (hV α μ)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
