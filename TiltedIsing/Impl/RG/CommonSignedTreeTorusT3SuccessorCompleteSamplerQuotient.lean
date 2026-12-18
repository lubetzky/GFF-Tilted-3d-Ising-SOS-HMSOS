-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorCompleteSamplerAtoms
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorQuotientRecursion
import Mathlib.Tactic

/-! # The complete singleton row in the native quotient coefficient -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

private theorem absoluteSitePhase_ne_zero (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (α : Fin 4) (x : ℤ × ℤ) : absoluteSitePhase τ α x ≠ 0 := by
  unfold absoluteSitePhase
  split_ifs <;> first
    | exact inv_ne_zero (AddChar.val_isUnit _ _).ne_zero
    | exact (AddChar.val_isUnit _ _).ne_zero

/-- The complete singleton row and its prescribed local give the exact
raw receiving coefficient of the primitive. The lift may be the original
emission site on either side of a period. Its two phase factors convert
the primitive from absolute to quotient units before the upper child
reads the receiving coefficient. -/
theorem singletonQuotientReceiving_eq_preparedSiteSlots {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (e : CoefficientRgEdge) (α : Fin 2 → Fin 4)
    (X : Fin 2 → ℤ × ℤ) (y : Fin 2 → Q[T]) :
    let D := physicalNativeShellChart A
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let τ := G.flavorTwist D
    let x b := X b - anchor e
    let receive := singletonReceivingCoefficient G A k z e α y
    (∏ b, absoluteSitePhase τ (α b) (X b))⁻¹ *
      (receive (fun q => singletonSampledRemainder D.shell k α q x) + receive (fun _ => 1)) =
      ∏ b, physicalT3PreparedSiteSlot G A k z
        ((α b, JetMultiIndex.zero), QuotientAddGroup.mk (X b)) (y b) := by
  intro D τ x receive
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  rw [show receive (fun q => singletonSampledRemainder D.shell k α q x) +
      receive (fun _ => 1) = receive (fun q => jetSymbolPhase α q x) by
    simpa only [D, receive] using singletonReceivingCoefficient_sampled_add_local G A k z e α x y]
  have hSlots := singletonReceivingCoefficient_eq_siteSlots G A k z e α
    (fun _ => JetMultiIndex.zero) x y
  simp only [x, sub_add_cancel, jetWordMultiplier, jetLegMultiplier_zero, Finset.prod_const_one,
    mul_one] at hSlots
  rw [show receive (fun q => jetSymbolPhase α q x) = _ from hSlots, ← mul_assoc,
    inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun b _ => absoluteSitePhase_ne_zero τ (α b) (X b)),
    one_mul]

/-- Evaluate the degree-two receiving factor using the complete sampled
row when the outgoing primitive is zero-jet. Positive-jet words keep
their carry. The quotient section supplies the absolute lift used in
the charged Fourier test. -/
@[expose] noncomputable def singletonQuotientReceiving {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (e : CoefficientRgEdge)
    (u : Fin 2 → JetLeg × Q[T]) (y : Fin 2 → Q[T]) : ℂ :=
  if ∀ b, (u b).1.2 = JetMultiIndex.zero then
    let D := physicalNativeShellChart A
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let τ := G.flavorTwist D
    let α b := (u b).1.1
    let X b := (u b).2.out
    let x b := X b - anchor e
    let receive := singletonReceivingCoefficient G A k z e α y
    (∏ b, absoluteSitePhase τ (α b) (X b))⁻¹ *
      (receive (fun q => singletonSampledRemainder D.shell k α q x) + receive (fun _ => 1))
  else
    ∏ b, physicalT3PreparedSiteSlot G A k z (u b) (y b)

/-- Singleton preparation can be substituted at every degree-two
receiving slot of the native contraction before exterior evaluation. -/
theorem singletonQuotientReceiving_eq_siteSlots {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (e : CoefficientRgEdge) (u : Fin 2 → JetLeg × Q[T])
    (y : Fin 2 → Q[T]) :
    singletonQuotientReceiving G A k z e u y =
      ∏ b, physicalT3PreparedSiteSlot G A k z (u b) (y b) := by
  unfold singletonQuotientReceiving
  split
  · rename_i h
    rw [singletonQuotientReceiving_eq_preparedSiteSlots]
    apply Finset.prod_congr rfl
    intro b _
    have hWord : (((u b).1.1, JetMultiIndex.zero),
        (QuotientAddGroup.mk (u b).2.out : Q[T])) = u b := by
      refine Prod.ext (Prod.ext rfl (h b).symm) ?_
      exact Quotient.out_eq (u b).2
    rw [hWord]
  · rfl

private theorem singletonReceiving_cast {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (e : CoefficientRgEdge) {d : ℕ} (h : d = 2)
    (u : Fin d → JetLeg × Q[T]) (y : Fin d → Q[T]) :
    singletonQuotientReceiving G A k z e (u ∘ Fin.cast h.symm) (y ∘ Fin.cast h.symm) =
      ∏ b, physicalT3PreparedSiteSlot G A k z (u b) (y b) := by
  subst d
  simpa only [Fin.cast_refl, Function.comp_id] using
    singletonQuotientReceiving_eq_siteSlots G A k z e u y

/-- The singleton branch of the independent coefficient on a native
production window. The finite windows select outgoing primitives and
receivers. The zero-jet bilinear tests the whole row of each selected
primitive and its prescribed local. -/
@[expose] noncomputable def QuotientProductionCutoff.singletonPreparedCoefficient
    {T : RGTorusShape} (F : QuotientProductionCutoff T)
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (g : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ)
    (K : SourceWord → QuotientWord T → ℂ) (e : CoefficientRgEdge) (v : QuotientWord T) : ℂ :=
  ∑ u ∈ F.outgoing, ∑ y ∈ F.receiving,
    (if ⟨F.degree, physicalT3PreparedReceivingWord u y⟩ = v then
      if h : F.degree = 2 then
        singletonQuotientReceiving G A k z e (u ∘ Fin.cast h.symm) (y ∘ Fin.cast h.symm)
      else
        ∏ b, physicalT3PreparedSiteSlot G A k z (u b) (y b)
    else 0) * F.coefficient g K [e] u

/-- The independent complete-row evaluator gives the original raw
coefficient at every child word, with the same degree and receiving
masks. The Wick coefficients are identical since the replacement
acts on the receiving factor of each outgoing primitive. -/
theorem QuotientProductionCutoff.singletonPreparedCoefficient_eq
    {T : RGTorusShape} (F : QuotientProductionCutoff T)
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (g : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ)
    (K : SourceWord → QuotientWord T → ℂ) (e : CoefficientRgEdge) (v : QuotientWord T) :
    F.singletonPreparedCoefficient G A k z g K e v = F.preparedCoefficient G A k z g K [e] v := by
  unfold QuotientProductionCutoff.singletonPreparedCoefficient
    QuotientProductionCutoff.preparedCoefficient QuotientProductionCutoff.receivingWeight
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro y _
  split
  · by_cases h : F.degree = 2
    · rw [dite_eq_left h, singletonReceiving_cast G A k z e h u y]
    · rw [dite_eq_right h]
  · rfl

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

