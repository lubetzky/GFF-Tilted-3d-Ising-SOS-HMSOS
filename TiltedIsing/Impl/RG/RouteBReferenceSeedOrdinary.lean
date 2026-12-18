-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAllOrderRun
public import TiltedIsing.Impl.RG.RouteBReferenceRestoredOrdinaryBand
public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVLimits
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedOrdinarySeed
import all TiltedIsing.Impl.RG.RouteBReferenceCompactMatchedSeed
import TiltedIsing.Impl.RG.RouteBReferencePinnedUVOrdinaryBudget
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory
import TiltedIsing.Impl.RG.RouteBReferencePinnedNeutral
import TiltedIsing.Impl.Reference.C3SeedFlavorNeutral
import Mathlib.MeasureTheory.Measure.Module
import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryJoinedSeed
import TiltedIsing.Impl.Reference.C3SeedNoReciprocalAlias
import TiltedIsing.Impl.RG.CoefficientRgReferenceMomentumTrim
import TiltedIsing.Impl.RG.JetKernelTreeNormedAlgebra
import TiltedIsing.Impl.Reference.W4B1Neutrality
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickChartScaling
import Mathlib.Tactic

/-! # Ordinary shell-zero Fourier series of the restored Route B seed -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

private theorem finiteSymbolHasSum
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (n : ℕ) (α : Fin (n+2) → Fin 4) (q : Fin (n+2) → ℝ × ℝ) :
    HasSum (fun y : (Fin (n+2) → JetMultiIndex) × RGAnchoredPositionTuple (n+1) =>
      K.value (n+2) (fun i => (α i, y.1 i)) y.2.val *
        (jetSymbolPhase α q y.2.val * jetWordMultiplier α y.1 q))
      (K.symbol (n+1) α q) := by
  let F (m : Fin (n+2) → JetMultiIndex) (x : RGAnchoredPositionTuple (n+1)) :=
    K.value (n+2) (fun i => (α i, m i)) x.val *
      (jetSymbolPhase α q x.val * jetWordMultiplier α m q)
  have hPhase (x : RGAnchoredPositionTuple (n+1)) : ‖jetSymbolPhase α q x.val‖ = 1 := by
    simp [jetSymbolPhase, Complex.norm_exp]
  have hRow (m) : Summable (fun x => ‖F m x‖) := by
    simpa only [F, norm_mul, hPhase, one_mul] using
      (hK.pinned_summable hκ hρ hs n (fun i => (α i, m i))).mul_right ‖jetWordMultiplier α m q‖
  have hSum : Summable (fun y : (Fin (n+2) → JetMultiIndex) × RGAnchoredPositionTuple (n+1) => F y.1 y.2) := by
    apply Summable.of_norm
    apply (Equiv.sigmaEquivProd _ _).summable_iff.mp
    exact (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).2
      ⟨hRow, Summable.of_finite⟩
  have h := hSum.hasSum.prod_fiberwise fun m => (hRow m).of_norm.hasSum
  have hEq : (∑' y : (Fin (n+2) → JetMultiIndex) × RGAnchoredPositionTuple (n+1), F y.1 y.2) =
      K.symbol (n+1) α q := by
    rw [← h.tsum_eq, tsum_fintype]
    simp only [F, JetKernel.symbol, ← tsum_mul_right, mul_assoc, jetSymbolPhase]
  exact hEq ▸ hSum.hasSum

/-- The shell-zero ordinary ordered series has the normalized UV
continuum symbol plus the native quartic and the subtraction of the UV
local readout. The same series vanishes on nonzero reciprocal momentum. -/
theorem packet9RouteBReferenceSeed_hasSum_ordinarySampled
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (n : ℕ) (α : Fin (n+2) → Fin 4) (q : Fin (n+2) → ℝ × ℝ) :
    let D := physicalNativeShellChart A
    let s := infraredScale D.shell 0
    let ζ := 1 + nativeStepRatio D g 0
    let ν (f : ℕ) (a : Fin f → Bool × Bool) :=
      if hf : 2 ≤ f then
        (packet7C3SeedPhysicalFactor D f : ℂ) •
          routeBReferenceUVMeasure D g V f 0 hf Fin.elim0 a (hfin f 0 hf Fin.elim0 a)
      else 0
    let N := packet7C3OrdinaryPhysicalCoefficients D ν
    let J := o4PretrimEndpoint D N
    let K := J.normalize ζ
    let X := routeBOrientedTaylorRun A b g c V hfin
    let L := JetKernel.localize D.shell.p s ⟨0, 0, packet7C3Quartic D g 0⟩
    let Z := packet9RouteBReferenceAllOrderTaylorRun A b g c V hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
    let z := ∑ i, infraredPhysicalMomenta D.shell.p α q i
    let slots := nativeUVC3LatticeSlots (n+2) 0 (by omega)
    V.PinnedViaUV D →
    K.FiniteAt κ ρ s → X.ordinary.FiniteAt κ ρ s →
    Even (n+2) → (∑ i, referenceFlavorCharge (α i)) = 0 →
    (∀ i, momentumNorm (D.A (q i)) < 2 * s) → InfraredReciprocalMomentum z →
    HasSum (fun y : (Fin (n+2) → JetMultiIndex) × RGAnchoredPositionTuple (n+1) =>
      let x := y.2.val ∘ slots.symm ∘ Sum.inl
      Q.sourcePrepared 0 [] (n+2) (fun i => (α i, y.1 i)) x *
        (jetSymbolPhase α q x * jetWordMultiplier α y.1 q))
      (if z = 0 then
        L.symbol (n+1) α q + ζ⁻¹ ^ ((n+2)/2) * o4ContinuumEndpointSymbol N (n+1) α q -
          (JetKernel.localize D.shell.p s (K.localReadout s)).symbol (n+1) α q
        else 0) := by
  classical
  intro D s ζ ν N J K X L Z Q z slots hPin hK hX he hCharge hBand hRec
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hJ : J.ReferenceFlavorNeutral := by
    apply packet7C3PretrimEndpoint_referenceFlavorNeutral_of_chiralitySupport
    intro f a ω ha
    by_cases hf : 2 ≤ f
    · simp only [ν, dite_eq_left hf]
      have hv : routeBReferenceUVMeasure D g V f 0 hf Fin.elim0 a
          (hfin f 0 hf Fin.elim0 a) = 0 := by
        unfold routeBReferenceUVMeasure
        exact referenceUV_sumCoefficients_eq_zero _ _ (fun r => by
          rw [RouteBReferenceOrders.neutral_of_pinnedViaUV hPin f 0 hf Fin.elim0 a ω ha r, smul_zero])
      rw [hv, smul_zero]
    · simp only [ν, dite_eq_right hf]
  have hν (f) (a : Fin f → Bool × Bool) : IsFiniteMeasure (ν f a).variation := by
    by_cases hf : 2 ≤ f
    · have h := routeBReferenceUVMeasure_finite_and_pinned D g V f 0 hf Fin.elim0 a
        (hfin f 0 hf Fin.elim0 a) (fun r => (hPin f 0 hf Fin.elim0 a r).1)
      let := h.1
      simp only [ν, dite_eq_left hf, VectorMeasure.variation_smul]
      infer_instance
    · simp only [ν, dite_eq_right hf, VectorMeasure.variation_zero]
      infer_instance
  have hνPin (f) (hf : 2 ≤ f) (a : Fin f → Bool × Bool) :
      ∀ᵐ x ∂(ν f a).variation, x (.inl ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hf⟩) = 0 := by
    simp only [ν, dite_eq_left hf, VectorMeasure.variation_smul]
    exact Measure.ae_smul_measure ((routeBReferenceUVMeasure_finite_and_pinned D g V f 0 hf Fin.elim0 a
      (hfin f 0 hf Fin.elim0 a) (fun r => (hPin f 0 hf Fin.elim0 a r).1)).2) _
  obtain ⟨hMass, hPinned⟩ := routeB_ordinaryPhysicalSupports D ν hν hνPin
  have hL : L.FiniteAt κ ρ s := JetKernel.localize_finiteAt _ _ _ _ _
  have hInput : Q.sourcePrepared 0 [] = (L.add X.ordinary).value := by
    rw [Q.sourcePrepared_zero_eq_endpoint (by rfl)]
    rfl
  have hSlots (y : RGAnchoredPositionTuple (n+1)) :
      y.val ∘ slots.symm ∘ Sum.inl = y.val := by
    funext l
    have hl : slots.symm (.inl l) = l := by
      apply Fin.ext
      rfl
    exact congrArg y.val hl
  simp only [hInput, hSlots]
  have hSeries := finiteSymbolHasSum (hL.add hX hs.le) hκ.le hρ hs n α q
  suffices hValue : (L.add X.ordinary).symbol (n+1) α q =
      (if z = 0 then
        L.symbol (n+1) α q + ζ⁻¹ ^ ((n+2)/2) * o4ContinuumEndpointSymbol N (n+1) α q -
          (JetKernel.localize D.shell.p s (K.localReadout s)).symbol (n+1) α q
        else 0) by
    rw [← hValue]
    exact hSeries
  by_cases hz : z = 0
  · rw [ite_eq_left hz]
    have h := routeBRestoreInitialOrdinaryQuartic_symbol_of_finitePinned A b g c V hfin
      hκ hρ n α q hBand hz hJ (hMass (n+1)) (hPinned (n+1)) hK hX
    rw [ite_eq_left ⟨he, infraredBalanced_of_flavorCharge_zero α hCharge, hCharge⟩] at h
    exact h
  · rw [ite_eq_right hz]
    letI : JetSamplingKernel := jetF54SamplingKernel D
    have hLX := (JetKernel.localize_exactMomentumSupport D 0 s
      ⟨0, 0, packet7C3Quartic D g 0⟩).add
      (packet7C3SampledOrdinarySeed_exactMomentumSupport_of_flavorNeutral D ν ζ
        hκ hρ hMass hPinned hJ hK hX) hL hX hκ.le hρ hs
    exact not_ne_iff.mp fun hne => hz (hLX (n+1) α q
      ⟨fun i => (momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt D 0 _ (hBand i)).le,
        hRec⟩ hne)

/-- The unsourced component of the pinned family is the ordinary
endpoint, including the full coupling sum. -/
theorem packet9RouteBReferenceSeed_ordinaryEndpoint_eq_selected_of_pinnedViaUV
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (V : RouteBReferenceOrders) :
    let D := packet7C3SelectedChart P i
    (hfin : ∀ f (hf : 2 ≤ f) a, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f 0 hf Fin.elim0 a r).variation Set.univ) ≠ ⊤) →
    V.PinnedViaUV D →
    (fun f (a : Fin f → Bool × Bool) =>
      if hf : 2 ≤ f then (packet7C3SeedPhysicalFactor D f : ℂ) •
        routeBReferenceUVMeasure D g V f 0 hf Fin.elim0 a (hfin f hf a)
      else 0) = selectedOrdinaryUVEndpoint P i g := by
  classical
  intro D hfin hPin
  funext f a
  by_cases hf : 2 ≤ f
  · rw [dite_eq_left hf]
    exact routeB_referenceOrdinaryMeasure_eq_selected_of_orders P i g V f hf a
      (fun r => compact_ordinaryOrders_eq_of_viaUV P i hf a (r+1) _
        (fun E => (hPin f 0 hf Fin.elim0 a (r+1)).2 E))
      (RouteBReferenceOrders.PinnedViaUV.ordinary_zero hPin f hf a) (hfin f hf a)
  · simp only [hf, dite_false, selectedOrdinaryUVEndpoint]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
