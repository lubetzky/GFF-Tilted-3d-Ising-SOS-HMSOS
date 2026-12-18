-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeCarryLocal
public import TiltedIsing.Impl.RG.RouteBReferenceNativeCarrySeries
public import TiltedIsing.Impl.Reference.PlaneLabelSum
import all TiltedIsing.Impl.RG.RouteBReferenceSeedOrdinary
import all TiltedIsing.Impl.RG.RouteBReferenceReceiverExteriorAverage
import TiltedIsing.Impl.RG.JetKernelPairingEquivalence
import TiltedIsing.Impl.Reference.W4FirstShellSupportHalf
import Mathlib.Tactic

/-! # The ordinary signed receiver after setwise grouping -/

public section

open Classical MeasureTheory
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem retainedOrdinaryCut_fullSymbol
    {I : Fin 2 → Type*} (L : NativePositionWordLabels I) (Y : NativePositionWords L)
    (hd : ∀ t k, (L.directions 0 t k).length ≤ 2)
    (D : AdaptedInfraredCutoffData) {f : ℕ} (α : Fin f → Fin 4)
    (u : Fin f → ℝ × ℝ) (t : I 0) :
    let γ := planeColourOfLabel D ∘ α
    let μ := planeRetainedMomenta α u
    let β := (nativePositionGroupedWordIndex L hd t).2
    let dirs := L.directions 0 t
    let V := Y 0 t
    packet9RouteB_retainedCutReceiver D γ μ β dirs V +
      packet9RouteB_retainedCutLocal D γ μ β dirs V =
    planeLabelTerm D (L.degree 0) (L.colors 0) (L.directions 0) (Y 0) f t α u := by
  intro γ μ β dirs V
  change ReceiverLegs (L.degree 0 t) at β
  change @packet9RouteB_retainedCutReceiver f (L.degree 0 t) D γ μ β dirs V +
    @packet9RouteB_retainedCutLocal f (L.degree 0 t) D γ μ β dirs V = _
  by_cases h : L.degree 0 t = f
  · subst f
    simp only [packet9RouteB_retainedCutReceiver, packet9RouteB_retainedCutLocal,
      dite_true, cast_eq, planeLabelTerm, Fin.cast_eq_self]
    rw [receiverAlt_singleWord, receiverAlt_singleWord, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← mul_add, ← mul_add, sub_add_cancel]
    have hc : ((fun k => (β k).1) = γ ∘ σ) ↔
        (∀ k, planeColourOfLabel D (α (σ k)) = L.colors 0 t k) := by
      change ((L.colors 0 t) = (planeColourOfLabel D ∘ α) ∘ σ) ↔ _
      simp only [funext_iff, Function.comp_apply]
      exact ⟨fun h k => (h k).symm, fun h k => (h k).symm⟩
    unfold planeColourLeaf
    by_cases hc' : (fun k => (β k).1) = γ ∘ σ
    · rw [ite_eq_left hc', ite_eq_left (hc.mp hc'), one_mul]
      apply congrArg ((σ.sign : ℂ) * ·)
      unfold receiverLeaf planeLatticeLeaf
      congr 1
      funext l
      cases l with
      | inl l => rfl
      | inr l => exact l.elim0
    · rw [ite_eq_right hc', ite_eq_right (mt hc.mpr hc'), zero_mul]
  · simp only [packet9RouteB_retainedCutReceiver, packet9RouteB_retainedCutLocal,
      dite_eq_right h, planeLabelTerm, add_zero]

/-- Grouping the native ordinary plane words by jets and colours preserves their full signed
Fourier series. The sum of the Taylor polynomial and the remainder restores the native symbol. -/
theorem packet9RouteB_groupedOrdinaryFullSymbol_hasSum
    {I : Fin 2 → Type*} [Countable (I 0)] (L : NativePositionWordLabels I)
    (Y : NativePositionWords L) (hd : ∀ t k, (L.directions 0 t k).length ≤ 2)
    (D : AdaptedInfraredCutoffData) (U : SelectedPlaneWords)
    {f : ℕ} (he : Even f) (hf : 0 < f) (α : Fin f → Fin 4)
    (u : Fin f → ℝ × ℝ) (R κ : ℝ) (hr : 0 < R) (hκ : 0 < κ) :
    let tag := nativePositionGroupedWordIndex L hd
    let x (q : SelectedScalarInputWord) (t : {t // tag t = q}) : VM q.1.val 0 :=
      cast (congrArg (fun q : SelectedScalarInputWord => VM q.1.val 0) t.property) (Y 0 t.val)
    (∀ q, (∑' t, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(x q t).variation) < ⊤) →
    (∀ q E, MeasurableSet E → HasSum (fun t => x q t E) (U q.1.val 0 q.2 Fin.elim0 E)) →
    HasSum (fun t => planeLabelTerm D (L.degree 0) (L.colors 0) (L.directions 0) (Y 0) f t α u)
      (receiverAction D U Fin.elim0 (planeColourOfLabel D ∘ α) (planeRetainedMomenta α u)) := by
  intro tag x hMass hSet
  let γ := planeColourOfLabel D ∘ α
  let μ := planeRetainedMomenta α u
  let localTerm := fun (β : ReceiverLegs f) p => receiverLocal D
    (selectedPlaneDirections ∘ β) (U f 0 β Fin.elim0) p
  let fullTerm := fun (β : ReceiverLegs f) p => receiverLeaf D
    (U f 0 β Fin.elim0) (selectedPlaneDirections ∘ β) p
  have hR := packet9RouteB_nativeCarryReceiver_hasSum L Y hd D U he hf γ μ R κ hr hκ hMass hSet
  have hL := packet9RouteB_nativeCarryLocal_hasSum L Y hd D U he hf γ μ R κ hr hκ hMass hSet
  have hFull : receiverAlt γ μ (fun β p => fullTerm β p - localTerm β p) +
      receiverAlt γ μ localTerm = receiverAlt γ μ fullTerm := by
    unfold receiverAlt
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← mul_add, ← Finset.sum_add_distrib]
    apply congrArg ((σ.sign : ℂ) * ·)
    apply Finset.sum_congr rfl
    intro β _
    rw [← mul_add, sub_add_cancel]
  have hSum := hR.add hL
  change HasSum _ (receiverAlt γ μ (fun β p => fullTerm β p - localTerm β p) +
    receiverAlt γ μ localTerm) at hSum
  rw [hFull] at hSum
  exact hSum.congr_fun fun t => (retainedOrdinaryCut_fullSymbol L Y hd D α u t).symm

/-- The sampled ordinary rows read the grouped receiver on the conserved carrier, using
the full signed symbol invariant of the same native ordinary plane words. -/
theorem packet9RouteB_groupedOrdinaryIncoming_of_symbolInv
    {I : Fin 2 → Type*} [Countable (I 0)] (L : NativePositionWordLabels I)
    (Y : NativePositionWords L) (hd : ∀ t k, (L.directions 0 t k).length ≤ 2)
    (D : AdaptedInfraredCutoffData) (U : SelectedPlaneWords)
    (j n : ℕ) (he : Even (n+2)) (α : Fin (n+2) → Fin 4) (u : Fin (n+2) → ℝ × ℝ)
    (R κ : ℝ) (hr : 0 < R) (hκ : 0 < κ)
    {κK ρK sK : ℝ} (hκK : 0 ≤ κK) (hρK : 0 < ρK) (hsK : 0 < sK)
    (K : JetKernel D.shell.p) (hK : K.FiniteAt κK ρK sK) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let c (f : ℕ) := (packet7C3SeedPhysicalFactor D f : ℂ)
    let tag := nativePositionGroupedWordIndex L hd
    let x (q : SelectedScalarInputWord) (t : {t // tag t = q}) : VM q.1.val 0 :=
      cast (congrArg (fun q : SelectedScalarInputWord => VM q.1.val 0) t.property) (Y 0 t.val)
    (∀ q, (∑' t, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(x q t).variation) < ⊤) →
    (∀ q E, MeasurableSet E → HasSum (fun t => x q t E) (U q.1.val 0 q.2 Fin.elim0 E)) →
    PlaneLeafSymbolInv D (L.degree 0) (L.colors 0) (L.directions 0) (Y 0) j c K →
    (∀ k, momentumNorm (D.A (u k)) < 2 * infraredScale D.shell j) →
    (∑ k, infraredPhysicalMomenta D.shell.p α u k) = 0 →
    HasSum (fun y : (Fin (n+2) → JetMultiIndex) × RGAnchoredPositionTuple (n+1) =>
      K.value (n+2) (fun l => (α l,y.1 l)) y.2.val *
        (jetSymbolPhase α u y.2.val * jetWordMultiplier α y.1 u))
      (c (n+2) * receiverAction D U Fin.elim0 (planeColourOfLabel D ∘ α) (planeRetainedMomenta α u)) := by
  intro c tag x hMass hSet hSymbol hBand hTotal
  letI : JetSamplingKernel := jetF54SamplingKernel D
  have hPlane := packet9RouteB_groupedOrdinaryFullSymbol_hasSum L Y hd D U he (by omega)
    α u R κ hr hκ hMass hSet
  have hEq := (hSymbol n α u hBand hTotal).unique (hPlane.mul_left (c (n+2)))
  rw [← hEq]
  exact finiteSymbolHasSum hK hκK hρK hsK n α u

/-- A conserved readout of the grouped ordinary receiver supplies the native signed
symbol invariant. Odd degrees and nonneutral words vanish on both sides. -/
theorem packet9RouteB_nativeOrdinarySymbolInv_of_groupedReadout
    {I : Fin 2 → Type*} [Countable (I 0)] (L : NativePositionWordLabels I)
    (Y : NativePositionWords L) (hd : ∀ t k, (L.directions 0 t k).length ≤ 2)
    (D : AdaptedInfraredCutoffData) (U : SelectedPlaneWords)
    (j : ℕ) (K : JetKernel D.shell.p) (hK : K.ReferenceFlavorNeutral)
    (R κ : ℝ) (hr : 0 < R) (hκ : 0 < κ)
    (hNeutral : ∀ t, PlaneFlavourNeutral D (L.colors 0 t) ∨ Y 0 t = 0) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let c (f : ℕ) := (packet7C3SeedPhysicalFactor D f : ℂ)
    let tag := nativePositionGroupedWordIndex L hd
    let x (q : SelectedScalarInputWord) (t : {t // tag t = q}) : VM q.1.val 0 :=
      cast (congrArg (fun q : SelectedScalarInputWord => VM q.1.val 0) t.property) (Y 0 t.val)
    (∀ q, (∑' t, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(x q t).variation) < ⊤) →
    (∀ q E, MeasurableSet E → HasSum (fun t => x q t E) (U q.1.val 0 q.2 Fin.elim0 E)) →
    (∀ n, Even (n+2) → ∀ (α : Fin (n+2) → Fin 4) (u : Fin (n+2) → ℝ × ℝ),
      (∑ k, referenceFlavorCharge (α k)) = 0 →
      (∀ k, momentumNorm (D.A (u k)) < 2 * infraredScale D.shell j) →
      (∑ k, infraredPhysicalMomenta D.shell.p α u k) = 0 →
      K.symbol (n+1) α u = c (n+2) *
        receiverAction D U Fin.elim0 (planeColourOfLabel D ∘ α) (planeRetainedMomenta α u)) →
    PlaneLeafSymbolInv D (L.degree 0) (L.colors 0) (L.directions 0) (Y 0) j c K := by
  intro c tag x hMass hSet hRead n α u hu hTotal
  by_cases he : Even (n+2)
  · by_cases hα : (∑ k, referenceFlavorCharge (α k)) = 0
    · rw [hRead n he α u hα hu hTotal]
      exact (packet9RouteB_groupedOrdinaryFullSymbol_hasSum L Y hd D U he (by omega)
        α u R κ hr hκ hMass hSet).mul_left (c (n+2))
    · have hRows t := planeLabelTerm_eq_zero_of_not_neutral D (L.degree 0) (L.colors 0)
        (L.directions 0) (Y 0) (n+2) t (hNeutral t) α u hα
      simp only [hRows, hK.symbol_eq_zero α u hα, mul_zero]
      exact hasSum_zero
  · have hRows (t : I 0) : planeLabelTerm D (L.degree 0) (L.colors 0)
        (L.directions 0) (Y 0) (n+2) t α u = 0 := by
      have h : L.degree 0 t ≠ n+2 := fun h => he (h ▸ L.even 0 t)
      exact dite_eq_right h
    have hZ : K.symbol (n+1) α u = 0 :=
      K.symbol_eq_zero_of_not_supported _ _ _ (fun h => he h.2.1)
    simp only [hRows, hZ, mul_zero]
    exact hasSum_zero

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
