-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingCharge
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickProjectedScaling
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickRouteCarrier
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingSums
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorHistory
import TiltedIsing.Impl.RG.CoefficientRgReferenceHistorySupport
import TiltedIsing.Impl.RG.JetKernelSymbolContinuity
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import TiltedIsing.Impl.RG.JetKernelPairingEquivalence
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingHistory
import TiltedIsing.Impl.RG.CriticalFlowComplexRealShells
import TiltedIsing.Impl.RG.ReferencePlanarActualSourceShell
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryFinite
import TiltedIsing.Impl.RG.CoefficientRgCurvaturePathInput
import TiltedIsing.Impl.RG.CoefficientRgUniformComplexReferenceShell
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingWindow
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingSlope
import TiltedIsing.Impl.RG.JetKernelOneStepWickRunningIntegration
import TiltedIsing.Impl.RG.CoefficientRgReferenceTaylorPhases
import TiltedIsing.Impl.RG.JetKernelQuarticReadoutAssembly
import all TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingInput
import all TiltedIsing.Impl.RG.CoefficientRgComplexReferenceWickSymmetry
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickProjectedPhase
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickAdaptedLines
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickSymbolPhase
import TiltedIsing.Impl.RG.CoefficientRgReferenceQuarticSymbolPhase
import Mathlib.Tactic

/-! # Determinant scaling of the physical reference beta

At a single small normalized activity, the signed pre-trim symbols on the
moving and base charts satisfy the routed Wick determinant identity. The base
history also preserves the adapted quarter-turn through each subtraction.
The plus-flavor complex Dirac slope then identifies the real scalar readouts,
and the causal normalization transports the constant-history beta.

The routed integral, projected scaling, and phase identities are supplied by
the corresponding Wick modules.
-/

public section

open scoped BigOperators Topology ENNReal
namespace TiltedIsing.Impl.RG

/-
Proof dependency (CoefficientRgReferenceWickDeterminant.lean, the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). The exact signature below
records the imported theorem used in the active-momentum specialization.

theorem coefficientRgReferenceWickRoutedIntegral_detScaling_of_vertices
    (D D₀ : AdaptedInfraredCutoffData) (hs : D.shell.dStar = D₀.shell.dStar)
    (hχ : D.shell.chi = D₀.shell.chi) (z : ℕ → ℂ) (j : ℕ)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 1)))
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) (α : Fin (n + 1) → Fin 4)
    (u : Fin (n + 1) → ℝ × ℝ) (hα : ∑ i, referenceFlavorCharge (α i) = 0)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2) (heven : ∀ v, Even (d v))
    (K : Fin r → JetKernel D.shell.p) (K₀ : Fin r → JetKernel D₀.shell.p)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    (hK : ∀ v, (K v).ReferenceFlavorNeutral) (hK₀ : ∀ v, (K₀ v).ReferenceFlavorNeutral) :
    let T := D₀.A.trans D.A.symm
    let Δ := (|LinearMap.det D.A.toLinearEquiv.toLinearMap| /
      |LinearMap.det D₀.A.toLinearEquiv.toLinearMap| : ℝ)
    let b := Fin.append (Fin.append (fun e => jetBlackLabel (w (σ.symm e)))
      (fun e => jetWhiteLabel (w e))) α
    let slot (v : Fin r) (i : Fin (d v + 2)) := A.routedSlotsEquiv d hd ⟨v, i⟩
    (∀ hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤,
      (∑ i, infraredPhysicalMomenta D₀.shell.p α u i) = 0 →
      let G := diracWickConnectedIncidence (A.owner (Fin.natAdd (q + q) 0))
        A.blackVertex A.whiteVertex σ hc
      let a := A.wickCenterCharges σ D₀.shell.p w α u
      ∀ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
        let t := referenceWickAngularMomentum ∘ G.routeMomenta a k
        let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
        (∀ e, criticalComplexShells D₀ z true j (w e) (t e) ≠ 0) →
        ∀ v, mask v (b ∘ slot v) →
          (K v).symbol (d v + 1) (b ∘ slot v) (T ∘ ℓ ∘ slot v) =
            (Δ : ℂ) ^ (d v / 2) * (K₀ v).symbol (d v + 1) (b ∘ slot v) (ℓ ∘ slot v)) →
    coefficientRgReferenceWickRoutedIntegral D z j A σ w α (T ∘ u) d hd K mask =
      (Δ : ℂ) ^ ((n - 1) / 2) *
        coefficientRgReferenceWickRoutedIntegral D₀ z j A σ w α u d hd K₀ mask
-/
private theorem x110ReferenceRoutedIntegral_of_adaptedSymbols
    (D D₀ : AdaptedInfraredCutoffData) (hs : D.shell.dStar = D₀.shell.dStar)
    (hχ : D.shell.chi = D₀.shell.chi) (z : ℕ → ℂ) (j : ℕ)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 1)))
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) (α : Fin (n + 1) → Fin 4)
    (u : Fin (n + 1) → ℝ × ℝ) (hα : ∑ i, referenceFlavorCharge (α i) = 0)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2) (heven : ∀ v, Even (d v))
    (K : Fin r → JetKernel D.shell.p) (K₀ : Fin r → JetKernel D₀.shell.p)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    (hK : ∀ v, (K v).ReferenceFlavorNeutral) (hK₀ : ∀ v, (K₀ v).ReferenceFlavorNeutral)
    (hu : ∀ i, momentumNorm (D₀.A (u i)) ≤ 2 * infraredScale D₀.shell j)
    (huPhys : ∀ i, momentumNorm (u i) ≤ jetEnlargedSamplingRadius D₀ j)
    (hline : ∀ w t, criticalComplexShells D₀ z true j w t ≠ 0 →
      momentumNorm (D₀.A t) ≤ 2 * infraredScale D₀.shell j)
    (hlinePhys : ∀ w t, criticalComplexShells D₀ z true j w t ≠ 0 →
      momentumNorm t ≤ jetEnlargedSamplingRadius D₀ j) :
    let T := D₀.A.trans D.A.symm
    let Δ : ℝ := |D.A.toLinearEquiv.toLinearMap.det| / |D₀.A.toLinearEquiv.toLinearMap.det|
    (∀ v m (b : Fin (m + 1) → Fin 4) (p : Fin (m + 1) → ℝ × ℝ),
      (∀ i, momentumNorm (D₀.A (p i)) ≤ 2 * infraredScale D₀.shell j) →
      (∑ i, infraredPhysicalMomenta D₀.shell.p b p i) = 0 →
      (∑ i, referenceFlavorCharge (b i)) = 0 →
      (K v).symbol m b (T ∘ p) = (Δ : ℂ) ^ ((m - 1) / 2) * (K₀ v).symbol m b p) →
    coefficientRgReferenceWickRoutedIntegral D z j A σ w α (T ∘ u) d hd K mask =
      (Δ : ℂ) ^ ((n - 1) / 2) *
        coefficientRgReferenceWickRoutedIntegral D₀ z j A σ w α u d hd K₀ mask := by
  classical
  intro T Δ hvertex
  apply coefficientRgReferenceWickRoutedIntegral_detScaling_of_vertices D D₀ hs hχ z j
    A σ w α u hα d hd heven K K₀ mask hK hK₀
  intro hc hzero G a k t ℓ hactive v _
  let b := Fin.append (Fin.append (fun e => jetBlackLabel (w (σ.symm e)))
    (fun e => jetWhiteLabel (w e))) α
  let slot (v : Fin r) (i : Fin (d v + 2)) := A.routedSlotsEquiv d hd ⟨v, i⟩
  change (K v).symbol (d v + 1) (b ∘ slot v) (T ∘ ℓ ∘ slot v) =
    (Δ : ℂ) ^ (d v / 2) * (K₀ v).symbol (d v + 1) (b ∘ slot v) (ℓ ∘ slot v)
  by_cases hb : (∑ i, referenceFlavorCharge ((b ∘ slot v) i)) = 0
  · have hv : (∑ i, infraredPhysicalMomenta D₀.shell.p (b ∘ slot v) (ℓ ∘ slot v) i) = 0 :=
      (A.wickWord_carrier_of_routeMomenta (A.owner (Fin.natAdd (q + q) 0))
        σ hc D₀.shell.p w α u d hd hzero huPhys k (fun e => hlinePhys _ _ (hactive e)) v).2
    have hℓ (i : Fin (q + q + (n + 1))) :
        momentumNorm (D₀.A (ℓ i)) ≤ 2 * infraredScale D₀.shell j := by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · refine Fin.addCases (fun e => ?_) (fun e => ?_) i
        · simpa only [ℓ, Fin.append_left, Function.comp_apply] using
            hline _ _ (hactive (σ.symm e))
        · simpa only [ℓ, Fin.append_left, Fin.append_right] using hline _ _ (hactive e)
      · simpa only [ℓ, Fin.append_right] using hu i
    have hm := hvertex v (d v + 1) (b ∘ slot v) (ℓ ∘ slot v)
      (fun i => hℓ (slot v i)) hv hb
    simpa only [Nat.add_sub_cancel] using hm
  · rw [(hK v).symbol_eq_zero _ _ hb, (hK₀ v).symbol_eq_zero _ _ hb, mul_zero]

private theorem x110EnlargedRadius_of_adaptedRadius
    (D : AdaptedInfraredCutoffData) (j : ℕ) (u : ℝ × ℝ)
    (hu : momentumNorm (D.A u) ≤ 2 * infraredScale D.shell j) :
    momentumNorm u ≤ jetEnlargedSamplingRadius D j := by
  let v : ℂ := ⟨u.1, u.2⟩
  have h := jetAdaptedLowRegion_subset_enlargedBall D j (show v ∈ jetAdaptedLowRegion D j from hu)
  rw [Metric.mem_closedBall, dist_zero_right] at h
  simpa only [v, ← jetKernelOneStep_momentumNorm] using h

private theorem x110Carrier_of_adapted_and_exact
    (D : AdaptedInfraredCutoffData) (j : ℕ) {n : ℕ}
    (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ)
    (hu : ∀ i, momentumNorm (D.A (u i)) ≤ 2 * infraredScale D.shell j)
    (hzero : (∑ i, infraredPhysicalMomenta D.shell.p α u i) = 0) :
    JetPhysicalCarrier D.shell.p (jetEnlargedSamplingRadius D j) α u :=
  ⟨fun i => x110EnlargedRadius_of_adaptedRadius D j _ (hu i),
    hzero ▸ (show InfraredReciprocalMomentum (0 : ℝ × ℝ) from ⟨0, 0, by ext <;> simp⟩)⟩

private def x110SymbolTransport
    (D D₀ : AdaptedInfraredCutoffData) (j : ℕ) (V : JetKernel D.shell.p) (V₀ : JetKernel D₀.shell.p) :
    Prop :=
  let T := D₀.A.trans D.A.symm
  let Δ : ℝ := |D.A.toLinearEquiv.toLinearMap.det| / |D₀.A.toLinearEquiv.toLinearMap.det|
  ∀ n (α : Fin (n + 1) → Fin 4) (u : Fin (n + 1) → ℝ × ℝ),
    (∀ i, momentumNorm (D₀.A (u i)) ≤ 2 * infraredScale D₀.shell j) →
    (∑ i, infraredPhysicalMomenta D₀.shell.p α u i) = 0 →
    (∑ i, referenceFlavorCharge (α i)) = 0 →
    V.symbol n α (T ∘ u) = (Δ : ℂ) ^ ((n - 1) / 2) * V₀.symbol n α u

private theorem x110ReferenceColorDatum_of_adaptedSymbols
    (D D₀ : AdaptedInfraredCutoffData) (hs : D.shell.dStar = D₀.shell.dStar)
    (hχ : D.shell.chi = D₀.shell.chi) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r : ℕ} (d : JetKernelOneStepColorDatum r)
    {κ ρ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true j))
      κ s c₁ cΓ)
    (S₀ : JetKernelTreeShellControl (sourceRGShellPairing D₀ (criticalComplexShells D₀ z true j))
      κ s c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (V : JetKernel D.shell.p) (V₀ : JetKernel D₀.shell.p)
    (hF : V.FiniteAt κ ρ s) (hF₀ : V₀.FiniteAt κ ρ s)
    (hN : V.ReferenceFlavorNeutral) (hN₀ : V₀.ReferenceFlavorNeutral)
    (hE : V.ExactMomentumSupport (jetEnlargedSamplingRadius D j))
    (hE₀ : V₀.ExactMomentumSupport (jetEnlargedSamplingRadius D₀ j))
    (hline : ∀ w t, criticalComplexShells D₀ z true j w t ≠ 0 →
      momentumNorm (D₀.A t) ≤ 2 * infraredScale D₀.shell j)
    (hV : x110SymbolTransport D D₀ j V V₀) :
    x110SymbolTransport D D₀ j
      (JetKernel.oneStepColorContraction (sourceRGShellPairing D (criticalComplexShells D z true j)) r d
        (fun _ => V))
      (JetKernel.oneStepColorContraction (sourceRGShellPairing D₀ (criticalComplexShells D₀ z true j)) r d
        (fun _ => V₀)) := by
  classical
  let : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
  unfold x110SymbolTransport
  intro T Δ n α u hu hzero hα
  let mask (v : Fin r) (b : Fin (d.degree v + 2) → Fin 4) : Prop :=
    ∀ i, (b i).val % 2 = 0 ↔ d.color v i = true
  have hmask :
      (fun (v : Fin r) (c : Fin (d.family.words v).length → JetLeg) =>
        mask v (fun i => (c (Fin.cast (d.length v).symm i)).1)) = d.mask := by
    funext v c
    apply propext
    exact (finCongr (d.length v).symm).forall_congr_left
  have hcarrier₀ := x110Carrier_of_adapted_and_exact D₀ j α u hu hzero
  have hcarrier : JetPhysicalCarrier D.shell.p (jetEnlargedSamplingRadius D j) α (T ∘ u) := by
    apply x110Carrier_of_adapted_and_exact
    · intro i
      have h : infraredScale D.shell j = infraredScale D₀.shell j := by
        unfold infraredScale
        rw [hs]
      simpa only [T, Function.comp_apply, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.apply_symm_apply, h] using hu i
    · have hN₁ := referenceWordMomentum_eq_zero_of_flavorNeutral D.shell.p
        (fun i => (α i, JetMultiIndex.zero)) hα
      have hN₂ := referenceWordMomentum_eq_zero_of_flavorNeutral D₀.shell.p
        (fun i => (α i, JetMultiIndex.zero)) hα
      rw [jetPhysicalMomentum_sum, hN₂, zero_add] at hzero
      rw [jetPhysicalMomentum_sum, hN₁, zero_add]
      have h : jetQuasiMomentum α (T ∘ u) = T (jetQuasiMomentum α u) := by
        simp only [jetQuasiMomentum, Function.comp_apply, map_sum, map_smul]
      rw [h, hzero, map_zero]
  let g := sourceRGShellPairing D (criticalComplexShells D z true j)
  let g₀ := sourceRGShellPairing D₀ (criticalComplexShells D₀ z true j)
  have hmasked {e : ℕ} (A : GaussianOccurrenceFamily (Fin r) (d.pairs + d.pairs + e))
      (he : 2 ≤ e) (ht : ∀ v, (A.words v).length = d.degree v + 2) :
      (JetKernel.oneStepMaskedContraction g A he (fun v => (ht v).symm ▸ d.even v)
        (fun v c => mask v (fun i => (c (Fin.cast (ht v).symm i)).1)) (fun _ => V)).symbol n α (T ∘ u) =
        (Δ : ℂ) ^ ((n - 1) / 2) *
        (JetKernel.oneStepMaskedContraction g₀ A he (fun v => (ht v).symm ▸ d.even v)
          (fun v c => mask v (fun i => (c (Fin.cast (ht v).symm i)).1)) (fun _ => V₀)).symbol n α u := by
    by_cases hen : e = n + 1
    · subst e
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      refine JetKernel.oneStepMaskedContraction_scaling_of_routedIntegrals
        D D₀ z j hz A (fun v => (ht v).symm ▸ d.even v) d.degree ht
        (fun _ => V) (fun _ => V₀) mask S S₀ hκ hρ (fun _ => hF) (fun _ => hF₀)
        (fun _ => hE) (fun _ => hE₀) α (T ∘ u) u hcarrier hcarrier₀ _ ?_
      intro π σ w
      have hα' : ∑ i, referenceFlavorCharge ((α ∘ π) i) = 0 :=
        (Equiv.sum_comp π (fun i => referenceFlavorCharge (α i))).trans hα
      exact x110ReferenceRoutedIntegral_of_adaptedSymbols D D₀ hs hχ z j A σ w (α ∘ π)
        (u ∘ π) hα' d.degree ht (fun v => by obtain ⟨k, hk⟩ := d.even v; exact ⟨k - 1, by omega⟩)
        (fun _ => V) (fun _ => V₀) mask (fun _ => hN) (fun _ => hN₀)
        (fun i => hu (π i)) (fun i => hcarrier₀.1 (π i)) hline
        (fun w t ht => x110EnlargedRadius_of_adaptedRadius D₀ j _ (hline w t ht))
        (fun _ => hV)
    · simp only [JetKernel.symbol, JetKernel.oneStepMaskedContraction, JetKernel.oneStepSector,
        dite_eq_right (Ne.symm hen), zero_mul, tsum_zero, Finset.sum_const_zero, mul_zero]
  unfold JetKernel.oneStepColorContraction
  rw [← hmask]
  exact hmasked d.family d.nonconstant d.length

private theorem x110ReferenceStep_of_adaptedSymbols
    (D D₀ : AdaptedInfraredCutoffData) (hs : D.shell.dStar = D₀.shell.dStar)
    (hχ : D.shell.chi = D₀.shell.chi) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {κ ρ s c₁ cΓ x : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true j))
      κ s c₁ cΓ)
    (S₀ : JetKernelTreeShellControl (sourceRGShellPairing D₀ (criticalComplexShells D₀ z true j))
      κ s c₁ cΓ)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel D.shell.p) (V₀ : JetKernel D₀.shell.p)
    (hx : 0 ≤ x) (hsmall : c₁ / cΓ * x ≤ 1)
    (hF : V.normAt κ ρ s ≤ ENNReal.ofReal x) (hF₀ : V₀.normAt κ ρ s ≤ ENNReal.ofReal x)
    (hN : V.ReferenceFlavorNeutral) (hN₀ : V₀.ReferenceFlavorNeutral)
    (hE : V.ExactMomentumSupport (jetEnlargedSamplingRadius D j))
    (hE₀ : V₀.ExactMomentumSupport (jetEnlargedSamplingRadius D₀ j))
    (hline : ∀ w t, criticalComplexShells D₀ z true j w t ≠ 0 →
      momentumNorm (D₀.A t) ≤ 2 * infraredScale D₀.shell j)
    (hV : x110SymbolTransport D D₀ j V V₀) :
    x110SymbolTransport D D₀ j
      (sourceRGGaussianStep D (criticalComplexShells D z true) j V)
      (sourceRGGaussianStep D₀ (criticalComplexShells D₀ z true) j V₀) := by
  unfold x110SymbolTransport
  intro T Δ n α u hu hzero hα
  cases n with
  | zero =>
    have hz' {P : Fin 2 → ℝ × ℝ} (K : JetKernel P) (q : Fin 1 → ℝ × ℝ) :
        K.symbol 0 α q = 0 :=
      K.symbol_eq_zero_of_not_supported 0 α q (by intro h; have := h.1; omega)
    rw [hz', hz', mul_zero]
  | succ m =>
    have hdatum {r : ℕ} (d : JetKernelOneStepColorDatum r) :=
      x110ReferenceColorDatum_of_adaptedSymbols D D₀ hs hχ z j hz d S S₀ hκ hρ V V₀
        (hF.trans_lt ENNReal.ofReal_lt_top) (hF₀.trans_lt ENNReal.ofReal_lt_top)
        hN hN₀ hE hE₀ hline hV (m + 1) α u hu hzero hα
    exact jetCanonicalIntegration_symbol_transport_of_shellControl_and_data
      (fun k => sourceRGShellPairing D (criticalComplexShells D z true k))
      (fun k => sourceRGShellPairing D₀ (criticalComplexShells D₀ z true k))
      j V V₀ hκ.le hρ hκ.le hρ S S₀ hreserve hreserve hx hsmall hF hx hsmall hF₀
      m α (T ∘ u) u _ (hV (m + 1) α u hu hzero hα)
      (fun i => hdatum i.datum) (fun _ i => hdatum i)

private noncomputable def x110CanonicalInput
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℝ) (j : ℕ) : JetKernel D.shell.p :=
  letI : JetSamplingKernel := jetF54SamplingKernel D
  let G := jetKernelCanonicalIntegration (criticalCanonicalReferencePairing D z)
  G.flowInput D.shell (criticalCanonicalReadoutHistory l z j) (JetKernel.zero D.shell.p) j

private theorem x110CanonicalOutput_eq_complex
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℝ) (hz : z 0 = 0) (j : ℕ) :
    criticalCanonicalReferenceUnrescaled D l z j =
      sourceRGGaussianStep D (criticalComplexShells D (fun k => (z k : ℂ)) true) j
        (x110CanonicalInput D l z j) := by
  let V := x110CanonicalInput D l z j
  change (jetKernelCanonicalIntegration (criticalCanonicalReferencePairing D z)).integration j V = _
  exact canonicalIntegration_congr_step j (by rw [criticalComplexShells_ofReal D z hz true j]; rfl) V

private theorem x110CanonicalInput_flavorNeutral
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℝ) (hz : z 0 = 0) (j : ℕ) :
    (x110CanonicalInput D l z j).ReferenceFlavorNeutral := by
  rw [show x110CanonicalInput D l z j = _ from
    criticalCanonicalReferenceInput_eq_complex_ofReal D l z hz j]
  exact (coefficientRgComplexReferenceFlavorNeutral D (fun k => (l k : ℂ))
    (fun k => (z k : ℂ)) j).1 j

private theorem x110CanonicalInput_irr_succ
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℝ) (j : ℕ)
    {κ ρ : ℝ}
    (hV : (x110CanonicalInput D l z (j + 1)).FiniteAt κ ρ (infraredScale D.shell (j + 1))) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    (((criticalCanonicalReferenceUnrescaled D l z j).normalize
      (1 + (z (j + 1) : ℂ))).trim D.shell (j + 1)).FiniteAt κ ρ (infraredScale D.shell (j + 1)) := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let s := infraredScale D.shell (j + 1)
  let U := criticalCanonicalReferenceUnrescaled D l z j
  let T := (U.normalize (1 + (z (j + 1) : ℂ))).trim D.shell (j + 1)
  let L := JetKernel.localize D.shell.p s ((criticalPureReferenceHistory l z).localCoefficients (j + 1))
  have he : x110CanonicalInput D l z (j + 1) = L.add T := by
    let g := criticalCanonicalReferencePairing D z
    let H := criticalCanonicalReadoutHistory l z (j + 1)
    let H' := criticalCanonicalReadoutHistory l z j
    have h := canonicalIrrelevantFlow_congr_prefix D.shell (JetKernel.zero D.shell.p)
      (g := g) (g' := g) (H := H) (H' := H') j (fun _ _ => rfl) (fun _ _ => rfl)
      (fun k hk => by
        simp only [H, H', criticalCanonicalReadoutHistory, hk, hk.trans (Nat.lt_succ_self j),
          ite_true])
    change (jetKernelCanonicalIntegration g).flowInput D.shell H (JetKernel.zero D.shell.p) (j + 1) = _
    simp only [JetKernelIntegration.flowInput, JetKernelIntegration.irrelevantFlow]
    rw [h]
    simp only [L, T, U, H, H', g, criticalCanonicalReferenceUnrescaled, JetKernelIntegration.flowInput,
      criticalCanonicalReadoutHistory, criticalPureReferenceHistory, Nat.lt_succ_self, ite_true, s]
  have hT : T = (x110CanonicalInput D l z (j + 1)).add (L.smul (-1)) := by
    rw [he]
    apply JetKernel.ext_value
    funext n a y
    change _ = L.value n a y + T.value n a y + -1 * L.value n a y
    ring
  change T.FiniteAt κ ρ s
  rw [hT]
  exact hV.add ((JetKernel.localize_finiteAt _ _ _ _ _).smul (-1))
    (div_pos D.shell.dStar.property (by positivity)).le

private theorem x110Transport_germ
    (D D₀ : AdaptedInfraredCutoffData) (j : ℕ) (U : JetKernel D.shell.p) (U₀ : JetKernel D₀.shell.p)
    (hU : x110SymbolTransport D D₀ j U U₀) (w : Fin 2) :
    ∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
      U.symbol 1 (jetQuadraticLabels w) (fun _ => q) =
        U₀.symbol 1 (jetQuadraticLabels w) (fun _ => D₀.A.symm (D.A q)) := by
  let T := D.A.trans D₀.A.symm
  let f := fun q => momentumNorm (D.A q)
  have hf : Continuous f := (by fun_prop [momentumNorm] : Continuous momentumNorm).comp D.A.continuous
  have hs : 0 < 2 * infraredScale D₀.shell j := by
    have := D₀.shell.dStar.property
    unfold infraredScale
    positivity
  have hi := hf.continuousAt.eventually_lt (g := fun _ => 2 * infraredScale D₀.shell j)
    continuousAt_const (by simpa [f, momentumNorm, map_zero] using hs : f 0 < _)
  filter_upwards [hi] with q hq
  have hzero : (∑ i, infraredPhysicalMomenta D₀.shell.p (jetQuadraticLabels w) (fun _ => T q) i) = 0 := by
    fin_cases w <;> simp [infraredPhysicalMomenta, infraredSignedMomentum, jetQuadraticLabels,
      jetBlackLabel, jetWhiteLabel, infraredLabelFlavor, Fin.sum_univ_two]
  have hα : (∑ i, referenceFlavorCharge (jetQuadraticLabels w i)) = 0 := by
    funext v
    fin_cases w <;> fin_cases v <;>
      norm_num [Fin.sum_univ_two, referenceFlavorCharge, jetKernelOneStepFlavorCharge,
        infraredLabelFlavor, jetQuadraticLabels, jetBlackLabel, jetWhiteLabel]
  have h := hU 1 (jetQuadraticLabels w) (fun _ => T q)
    (fun _ => by simpa only [T, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.apply_symm_apply] using hq.le) hzero hα
  simpa [T, Function.comp_def] using h

private theorem x110Transport_quartic
    (D D₀ : AdaptedInfraredCutoffData) (j : ℕ) (U : JetKernel D.shell.p) (U₀ : JetKernel D₀.shell.p)
    (hU : x110SymbolTransport D D₀ j U U₀) :
    U.symbol 3 id 0 = ((|D.A.toLinearEquiv.toLinearMap.det| /
        |D₀.A.toLinearEquiv.toLinearMap.det| : ℝ) : ℂ) * U₀.symbol 3 id 0 := by
  have hs : 0 ≤ 2 * infraredScale D₀.shell j := by
    have := D₀.shell.dStar.property
    unfold infraredScale
    positivity
  have hzero : (∑ i, infraredPhysicalMomenta D₀.shell.p id (0 : Fin 4 → ℝ × ℝ) i) = 0 := by
    simp [infraredPhysicalMomenta, infraredSignedMomentum, infraredLabelFlavor, Fin.sum_univ_succ]
  have hα : (∑ i, referenceFlavorCharge (id i)) = 0 := by
    funext w
    fin_cases w <;>
      norm_num [Fin.sum_univ_succ, referenceFlavorCharge, jetKernelOneStepFlavorCharge,
        infraredLabelFlavor]
  have h := hU 3 id 0 (fun _ => by simpa [momentumNorm] using hs) hzero hα
  simpa [Function.comp_def, Pi.zero_def] using h

private theorem x110Canonical_pretrimSymbols_of_control
    (F : DressedDispersionSourceFastFamily)
    (D : DressedSourceParameter F.s₀.val F.bStar → AdaptedInfraredCutoffData)
    (hchart : ∀ y, S2PhysicalChart F y (D y))
    (y y₀ : DressedSourceParameter F.s₀.val F.bStar)
    (l l₀ z : ℕ → ℝ) (hz : z 0 = 0) (hzSmall : ∀ j, |z j| ≤ 1 / 96)
    (hl : ∀ j, (l j : ℂ) = ((|(D y).A.toLinearEquiv.toLinearMap.det| /
      |(D y₀).A.toLinearEquiv.toLinearMap.det| : ℝ) : ℂ) * (l₀ j : ℂ))
    {κ ρ c₁ cΓ x : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hx : 0 ≤ x) (hsmall : c₁ / cΓ * x ≤ 1)
    (hres : ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) :
    let g := fun b => criticalComplexShells (D b) (fun k => (z k : ℂ)) true
    (∀ b j, b = y ∨ b = y₀ → SourceRGShellBounds (D b) j κ c₁ cΓ (g b j)) →
    (∀ j, (x110CanonicalInput (D y) l z j).normAt κ ρ (infraredScale (D y).shell j) ≤ ENNReal.ofReal x) →
    (∀ j, (x110CanonicalInput (D y₀) l₀ z j).normAt κ ρ (infraredScale (D y₀).shell j) ≤ ENNReal.ofReal x) →
    (∀ j, (x110CanonicalInput (D y) l z j).ExactMomentumSupport (jetEnlargedSamplingRadius (D y) j)) →
    (∀ j, (x110CanonicalInput (D y₀) l₀ z j).ExactMomentumSupport (jetEnlargedSamplingRadius (D y₀) j)) →
    ∀ j, x110SymbolTransport (D y) (D y₀) j
      (criticalCanonicalReferenceUnrescaled (D y) l z j)
      (criticalCanonicalReferenceUnrescaled (D y₀) l₀ z j) := by
  classical
  intro g hS hF hF₀ hE hE₀ j
  obtain ⟨hs, hχ⟩ := criticalMovingReferenceCharts_scale_profile F D hchart y y₀
  let T := (D y₀).A.trans (D y).A.symm
  let Δ : ℝ := |(D y).A.toLinearEquiv.toLinearMap.det| / |(D y₀).A.toLinearEquiv.toLinearMap.det|
  have hscale (k : ℕ) : infraredScale (D y).shell k = infraredScale (D y₀).shell k := by
    unfold infraredScale
    rw [hs]
  have hC (b) (k : ℕ) (hb : b = y ∨ b = y₀) :=
    ((hS b k hb).1.2).some
  have hNorm (b) (l' : ℕ → ℝ) (k : ℕ) (hb : b = y ∨ b = y₀)
      (hF' : (x110CanonicalInput (D b) l' z k).normAt κ ρ (infraredScale (D b).shell k) ≤ ENNReal.ofReal x) :
      ((criticalCanonicalReferenceUnrescaled (D b) l' z k).normalize
        (1 + (z (k + 1) : ℂ))).FiniteAt κ ρ (infraredScale (D b).shell (k + 1)) := by
    rw [x110CanonicalOutput_eq_complex _ _ _ hz]
    have hz' : ‖1 + (z (k + 1) : ℂ) - 1‖ ≤ 1 / 96 := by
      simpa only [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hzSmall (k + 1)
    exact sourceRGGaussianStep_normalize_finiteAt_of_shellControl _ _ k hρ
      (hC b k hb) _ hz' (hres _ hz') _ hx hsmall hF'
  have hcarrier (k n : ℕ) (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℝ × ℝ)
      (hq : ∀ i, momentumNorm ((D y₀).A (q i)) ≤ 2 * infraredScale (D y₀).shell k)
      (hzero : ∑ i, infraredPhysicalMomenta (D y₀).shell.p α q i = 0)
      (hα : ∑ i, referenceFlavorCharge (α i) = 0) :
      SourceRGPhysicalMomenta (D y) k α (T ∘ q) ∧ SourceRGPhysicalMomenta (D y₀) k α q := by
    have hh (p : Fin 2 → ℝ × ℝ) :=
      referenceWordMomentum_eq_zero_of_flavorNeutral p (fun i => (α i, JetMultiIndex.zero)) hα
    have ht := criticalMovingReferenceMomenta_transport F D hchart y₀ y k α q
      (hh _) (hh _) hq hzero
    refine ⟨⟨ht.1, ht.2 ▸ ?_⟩, ⟨hq, hzero ▸ ?_⟩⟩ <;> exact ⟨0, 0, by ext <;> simp⟩
  induction j with
  | zero =>
    have hInput : x110SymbolTransport (D y) (D y₀) 0
        (x110CanonicalInput (D y) l z 0) (x110CanonicalInput (D y₀) l₀ z 0) := by
      unfold x110SymbolTransport
      dsimp only
      intro n α q hq hzero hα
      cases n with
      | zero =>
        rw [JetKernel.symbol_eq_zero_of_not_supported _ 0 _ _ (by intro h; have := h.1; omega),
          JetKernel.symbol_eq_zero_of_not_supported _ 0 _ _ (by intro h; have := h.1; omega), mul_zero]
      | succ n =>
        obtain ⟨hm, hm₀⟩ := hcarrier 0 (n + 1) α q hq hzero hα
        have h := criticalCanonicalReferenceInput_zero_transport (D y) (D y₀) l l₀ z (Δ : ℂ)
          T.symm (hl 0) n α (T ∘ q) hm
        have he : T.symm ∘ (T ∘ q) = q := by funext i; exact T.symm_apply_apply _
        simpa only [x110CanonicalInput, T, Δ, he, show (n + 2) / 2 - 1 = (n + 1 - 1) / 2 by omega]
          using h (he.symm ▸ hm₀)
    rw [x110CanonicalOutput_eq_complex _ _ _ hz, x110CanonicalOutput_eq_complex _ _ _ hz]
    exact x110ReferenceStep_of_adaptedSymbols (D y) (D y₀) hs hχ _ 0
      (by simpa only [Complex.norm_real, Real.norm_eq_abs] using (hzSmall 0).trans_lt (by norm_num))
      hκ hρ (hC y 0 (Or.inl rfl)) (hscale 0 ▸ hC y₀ 0 (Or.inr rfl))
      (hres 1 (by simp)) _ _ hx hsmall (hF 0) (hscale 0 ▸ hF₀ 0)
      (x110CanonicalInput_flavorNeutral _ _ _ hz _) (x110CanonicalInput_flavorNeutral _ _ _ hz _)
      (hE 0) (hE₀ 0) (fun w t ht => ((hS y₀ 0 (Or.inr rfl)).1.1 w ht).2) hInput
  | succ j ih =>
    have hInput : x110SymbolTransport (D y) (D y₀) (j + 1)
        (x110CanonicalInput (D y) l z (j + 1)) (x110CanonicalInput (D y₀) l₀ z (j + 1)) := by
      unfold x110SymbolTransport
      dsimp only
      intro n α q hq hzero hα
      cases n with
      | zero =>
        rw [JetKernel.symbol_eq_zero_of_not_supported _ 0 _ _ (by intro h; have := h.1; omega),
          JetKernel.symbol_eq_zero_of_not_supported _ 0 _ _ (by intro h; have := h.1; omega), mul_zero]
      | succ n =>
        obtain ⟨hm, hm₀⟩ := hcarrier (j + 1) (n + 1) α q hq hzero hα
        have he : T.symm ∘ (T ∘ q) = q := by funext i; exact T.symm_apply_apply _
        have hp : ∀ i, momentumNorm ((D y₀).A (q i)) ≤ 2 * infraredScale (D y₀).shell j :=
          fun i => (hq i).trans (by
            rw [infraredScale_succ]
            have hs' : 0 < infraredScale (D y₀).shell j :=
              div_pos (D y₀).shell.dStar.property (by positivity)
            linarith)
        have h := criticalCanonicalReferenceInput_succ_transport_of_symbols (D y) (D y₀) l l₀ z j
          (Δ : ℂ) T.symm (hl (j + 1)) hκ hρ (div_pos (D y).shell.dStar.property (by positivity))
          hκ hρ (div_pos (D y₀).shell.dStar.property (by positivity))
          (hNorm y l j (Or.inl rfl) (hF j)) (hNorm y₀ l₀ j (Or.inr rfl) (hF₀ j))
          (x110CanonicalInput_irr_succ _ _ _ j ((hF (j + 1)).trans_lt ENNReal.ofReal_lt_top))
          (x110CanonicalInput_irr_succ _ _ _ j ((hF₀ (j + 1)).trans_lt ENNReal.ofReal_lt_top))
          (x110Transport_germ _ _ _ _ _ ih) (x110Transport_quartic _ _ _ _ _ ih)
          n α (T ∘ q) hm (he.symm ▸ hm₀)
          (by simpa only [x110CanonicalInput, T, Δ, he, show (n + 2) / 2 - 1 = (n + 1 - 1) / 2 by omega] using
            ih (n + 1) α q hp hzero hα)
        simpa only [x110CanonicalInput, T, Δ, he, show (n + 2) / 2 - 1 = (n + 1 - 1) / 2 by omega] using h
    rw [x110CanonicalOutput_eq_complex _ _ _ hz, x110CanonicalOutput_eq_complex _ _ _ hz]
    exact x110ReferenceStep_of_adaptedSymbols (D y) (D y₀) hs hχ _ (j + 1)
      (by simpa only [Complex.norm_real, Real.norm_eq_abs] using (hzSmall (j + 1)).trans_lt (by norm_num))
      hκ hρ (hC y (j + 1) (Or.inl rfl)) (hscale (j + 1) ▸ hC y₀ (j + 1) (Or.inr rfl))
      (hres 1 (by simp)) _ _ hx hsmall (hF (j + 1)) (hscale (j + 1) ▸ hF₀ (j + 1))
      (x110CanonicalInput_flavorNeutral _ _ _ hz _) (x110CanonicalInput_flavorNeutral _ _ _ hz _)
      (hE (j + 1)) (hE₀ (j + 1))
      (fun w t ht => ((hS y₀ (j + 1) (Or.inr rfl)).1.1 w ht).2) hInput

private theorem x110Pretrim_readouts_on_common_window_of_uniformShells
    (F : DressedDispersionSourceFastFamily)
    (D : DressedSourceParameter F.s₀.val F.bStar → AdaptedInfraredCutoffData)
    (hchart : ∀ y, S2PhysicalChart F y (D y))
    (M : ℝ) (hM : 0 < M) (hdet : ∀ y, |(D y).A.toLinearEquiv.toLinearMap.det| ≤ M)
    (κ₀ c₁ cΓ : ℝ) (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hS : ∀ y (z : ℕ → ℂ) j, ‖z j‖ ≤ 1 / 96 →
      SourceRGShellBounds (D y) j κ₀ c₁ cΓ (criticalComplexShells (D y) z true j)) :
    ∃ η > 0, ∀ (y : DressedSourceParameter F.s₀.val F.bStar) (u : ℝ), |u| ≤ η → ∀ j : ℕ,
      let y₀ : DressedSourceParameter F.s₀.val F.bStar := ⟨0, by
        simpa [physicalChartParameterNorm] using mul_nonneg F.bStar_pos.le F.s₀.property.le⟩
      let Δ := |(D y).A.toLinearEquiv.toLinearMap.det|
      let Δ₀ := |(D y₀).A.toLinearEquiv.toLinearMap.det|
      let l := fun _ : ℕ => Δ * u
      let l₀ := fun _ : ℕ => Δ₀ * u
      let R₀ := criticalCausalNormalization (criticalCanonicalNormalizationJet (D y₀) l₀)
      let U := criticalCanonicalReferenceUnrescaled (D y) l R₀.z j
      let U₀ := criticalCanonicalReferenceUnrescaled (D y₀) l₀ R₀.z j
      DifferentiableAt ℝ (fun q : ℝ × ℝ => U₀.symbol 1 (jetQuadraticLabels 0) (fun _ => q)) 0 ∧
      (∀ w, ∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
        U.symbol 1 (jetQuadraticLabels w) (fun _ => q) =
          U₀.symbol 1 (jetQuadraticLabels w) (fun _ => (D y₀).A.symm ((D y).A q))) ∧
        U.symbol 3 id 0 = ((Δ / Δ₀ : ℝ) : ℂ) * U₀.symbol 3 id 0 := by
  let y₀ : DressedSourceParameter F.s₀.val F.bStar := ⟨0, by
    simpa [physicalChartParameterNorm] using mul_nonneg F.bStar_pos.le F.s₀.property.le⟩
  obtain ⟨r₀, hr₀, _, hwindow⟩ := criticalCanonicalReferenceNormalization_uniform_window (D y₀)
  obtain ⟨κ, ρ, r, K, hκ, hκle, hρ, hr, hK, hres, hbudget⟩ :=
    coefficientRgSampledQuarticInput_normAt_le_of_shellControl hκ₀ hc₁ hcΓ
  obtain ⟨rS, hrS, hSupp⟩ :=
    coefficientRgComplexReferenceMomentumSupport_uniform_of_shellBounds hκ₀ hc₁ hcΓ
  let e := min r₀ (min (1 / 96) (min r (min rS (cΓ / (c₁ * K)))))
  have he : 0 < e := lt_min hr₀ (lt_min (by norm_num)
    (lt_min hr (lt_min hrS (div_pos hcΓ (mul_pos hc₁ hK)))))
  refine ⟨e / M, div_pos he hM, ?_⟩
  intro y u hu j
  let Δ (b : DressedSourceParameter F.s₀.val F.bStar) := |(D b).A.toLinearEquiv.toLinearMap.det|
  let l (b : DressedSourceParameter F.s₀.val F.bStar) := fun _ : ℕ => Δ b * u
  let R₀ := criticalCausalNormalization (criticalCanonicalNormalizationJet (D y₀) (l y₀))
  let z := R₀.z
  let zc := fun k => (z k : ℂ)
  let g (b : DressedSourceParameter F.s₀.val F.bStar) := criticalComplexShells (D b) zc true
  have hl (b) (k : ℕ) : |l b k| ≤ e := by
    have h := (le_div_iff₀ hM).mp hu
    change |Δ b * u| ≤ e
    rw [abs_mul, abs_abs, mul_comm]
    exact (mul_le_mul_of_nonneg_left (hdet b) (abs_nonneg u)).trans h
  have hz : z 0 = 0 := R₀.z_zero
  have hze : ∀ k, |z k| ≤ e := (hwindow (l y₀) e he.le (min_le_left _ _) (hl y₀)).1
  have hzSmall (k : ℕ) : |z k| ≤ 1 / 96 := (hze k).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hzSmallC (k : ℕ) : ‖zc k‖ ≤ 1 / 96 := by
    simpa only [zc, Complex.norm_real, Real.norm_eq_abs] using hzSmall k
  have hg (b k) : SourceRGShellBounds (D b) k κ₀ c₁ cΓ (g b k) :=
    hS b zc k (hzSmallC k)
  have hNorm (b) (k : ℕ) :
      (x110CanonicalInput (D b) (l b) z k).normAt κ ρ (infraredScale (D b).shell k) ≤
        ENNReal.ofReal (K * e) := by
    rw [show x110CanonicalInput (D b) (l b) z k = _ from
      criticalCanonicalReferenceInput_eq_complex_ofReal _ _ _ hz k]
    exact hbudget (D b) (fun k => (l b k : ℂ)) zc k
      (fun j => sourceRGShellPairing (D b) (g b j)) e he.le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      (fun i _ => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hl b i)
      (fun i _ => hzSmallC i) (fun i _ => (hg b i).1.2)
  have hExact (b) (k : ℕ) :
      (x110CanonicalInput (D b) (l b) z k).ExactMomentumSupport
        (jetEnlargedSamplingRadius (D b) k) := by
    rw [show x110CanonicalInput (D b) (l b) z k = _ from
      criticalCanonicalReferenceInput_eq_complex_ofReal _ _ _ hz k]
    exact (hSupp (D b) (fun k => (l b k : ℂ)) zc k e he.le
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      (fun i _ => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hl b i)
      (fun i _ => hzSmallC i) (fun i _ => hg b i)).1 k le_rfl
  have hg' (b k) : SourceRGShellBounds (D b) k κ c₁ cΓ (g b k) :=
    ⟨⟨(hg b k).1.1, referencePlanar_shellControl_mono (hg b k).1.2.some hκ.le hκle⟩, (hg b k).2⟩
  have hres' (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) :
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    refine le_trans ?_ (hres ζ hζ)
    gcongr
    linarith
  have hsmall : c₁ / cΓ * (K * e) ≤ 1 := by
    have h' : e ≤ cΓ / (c₁ * K) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
    calc
      _ ≤ c₁ / cΓ * (K * (cΓ / (c₁ * K))) := by gcongr
      _ = 1 := by field_simp
  have hcoupling (k : ℕ) : (l y k : ℂ) = ((Δ y / Δ y₀ : ℝ) : ℂ) * (l y₀ k : ℂ) := by
    have hne : Δ y₀ ≠ 0 :=
      abs_ne_zero.mpr (LinearEquiv.isUnit_det' (D y₀).A.toLinearEquiv).ne_zero
    rw [← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    dsimp only [l]
    field_simp
  have h := x110Canonical_pretrimSymbols_of_control F D hchart y y₀ (l y) (l y₀) z hz hzSmall
    hcoupling hκ (zero_lt_one.trans_le hρ) (mul_nonneg hK.le he.le) hsmall hres'
    (fun b k _ => hg' b k) (hNorm y) (hNorm y₀) (hExact y) (hExact y₀) j
  let U₀ := criticalCanonicalReferenceUnrescaled (D y₀) (l y₀) z j
  have hFin : U₀.FiniteAt κ ρ (infraredScale (D y₀).shell (j + 1)) := by
    have h := sourceRGGaussianStep_normalize_finiteAt_of_shellControl (D y₀) (g y₀) j
      (zero_lt_one.trans_le hρ) (hg' y₀ j).1.2.some 1 (by simp) (hres' 1 (by simp))
      _ (mul_nonneg hK.le he.le) hsmall (hNorm y₀ j)
    have hUnit : U₀.normalize 1 = U₀ := by
      apply JetKernel.ext_value
      funext n a y
      simp [JetKernel.normalize]
    rw [← hUnit, show U₀ = _ from x110CanonicalOutput_eq_complex _ _ _ hz j]
    exact h
  have hd := hFin.referenceQuadratic_differentiableAt hκ (zero_lt_one.trans_le hρ)
    (div_pos (D y₀).shell.dStar.property (by positivity)) 0
  exact ⟨hd, x110Transport_germ (D y) (D y₀) j _ _ h, x110Transport_quartic (D y) (D y₀) j _ _ h⟩

private theorem x110MovingReferenceShellBounds
    (F : DressedDispersionSourceFastFamily)
    (D : DressedSourceParameter F.s₀.val F.bStar → AdaptedInfraredCutoffData)
    (hchart : ∀ y, S2PhysicalChart F y (D y)) :
    ∃ κ c₁ cΓ : ℝ, 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ y (z : ℕ → ℂ) j, ‖z j‖ ≤ 1 / 96 →
        SourceRGShellBounds (D y) j κ c₁ cΓ (criticalComplexShells (D y) z true j) := by
  let y₀ : DressedSourceParameter F.s₀.val F.bStar := ⟨0, by
    simpa [physicalChartParameterNorm] using mul_nonneg F.bStar_pos.le F.s₀.property.le⟩
  let χ := (D y₀).shell.chi
  have hχ (y) : (D y).shell.chi = χ :=
    (criticalMovingReferenceCharts_scale_profile F D hchart y y₀).2
  have hscale (y) : (D y).shell.dStar.val ≤ F.s₀.val :=
    le_of_eq (congrArg Subtype.val (hchart y).1)
  obtain ⟨M, I, hM, hI, hmap, hinv⟩ := criticalMovingReferenceChart_operatorBounds F D hchart
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, hC⟩ :=
    coefficientRgComplexReferencePairing_uniform_of_chart D χ (D y₀).shell.chi_gevreyTwo
      hχ M I F.s₀.val hM hI F.s₀.property hmap hinv hscale
  obtain ⟨A, B, _, _, hJets⟩ :=
    coefficientRgComplexReferenceShell_jets_of_chart D χ (D y₀).shell.chi_gevreyTwo
      hχ M I hM hI hmap hinv
  refine ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, ?_⟩
  intro y z j hz
  have he : criticalComplexShells (D y) z true j =
      criticalComplexShells (D y) (fun _ => z j) true j := by
    funext w q
    simp [criticalComplexShells, jetWickAdaptedRunningMultiplier]
  rw [he]
  refine ⟨⟨?_, hC y (z j) hz j⟩, ?_⟩
  · intro w
    exact jetWickAdaptedRunningMultiplier_support (D y) j w _ _ _ true
  · intro w n
    exact (hJets y j w (z j) hz).1.of_le (by simp)

/-- Statement (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]).
The six chart ties are on the physical parameter ball. There is one positive
rescaled radius `η` for every member and every scale. At reference activity
`u`, the constant quartics are `Δ_y * u` and `Δ₀ * u`. Both signed
pre-trim outputs use the scalar history generated by the base chart. The
base symbol is differentiable, both quadratic germs are transported, and
the zero-momentum quartic carries the determinant ratio.
-/
theorem x110MovingReferencePretrim_readouts
    (F : DressedDispersionSourceFastFamily)
    (D : DressedSourceParameter F.s₀.val F.bStar → AdaptedInfraredCutoffData)
    (hchart : ∀ y, S2PhysicalChart F y (D y)) :
    ∃ η > 0, ∀ (y : DressedSourceParameter F.s₀.val F.bStar) (u : ℝ), |u| ≤ η → ∀ j : ℕ,
      let y₀ : DressedSourceParameter F.s₀.val F.bStar := ⟨0, by
        simpa [physicalChartParameterNorm] using mul_nonneg F.bStar_pos.le F.s₀.property.le⟩
      let Δ := |(D y).A.toLinearEquiv.toLinearMap.det|
      let Δ₀ := |(D y₀).A.toLinearEquiv.toLinearMap.det|
      let l := fun _ : ℕ => Δ * u
      let l₀ := fun _ : ℕ => Δ₀ * u
      let R₀ := criticalCausalNormalization (criticalCanonicalNormalizationJet (D y₀) l₀)
      let U := criticalCanonicalReferenceUnrescaled (D y) l R₀.z j
      let U₀ := criticalCanonicalReferenceUnrescaled (D y₀) l₀ R₀.z j
      DifferentiableAt ℝ (fun q : ℝ × ℝ => U₀.symbol 1 (jetQuadraticLabels 0) (fun _ => q)) 0 ∧
      (∀ w, ∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
        U.symbol 1 (jetQuadraticLabels w) (fun _ => q) =
          U₀.symbol 1 (jetQuadraticLabels w) (fun _ => (D y₀).A.symm ((D y).A q))) ∧
        U.symbol 3 id 0 = ((Δ / Δ₀ : ℝ) : ℂ) * U₀.symbol 3 id 0 := by
  obtain ⟨M, I, hM, hI, hmap, hinv⟩ := criticalMovingReferenceChart_operatorBounds F D hchart
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, hS⟩ := x110MovingReferenceShellBounds F D hchart
  exact x110Pretrim_readouts_on_common_window_of_uniformShells F D hchart (2 * M ^ 2)
    (by positivity) (fun y => criticalReference_det_le_of_chartNorm _ hM.le (hmap y))
    κ c₁ cΓ hκ hc₁ hcΓ hS

/-- The pre-trim quartic equality at `j = 1` in physical coupling units
(the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]), on the common interval `|t / Δ_y| ≤ η`. -/
theorem x110MovingReferencePretrim_quartic_one
    (F : DressedDispersionSourceFastFamily)
    (D : DressedSourceParameter F.s₀.val F.bStar → AdaptedInfraredCutoffData)
    (hchart : ∀ y, S2PhysicalChart F y (D y)) :
    ∃ η > 0, ∀ (y : DressedSourceParameter F.s₀.val F.bStar) (t : ℝ),
      let y₀ : DressedSourceParameter F.s₀.val F.bStar := ⟨0, by
        simpa [physicalChartParameterNorm] using mul_nonneg F.bStar_pos.le F.s₀.property.le⟩
      let Δ := |(D y).A.toLinearEquiv.toLinearMap.det|
      let Δ₀ := |(D y₀).A.toLinearEquiv.toLinearMap.det|
      |t / Δ| ≤ η →
      let l₀ := fun _ : ℕ => Δ₀ * (t / Δ)
      let R₀ := criticalCausalNormalization (criticalCanonicalNormalizationJet (D y₀) l₀)
      let U := criticalCanonicalReferenceUnrescaled (D y) (fun _ => t) R₀.z 1
      let U₀ := criticalCanonicalReferenceUnrescaled (D y₀) l₀ R₀.z 1
      U.symbol 3 id 0 = ((Δ / Δ₀ : ℝ) : ℂ) * U₀.symbol 3 id 0 := by
  obtain ⟨η, hη, h⟩ := x110MovingReferencePretrim_readouts F D hchart
  refine ⟨η, hη, ?_⟩
  intro y t y₀ Δ Δ₀ ht l₀ R₀ U U₀
  have hΔ : Δ ≠ 0 := abs_ne_zero.mpr (LinearEquiv.isUnit_det' (D y).A.toLinearEquiv).ne_zero
  have h' := (h y (t / Δ) ht 1).2.2
  change (criticalCanonicalReferenceUnrescaled (D y) (fun _ => Δ * (t / Δ)) R₀.z 1).symbol 3 id 0 =
    ((Δ / Δ₀ : ℝ) : ℂ) * U₀.symbol 3 id 0 at h'
  rwa [mul_div_cancel₀ _ hΔ] at h'

/-- Conditional consumer of the adapted quarter-turn on the actual base
quadratic germ. All pre-trim chart transport and the common radius are
proved in `x110MovingReferencePretrim_readouts`. The output is the exact
small-coupling normalization of the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]. -/
theorem x110MovingReferenceBeta_scaling_of_baseQuarterTurn
    (F : DressedDispersionSourceFastFamily)
    (D : DressedSourceParameter F.s₀.val F.bStar → AdaptedInfraredCutoffData)
    (hchart : ∀ y, S2PhysicalChart F y (D y))
    (r : ℝ) (hr : 0 < r)
    (hTurn :
      let y₀ : DressedSourceParameter F.s₀.val F.bStar := ⟨0, by
        simpa [physicalChartParameterNorm] using mul_nonneg F.bStar_pos.le F.s₀.property.le⟩
      ∀ u : ℝ, |u| ≤ r → ∀ j : ℕ,
        let Δ₀ := |(D y₀).A.toLinearEquiv.toLinearMap.det|
        let l₀ := fun _ : ℕ => Δ₀ * u
        let R₀ := criticalCausalNormalization (criticalCanonicalNormalizationJet (D y₀) l₀)
        let U₀ := criticalCanonicalReferenceUnrescaled (D y₀) l₀ R₀.z j
        let f := fun p : ℝ × ℝ => U₀.symbol 1 (jetQuadraticLabels 0) (fun _ => (D y₀).A.symm p)
        ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), f (-p.2, p.1) = Complex.I * f p) :
    ∃ η > 0, ∀ (y : DressedSourceParameter F.s₀.val F.bStar) (t : ℝ),
      let y₀ : DressedSourceParameter F.s₀.val F.bStar := ⟨0, by
        simpa [physicalChartParameterNorm] using mul_nonneg F.bStar_pos.le F.s₀.property.le⟩
      let Δ := |(D y).A.toLinearEquiv.toLinearMap.det|
      let Δ₀ := |(D y₀).A.toLinearEquiv.toLinearMap.det|
      let B₀ := fun u j => normalizedPureReferenceBeta (D y₀) (fun _ => Δ₀ * u) j / Δ₀
      |t / Δ| ≤ η → ∀ j, normalizedPureReferenceBeta (D y) (fun _ => t) j = Δ * B₀ (t / Δ) j := by
  obtain ⟨η, hη, h⟩ := x110MovingReferencePretrim_readouts F D hchart
  refine ⟨min η r, lt_min hη hr, ?_⟩
  intro y t y₀ Δ Δ₀ B₀ ht j
  let u := t / Δ
  have hPre (k : ℕ) := h y u (ht.trans (min_le_left _ _)) k
  have he := normalizedPureReferenceBeta_determinant_scaling_of_quarterTurn_and_pretrimSymbols
    (D y) (D y₀) u (fun k =>
      ⟨(hPre k).1, hTurn u (ht.trans (min_le_right _ _)) k, (hPre k).2.1 0, (hPre k).2.2⟩)
  have hΔ : Δ ≠ 0 := abs_ne_zero.mpr (LinearEquiv.isUnit_det' (D y).A.toLinearEquiv).ne_zero
  have h' := congrFun he j
  change normalizedPureReferenceBeta (D y) (fun _ => Δ * (t / Δ)) j = Δ * B₀ (t / Δ) j at h'
  rwa [mul_div_cancel₀ _ hΔ] at h'

open Filter MeasureTheory

private noncomputable def x110QuarterTurn (D : AdaptedInfraredCutoffData) :
    (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  ((D.A.trans referencePairCoordinates.symm).trans
    referenceSamplingQuarterTurn.toContinuousLinearEquiv).trans (referencePairCoordinates.trans D.A.symm)

private theorem x110QuarterTurn_apply (D : AdaptedInfraredCutoffData) (q : ℝ × ℝ) :
    x110QuarterTurn D q = D.A.symm (-(D.A q).2, (D.A q).1) := by
  change D.A.symm (referencePairCoordinates
    (referenceSamplingQuarterTurn (referencePairCoordinates.symm (D.A q)))) = _
  rw [referenceSamplingQuarterTurn_coordinates, ContinuousLinearEquiv.apply_symm_apply]

private theorem x110QuarterTurn_norm (D : AdaptedInfraredCutoffData) (q : ℝ × ℝ) :
    momentumNorm (D.A (x110QuarterTurn D q)) = momentumNorm (D.A q) := by
  rw [x110QuarterTurn_apply, D.A.apply_symm_apply]
  unfold momentumNorm
  simp only [neg_sq, add_comm]

private theorem x110QuarterTurn_conserves
    (D : AdaptedInfraredCutoffData) {n : ℕ} (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ)
    (hn : (∑ i, referenceFlavorCharge (α i)) = 0)
    (h : (∑ i, infraredPhysicalMomenta D.shell.p α u i) = 0) :
    (∑ i, infraredPhysicalMomenta D.shell.p α (x110QuarterTurn D ∘ u) i) = 0 := by
  have hz := referenceWordMomentum_eq_zero_of_flavorNeutral D.shell.p
    (fun i => (α i, JetMultiIndex.zero)) hn
  rw [jetPhysicalMomentum_sum, hz, zero_add] at h ⊢
  have he : jetQuasiMomentum α (x110QuarterTurn D ∘ u) =
      x110QuarterTurn D (jetQuasiMomentum α u) := by
    simp only [jetQuasiMomentum, Function.comp_apply, map_sum, map_smul]
  rw [he, h, map_zero]

private def x110QuarterTurnAt
    (D : AdaptedInfraredCutoffData) (j : ℕ) (K : JetKernel D.shell.p) : Prop :=
  ∀ n (α : Fin (n + 1) → Fin 4) (u : Fin (n + 1) → ℝ × ℝ),
    (∀ i, momentumNorm (D.A (u i)) ≤ 2 * infraredScale D.shell j) →
    (∑ i, infraredPhysicalMomenta D.shell.p α u i) = 0 →
    (∑ i, referenceFlavorCharge (α i)) = 0 →
    K.symbol n α (x110QuarterTurn D ∘ u) =
      (∏ i, referenceWickQuarterTurnLegPhase (α i)) * K.symbol n α u

private theorem x110RoutedIntegral_quarterTurn_of_symbols
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 1)))
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) (α : Fin (n + 1) → Fin 4)
    (u : Fin (n + 1) → ℝ × ℝ) (hα : ∑ i, referenceFlavorCharge (α i) = 0)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel D.shell.p)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    (hK : ∀ v, (K v).ReferenceFlavorNeutral)
    (hu : ∀ i, momentumNorm (D.A (u i)) ≤ 2 * infraredScale D.shell j)
    (huPhys : ∀ i, momentumNorm (u i) ≤ jetEnlargedSamplingRadius D j)
    (hline : ∀ w t, criticalComplexShells D z true j w t ≠ 0 →
      momentumNorm (D.A t) ≤ 2 * infraredScale D.shell j)
    (hlinePhys : ∀ w t, criticalComplexShells D z true j w t ≠ 0 →
      momentumNorm t ≤ jetEnlargedSamplingRadius D j)
    (hV : ∀ v, x110QuarterTurnAt D j (K v)) :
    coefficientRgReferenceWickRoutedIntegral D z j A σ w α (x110QuarterTurn D ∘ u) d hd K mask =
      (∏ i, referenceWickQuarterTurnLegPhase (α i)) *
        coefficientRgReferenceWickRoutedIntegral D z j A σ w α u d hd K mask := by
  classical
  let R := referenceAdaptedFrequencySymmetry D referenceSamplingQuarterTurn
  let T := x110QuarterTurn D
  have hT (x : ReferenceSamplingPlane) :
      referenceWickAngularMomentum (R x) = T (referenceWickAngularMomentum x) :=
    referenceWickAngularMomentum_adaptedFrequencySymmetry D referenceSamplingQuarterTurn x
  have hr := referenceAdapted_isometry_measurePreserving
    ((referencePairCoordinates.trans D.A).trans referencePairCoordinates.symm)
    referenceSamplingQuarterTurn
  apply coefficientRgReferenceWickRoutedIntegral_phase_of_routedSymbol D z j A σ w α u d hd K mask
    hK id (Equiv.refl _) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) R hr.1
    T.toLinearEquiv.toAddEquiv hT (T ∘ u)
    (fun i => (T.toContinuousLinearMap.map_smul (jetLabelSign (α i)) (u i)).symm) hα
  intro hc hzero root G a k
  let x := G.routeMomenta a k
  apply coefficientRgReferenceRoutedSymbol_phase_of_vertexPhases D z j A σ w w α α u
    (T ∘ u) d hd K mask x (R ∘ x) referenceWickQuarterTurnLegPhase
  · intro e
    exact (coefficientRgReferenceRoutedLine_adaptedPhases D z j (w e) (x e)).2.2.1
  · intro e
    exact (coefficientRgReferenceRoutedLine_adaptedPhases D z j (w e) (x e)).1
  · intro hactive v
    let b := Fin.append (Fin.append (jetBlackLabel ∘ w ∘ σ.symm) (jetWhiteLabel ∘ w)) α
    let t := referenceWickAngularMomentum ∘ x
    let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
    let slot (v : Fin r) (i : Fin (d v + 2)) := A.routedSlotsEquiv d hd ⟨v, i⟩
    have hℓ' : Fin.append (Fin.append (referenceWickAngularMomentum ∘ (R ∘ x) ∘ σ.symm)
        (referenceWickAngularMomentum ∘ (R ∘ x))) (T ∘ u) = T ∘ ℓ := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · refine Fin.addCases (fun e => ?_) (fun e => ?_) i
        · simpa only [ℓ, t, Fin.append_left, Function.comp_apply] using hT (x (σ.symm e))
        · simpa only [ℓ, t, Fin.append_left, Fin.append_right, Function.comp_apply] using hT (x e)
      · simp only [ℓ, Fin.append_right, Function.comp_apply]
    change (if mask v (b ∘ slot v) then (K v).symbol (d v + 1) (b ∘ slot v)
        (_ ∘ slot v) else 0) =
      (∏ i, referenceWickQuarterTurnLegPhase (b (slot v i))) *
        (if mask v (b ∘ slot v) then (K v).symbol (d v + 1) (b ∘ slot v) (ℓ ∘ slot v) else 0)
    dsimp only
    rw [hℓ']
    split_ifs
    · by_cases hb : (∑ i, referenceFlavorCharge ((b ∘ slot v) i)) = 0
      · have hv : (∑ i, infraredPhysicalMomenta D.shell.p (b ∘ slot v) (ℓ ∘ slot v) i) = 0 :=
          (A.wickWord_carrier_of_routeMomenta (A.owner (Fin.natAdd (q + q) 0))
            σ hc D.shell.p w α u d hd hzero huPhys k (fun e => hlinePhys _ _ (hactive e)) v).2
        have hℓ (i : Fin (q + q + (n + 1))) :
            momentumNorm (D.A (ℓ i)) ≤ 2 * infraredScale D.shell j := by
          refine Fin.addCases (fun i => ?_) (fun i => ?_) i
          · refine Fin.addCases (fun e => ?_) (fun e => ?_) i
            · simpa only [ℓ, t, Fin.append_left, Function.comp_apply] using hline _ _ (hactive (σ.symm e))
            · simpa only [ℓ, t, Fin.append_left, Fin.append_right, Function.comp_apply] using hline _ _ (hactive e)
          · simpa only [ℓ, Fin.append_right] using hu i
        exact hV v (d v + 1) (b ∘ slot v) (ℓ ∘ slot v) (fun i => hℓ (slot v i)) hv hb
      · rw [(hK v).symbol_eq_zero _ _ hb, (hK v).symbol_eq_zero _ _ hb, mul_zero]
    · rw [mul_zero]

private theorem x110ColorDatum_quarterTurn_of_symbols
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r : ℕ} (d : JetKernelOneStepColorDatum r)
    {κ ρ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true j))
      κ s c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (V : JetKernel D.shell.p) (hF : V.FiniteAt κ ρ s)
    (hN : V.ReferenceFlavorNeutral)
    (hE : V.ExactMomentumSupport (jetEnlargedSamplingRadius D j))
    (hline : ∀ w t, criticalComplexShells D z true j w t ≠ 0 →
      momentumNorm (D.A t) ≤ 2 * infraredScale D.shell j)
    (hV : x110QuarterTurnAt D j V) :
    x110QuarterTurnAt D j
      (JetKernel.oneStepColorContraction (sourceRGShellPairing D (criticalComplexShells D z true j)) r d
        (fun _ => V)) := by
  classical
  let : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
  intro n α u hu hzero hα
  let T := x110QuarterTurn D
  let mask (v : Fin r) (b : Fin (d.degree v + 2) → Fin 4) : Prop :=
    ∀ i, (b i).val % 2 = 0 ↔ d.color v i = true
  have hmask :
      (fun (v : Fin r) (c : Fin (d.family.words v).length → JetLeg) =>
        mask v (fun i => (c (Fin.cast (d.length v).symm i)).1)) = d.mask := by
    funext v c
    apply propext
    exact (finCongr (d.length v).symm).forall_congr_left
  have hcarrier := x110Carrier_of_adapted_and_exact D j α u hu hzero
  have hcarrier' : JetPhysicalCarrier D.shell.p (jetEnlargedSamplingRadius D j) α (T ∘ u) :=
    x110Carrier_of_adapted_and_exact D j α (T ∘ u)
      (fun i => (x110QuarterTurn_norm D (u i)).trans_le (hu i))
      (x110QuarterTurn_conserves D α u hα hzero)
  let g := sourceRGShellPairing D (criticalComplexShells D z true j)
  have hmasked {e : ℕ} (A : GaussianOccurrenceFamily (Fin r) (d.pairs + d.pairs + e))
      (he : 2 ≤ e) (ht : ∀ v, (A.words v).length = d.degree v + 2) :
      let C := JetKernel.oneStepMaskedContraction g A he (fun v => (ht v).symm ▸ d.even v)
        (fun v c => mask v (fun i => (c (Fin.cast (ht v).symm i)).1)) (fun _ => V)
      C.symbol n α (T ∘ u) =
        (∏ i, referenceWickQuarterTurnLegPhase (α i)) * C.symbol n α u := by
    by_cases hen : e = n + 1
    · subst e
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      refine JetKernel.oneStepMaskedContraction_phase_of_routedIntegrals
        D z j hz A (fun v => (ht v).symm ▸ d.even v) d.degree ht
        (fun _ => V) mask S hκ hρ (fun _ => hF) (fun _ => hE)
        α α u (T ∘ u) hcarrier hcarrier' (Equiv.refl _) _ ?_
      intro π σ w
      have hα' : ∑ i, referenceFlavorCharge ((α ∘ π) i) = 0 :=
        (Equiv.sum_comp π (fun i => referenceFlavorCharge (α i))).trans hα
      rw [← Equiv.prod_comp π (fun i => referenceWickQuarterTurnLegPhase (α i))]
      exact x110RoutedIntegral_quarterTurn_of_symbols D z j A σ w (α ∘ π)
        (u ∘ π) hα' d.degree ht (fun _ => V) mask (fun _ => hN)
        (fun i => hu (π i)) (fun i => hcarrier.1 (π i)) hline
        (fun w t ht => x110EnlargedRadius_of_adaptedRadius D j _ (hline w t ht)) (fun _ => hV)
    · simp only [JetKernel.symbol, JetKernel.oneStepMaskedContraction, JetKernel.oneStepSector,
        dite_eq_right (Ne.symm hen), zero_mul, tsum_zero, Finset.sum_const_zero, mul_zero]
  unfold JetKernel.oneStepColorContraction
  rw [← hmask]
  exact hmasked d.family d.nonconstant d.length

private theorem x110ReferenceStep_quarterTurn_of_symbols
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {κ ρ c₁ cΓ x : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true j))
      κ (infraredScale D.shell j) c₁ cΓ)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel D.shell.p) (hx : 0 ≤ x) (hsmall : c₁ / cΓ * x ≤ 1)
    (hF : V.normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal x)
    (hN : V.ReferenceFlavorNeutral)
    (hE : V.ExactMomentumSupport (jetEnlargedSamplingRadius D j))
    (hline : ∀ w t, criticalComplexShells D z true j w t ≠ 0 →
      momentumNorm (D.A t) ≤ 2 * infraredScale D.shell j)
    (hV : x110QuarterTurnAt D j V) :
    x110QuarterTurnAt D j (sourceRGGaussianStep D (criticalComplexShells D z true) j V) := by
  intro n α u hu hzero hα
  cases n with
  | zero =>
    have hzero (q : Fin 1 → ℝ × ℝ) :
        (sourceRGGaussianStep D (criticalComplexShells D z true) j V).symbol 0 α q = 0 :=
      JetKernel.symbol_eq_zero_of_not_supported _ 0 α q (by intro h; have := h.1; omega)
    rw [hzero, hzero, mul_zero]
  | succ m =>
    have hdatum {r : ℕ} (d : JetKernelOneStepColorDatum r) :=
      x110ColorDatum_quarterTurn_of_symbols D z j hz d S hκ hρ V
        (hF.trans_lt ENNReal.ofReal_lt_top) hN hE hline hV (m + 1) α u hu hzero hα
    exact jetCanonicalIntegration_symbol_transport_of_shellControl_and_data
      (fun k => sourceRGShellPairing D (criticalComplexShells D z true k))
      (fun k => sourceRGShellPairing D (criticalComplexShells D z true k))
      j V V hκ.le hρ hκ.le hρ S S hreserve hreserve hx hsmall hF hx hsmall hF
      m α (x110QuarterTurn D ∘ u) u _ (hV (m + 1) α u hu hzero hα)
      (fun i => hdatum i.datum) (fun _ i => hdatum i)

private theorem x110NeutralQuadratic_cases
    (α : Fin 2 → Fin 4) (hα : ∑ i, referenceFlavorCharge (α i) = 0) :
    ∃ w : Fin 2, ∃ π : Equiv.Perm (Fin 2), α = jetQuadraticLabels w ∘ π := by
  have hcheck : ∀ a b : Fin 4, referenceFlavorCharge a + referenceFlavorCharge b = 0 →
      ∃ w : Fin 2, ![a, b] = jetQuadraticLabels w ∨
        ![a, b] = jetQuadraticLabels w ∘ Equiv.swap 0 1 := by decide
  obtain ⟨w, hw | hw⟩ := hcheck (α 0) (α 1) (by simpa only [Fin.sum_univ_two] using hα)
  · refine ⟨w, Equiv.refl _, ?_⟩
    change α = jetQuadraticLabels w
    rw [← hw]
    ext i
    fin_cases i <;> rfl
  · refine ⟨w, Equiv.swap 0 1, ?_⟩
    rw [← hw]
    ext i
    fin_cases i <;> rfl

private theorem x110Quadratic_charge (w : Fin 2) :
    ∑ i, referenceFlavorCharge (jetQuadraticLabels w i) = 0 := by
  fin_cases w <;> decide

private theorem x110Quadratic_balance (p : Fin 2 → ℝ × ℝ) (w : Fin 2) (q : ℝ × ℝ) :
    (∑ i, infraredPhysicalMomenta p (jetQuadraticLabels w) (fun _ => q) i) = 0 := by
  fin_cases w <;> simp [infraredPhysicalMomenta, infraredSignedMomentum, jetQuadraticLabels,
    jetBlackLabel, jetWhiteLabel, infraredLabelFlavor, Fin.sum_univ_two]

private theorem x110QuadraticMomenta_eq {p : Fin 2 → ℝ × ℝ}
    (w : Fin 2) (u : Fin 2 → ℝ × ℝ)
    (h : ∑ i, infraredPhysicalMomenta p (jetQuadraticLabels w) u i = 0) :
    u = fun _ => u 0 := by
  have hq : u 0 - u 1 = 0 := by
    rw [jetPhysicalMomentum_sum, referenceWordMomentum_eq_zero_of_flavorNeutral _ _
      (x110Quadratic_charge w), zero_add] at h
    fin_cases w <;> simpa [jetQuasiMomentum, Fin.sum_univ_two, jetQuadraticLabels,
      jetLabelSign, jetBlackLabel, jetWhiteLabel, sub_eq_add_neg] using h
  funext i
  fin_cases i
  · rfl
  · exact (sub_eq_zero.mp hq).symm

private theorem x110QuarterTurnAt_germ
    (D : AdaptedInfraredCutoffData) (j : ℕ) (K : JetKernel D.shell.p)
    (h : x110QuarterTurnAt D j K) (w : Fin 2) :
    ∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
      K.symbol 1 (jetQuadraticLabels w) (fun _ => x110QuarterTurn D q) =
        (∏ i, referenceWickQuarterTurnLegPhase (jetQuadraticLabels w i)) *
          K.symbol 1 (jetQuadraticLabels w) (fun _ => q) := by
  let f := fun q => momentumNorm (D.A q)
  have hf : Continuous f := (by fun_prop [momentumNorm] : Continuous momentumNorm).comp D.A.continuous
  have hs : 0 < 2 * infraredScale D.shell j := by
    have := D.shell.dStar.property
    unfold infraredScale
    positivity
  have hi := hf.continuousAt.eventually_lt (g := fun _ => 2 * infraredScale D.shell j)
    continuousAt_const (by simpa [f, momentumNorm, map_zero] using hs : f 0 < _)
  filter_upwards [hi] with q hq
  exact h 1 (jetQuadraticLabels w) (fun _ => q) (fun _ => hq.le)
    (x110Quadratic_balance D.shell.p w q) (x110Quadratic_charge w)

private theorem x110QuarterTurnAt_localizeReadout
    (D : AdaptedInfraredCutoffData) (j : ℕ) {K : JetKernel D.shell.p} {κ ρ : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (h : x110QuarterTurnAt D j K) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    x110QuarterTurnAt D j
      (JetKernel.localize D.shell.p (infraredScale D.shell j)
        (K.localReadout (infraredScale D.shell j))) := by
  let : JetSamplingKernel := jetF54SamplingKernel D
  let s := infraredScale D.shell j
  let T := x110QuarterTurn D
  let L := JetKernel.localize D.shell.p s (K.localReadout s)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  change x110QuarterTurnAt D j L
  intro n α u hu hzero hα
  rcases n with _ | _ | _ | _ | n
  · have hz (v : Fin 1 → ℝ × ℝ) : L.symbol 0 α v = 0 :=
      JetKernel.symbol_eq_zero_of_not_supported _ _ _ _ (by intro h; have := h.1; omega)
    rw [hz, hz, mul_zero]
  · obtain ⟨w, π, rfl⟩ := x110NeutralQuadratic_cases α hα
    let v := u ∘ π.symm
    have he : v ∘ π = u := by funext i; simp [v]
    have hv : (∑ i, infraredPhysicalMomenta D.shell.p (jetQuadraticLabels w) v i) = 0 := by
      rw [← he] at hzero
      change (∑ i, infraredPhysicalMomenta D.shell.p (jetQuadraticLabels w) v (π i)) = 0 at hzero
      rw [Equiv.sum_comp π (fun i => infraredPhysicalMomenta D.shell.p (jetQuadraticLabels w) v i)] at hzero
      exact hzero
    have hv' := x110QuadraticMomenta_eq w v hv
    have hrec (v' : Fin 2 → ℝ × ℝ) (hz : (∑ i,
        infraredPhysicalMomenta D.shell.p (jetQuadraticLabels w) v' i) = 0) :
        InfraredReciprocalMomentum (jetWordMomentum D.shell.p
          (fun i => (jetQuadraticLabels w i, JetMultiIndex.zero)) + jetQuasiMomentum (jetQuadraticLabels w) v') := by
      rw [← jetPhysicalMomentum_sum, hz]
      exact ⟨0, 0, by ext <;> simp⟩
    have hrot := (hK.quadratic_taylorAndRemainder_symbolPhase hκ hρ hs w w
      T.toContinuousLinearMap (∏ i, referenceWickQuarterTurnLegPhase (jetQuadraticLabels w i))
      (x110QuarterTurnAt_germ D j K h w)).1 (v 0)
    change L.symbol 1 (jetQuadraticLabels w ∘ π) (T ∘ u) =
      (∏ i, referenceWickQuarterTurnLegPhase ((jetQuadraticLabels w ∘ π) i)) *
        L.symbol 1 (jetQuadraticLabels w ∘ π) u
    have hT : T ∘ u = (T ∘ v) ∘ π := (congrArg (T ∘ ·) he).symm
    rw [hT, ← he, L.symbol_permute 1 _ _ (hrec _ (x110QuarterTurn_conserves D _ _ (x110Quadratic_charge w) hv)),
      L.symbol_permute 1 _ _ (hrec _ hv)]
    have hprod : (∏ i, referenceWickQuarterTurnLegPhase ((jetQuadraticLabels w ∘ π) i)) =
        ∏ i, referenceWickQuarterTurnLegPhase (jetQuadraticLabels w i) :=
      Equiv.prod_comp π (fun i => referenceWickQuarterTurnLegPhase (jetQuadraticLabels w i))
    rw [hprod]
    have hrot' : L.symbol 1 (jetQuadraticLabels w) (T ∘ v) =
        (∏ i, referenceWickQuarterTurnLegPhase (jetQuadraticLabels w i)) * L.symbol 1 (jetQuadraticLabels w) v := by
      conv_lhs => rw [hv']
      conv_rhs => rw [hv']
      exact hrot
    rw [hrot']
    ring
  · have hz (v : Fin 3 → ℝ × ℝ) : L.symbol 2 α v = 0 :=
      JetKernel.symbol_eq_zero_of_not_supported _ _ _ _ (fun hz => (by decide : ¬ Even 3) hz.2.1)
    rw [hz, hz, mul_zero]
  · have hp : InfraredReciprocalMomentum
        (jetWordMomentum D.shell.p (fun i => (α i, JetMultiIndex.zero)) + jetQuasiMomentum α 0) := by
      rw [referenceWordMomentum_eq_zero_of_flavorNeutral _ _ hα, zero_add,
        show jetQuasiMomentum α 0 = 0 by simp [jetQuasiMomentum]]
      exact ⟨0, 0, by ext <;> simp⟩
    change L.symbol 3 α (T ∘ u) =
      (∏ i, referenceWickQuarterTurnLegPhase (α i)) * L.symbol 3 α u
    rw [referenceLocalQuartic_symbol_const s _ α (T ∘ u),
      referenceLocalQuartic_symbol_const s _ α u,
      K.localize_quartic_symbol_zero_eq s α hp]
    have h0 := h 3 α 0 (fun i => by simpa [momentumNorm, Pi.zero_def] using hs.le)
      (by rw [jetPhysicalMomentum_sum, referenceWordMomentum_eq_zero_of_flavorNeutral _ _ hα];
          simp [jetQuasiMomentum]) hα
    simpa only [Function.comp_def, Pi.zero_def, map_zero] using h0
  · have hz (v : Fin (n + 1 + 1 + 1 + 1 + 1) → ℝ × ℝ) :
        L.symbol (n + 1 + 1 + 1 + 1) α v = 0 := by
      apply referenceLocalSymbol_eq_zero_of_value
      intro m x
      exact JetKernel.localize_value_eq_zero_of_four_lt _ _ _ _ (by omega) _ _
    rw [hz, hz, mul_zero]

private theorem x110QuarterTurnAt_succ
    (D : AdaptedInfraredCutoffData) (j : ℕ) {K : JetKernel D.shell.p}
    (h : x110QuarterTurnAt D j K) : x110QuarterTurnAt D (j + 1) K := by
  intro n α u hu hz hn
  apply h n α u (fun i => (hu i).trans ?_) hz hn
  rw [infraredScale_succ]
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  linarith

private theorem x110QuarterTurnAt_trim
    (D : AdaptedInfraredCutoffData) (j : ℕ) {K : JetKernel D.shell.p} {κ ρ : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hT : letI : JetSamplingKernel := jetF54SamplingKernel D
      (K.trim D.shell j).FiniteAt κ ρ (infraredScale D.shell j))
    (h : x110QuarterTurnAt D j K) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    x110QuarterTurnAt D j (K.trim D.shell j) := by
  let : JetSamplingKernel := jetF54SamplingKernel D
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  change x110QuarterTurnAt D j (K.trim D.shell j)
  intro n α u hu hz hn
  cases n with
  | zero =>
    have h0 (v : Fin 1 → ℝ × ℝ) : (K.trim D.shell j).symbol 0 α v = 0 :=
      JetKernel.symbol_eq_zero_of_not_supported _ _ _ _ (by intro h; have := h.1; omega)
    rw [h0, h0, mul_zero]
  | succ m =>
    have hrec : InfraredReciprocalMomentum (0 : ℝ × ℝ) := ⟨0, 0, by ext <;> simp⟩
    have hphys : SourceRGPhysicalMomenta D j α u := ⟨hu, hz ▸ hrec⟩
    have hrot : SourceRGPhysicalMomenta D j α (x110QuarterTurn D ∘ u) :=
      ⟨fun i => (x110QuarterTurn_norm D (u i)).trans_le (hu i),
        x110QuarterTurn_conserves D α u hn hz ▸ hrec⟩
    rw [criticalF54_trim_symbol_eq_sub_adapted D j hK hκ hρ hs hT m α _ hphys,
      criticalF54_trim_symbol_eq_sub_adapted D j hK hκ hρ hs hT m α _ hrot,
      h (m + 1) α u hu hz hn,
      x110QuarterTurnAt_localizeReadout D j hκ hρ hK h (m + 1) α u hu hz hn, mul_sub]

private theorem x110CanonicalLocal_eq_quartic
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℝ) (j : ℕ) :
    (JetKernel.localize D.shell.p (infraredScale D.shell j)
      ((criticalPureReferenceHistory l z).localCoefficients j)) =
      jetLocalQuartic D.shell.p (l j : ℂ) := by
  apply JetKernel.ext_value
  funext n a x
  simp [criticalPureReferenceHistory, JetKernel.localize, jetLocalQuadratic,
    JetKernel.add, JetKernel.finSum, JetKernel.onsite]

private theorem x110CanonicalInput_eq_zero
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℝ) :
    x110CanonicalInput D l z 0 = jetLocalQuartic D.shell.p (l 0 : ℂ) := by
  let : JetSamplingKernel := jetF54SamplingKernel D
  rw [show x110CanonicalInput D l z 0 = _ from canonicalReferenceInput_zero_eq D l z]
  exact x110CanonicalLocal_eq_quartic D l z 0

private theorem x110CanonicalInput_eq_succ
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℝ) (j : ℕ) :
    let : JetSamplingKernel := jetF54SamplingKernel D
    x110CanonicalInput D l z (j + 1) =
      (jetLocalQuartic D.shell.p (l (j + 1) : ℂ)).add
        (((criticalCanonicalReferenceUnrescaled D l z j).normalize
          (1 + (z (j + 1) : ℂ))).trim D.shell (j + 1)) := by
  let : JetSamplingKernel := jetF54SamplingKernel D
  rw [show x110CanonicalInput D l z (j + 1) = _ from canonicalReferenceInput_succ_eq D l z j,
    x110CanonicalLocal_eq_quartic D l z (j + 1)]

private theorem x110CanonicalPretrim_quarterTurn_of_control
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℝ) (hz : z 0 = 0)
    (hzSmall : ∀ k, |z k| ≤ 1 / 96)
    {κ ρ c₁ cΓ x : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hx : 0 ≤ x) (hsmall : c₁ / cΓ * x ≤ 1)
    (hres : ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) :
    let g := criticalComplexShells D (fun k => (z k : ℂ)) true
    (∀ k, SourceRGShellBounds D k κ c₁ cΓ (g k)) →
    (∀ k, (x110CanonicalInput D l z k).normAt κ ρ (infraredScale D.shell k) ≤ ENNReal.ofReal x) →
    (∀ k, (x110CanonicalInput D l z k).ExactMomentumSupport (jetEnlargedSamplingRadius D k)) →
    ∀ j, x110QuarterTurnAt D j (criticalCanonicalReferenceUnrescaled D l z j) := by
  let : JetSamplingKernel := jetF54SamplingKernel D
  intro g hS hF hE j
  have hC (k : ℕ) := ((hS k).1.2).some
  have hStep (k : ℕ) (hV : x110QuarterTurnAt D k (x110CanonicalInput D l z k)) :
      x110QuarterTurnAt D k (criticalCanonicalReferenceUnrescaled D l z k) := by
    rw [x110CanonicalOutput_eq_complex _ _ _ hz]
    exact x110ReferenceStep_quarterTurn_of_symbols D _ k
      (by simpa only [Complex.norm_real, Real.norm_eq_abs] using (hzSmall k).trans_lt (by norm_num))
      hκ hρ (hC k) (hres 1 (by simp)) _ hx hsmall (hF k)
      (x110CanonicalInput_flavorNeutral D l z hz k) (hE k)
      (fun w t ht => ((hS k).1.1 w ht).2) hV
  have hNorm (k : ℕ) : ((criticalCanonicalReferenceUnrescaled D l z k).normalize
      (1 + (z (k + 1) : ℂ))).FiniteAt κ ρ (infraredScale D.shell (k + 1)) := by
    rw [x110CanonicalOutput_eq_complex _ _ _ hz]
    have hz' : ‖1 + (z (k + 1) : ℂ) - 1‖ ≤ 1 / 96 := by
      simpa only [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hzSmall (k + 1)
    exact sourceRGGaussianStep_normalize_finiteAt_of_shellControl _ _ k hρ
      (hC k) _ hz' (hres _ hz') _ hx hsmall (hF k)
  have hLocal (k : ℕ) : x110QuarterTurnAt D k (jetLocalQuartic D.shell.p (l k : ℂ)) :=
    fun n α u _ _ _ => (jetLocalQuartic_symbol_adaptedPhases D.shell.p _ n α u
      (x110QuarterTurn D ∘ u)).1
  apply hStep
  induction j with
  | zero =>
    rw [x110CanonicalInput_eq_zero]
    exact hLocal 0
  | succ j ih =>
    let V := (criticalCanonicalReferenceUnrescaled D l z j).normalize (1 + (z (j + 1) : ℂ))
    have hV : x110QuarterTurnAt D (j + 1) V := by
      intro n α u hu hh hn
      simp only [V, JetKernel.symbol_normalize,
        x110QuarterTurnAt_succ D j (hStep j ih) n α u hu hh hn]
      ring
    have hT := x110CanonicalInput_irr_succ D l z j ((hF (j + 1)).trans_lt ENNReal.ofReal_lt_top)
    have hc := x110QuarterTurnAt_trim D (j + 1) hκ hρ (hNorm j) hT hV
    rw [x110CanonicalInput_eq_succ]
    intro n α u hu hh hn
    cases n with
    | zero =>
      have h0 (K : JetKernel D.shell.p) (q : Fin 1 → ℝ × ℝ) : K.symbol 0 α q = 0 :=
        JetKernel.symbol_eq_zero_of_not_supported _ _ _ _ (by intro h; have := h.1; omega)
      rw [h0, h0, mul_zero]
    | succ n =>
      let s := infraredScale D.shell (j + 1)
      have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
      have hL : (jetLocalQuartic D.shell.p (l (j + 1) : ℂ)).FiniteAt κ ρ s := by
        let K := jetLocalQuartic D.shell.p (l (j + 1) : ℂ)
        have hsite : K.IsOnsite := JetKernel.onsite_isOnsite _ _ _ _ _ _ _ _
        exact hsite.finiteAt_of_degree_bound 4 (fun m a x hm => by
          simp [K, jetLocalQuartic, JetKernel.onsite, show m ≠ 4 by omega]) κ ρ s
      change ((jetLocalQuartic D.shell.p (l (j + 1) : ℂ)).add (V.trim D.shell (j + 1))).symbol
        (n + 1) α (x110QuarterTurn D ∘ u) =
        (∏ i, referenceWickQuarterTurnLegPhase (α i)) *
          ((jetLocalQuartic D.shell.p (l (j + 1) : ℂ)).add (V.trim D.shell (j + 1))).symbol (n + 1) α u
      rw [hL.symbol_add hT hκ.le hρ hs, hL.symbol_add hT hκ.le hρ hs,
        hLocal (j + 1) (n + 1) α u hu hh hn, hc (n + 1) α u hu hh hn, mul_add]

/-- The actual base-generated reference pre-trim history has the adapted
quarter-turn on a common small coupling interval at every scale.
The signed matching phases cancel on internal black–white pairs.
The exact subtraction preserves the remaining external phase
(the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem x110MovingReference_baseQuarterTurn
    (F : DressedDispersionSourceFastFamily)
    (D : DressedSourceParameter F.s₀.val F.bStar → AdaptedInfraredCutoffData)
    (hchart : ∀ y, S2PhysicalChart F y (D y)) :
    ∃ r > 0,
      let y₀ : DressedSourceParameter F.s₀.val F.bStar := ⟨0, by
        simpa [physicalChartParameterNorm] using mul_nonneg F.bStar_pos.le F.s₀.property.le⟩
      ∀ u : ℝ, |u| ≤ r → ∀ j : ℕ,
        let Δ₀ := |(D y₀).A.toLinearEquiv.toLinearMap.det|
        let l₀ := fun _ : ℕ => Δ₀ * u
        let R₀ := criticalCausalNormalization (criticalCanonicalNormalizationJet (D y₀) l₀)
        let U₀ := criticalCanonicalReferenceUnrescaled (D y₀) l₀ R₀.z j
        let f := fun p : ℝ × ℝ => U₀.symbol 1 (jetQuadraticLabels 0) (fun _ => (D y₀).A.symm p)
        ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), f (-p.2, p.1) = Complex.I * f p := by
  let y₀ : DressedSourceParameter F.s₀.val F.bStar := ⟨0, by
    simpa [physicalChartParameterNorm] using mul_nonneg F.bStar_pos.le F.s₀.property.le⟩
  let D₀ := D y₀
  let Δ₀ := |D₀.A.toLinearEquiv.toLinearMap.det|
  have hΔ : 0 < Δ₀ := abs_pos.mpr (LinearEquiv.isUnit_det' D₀.A.toLinearEquiv).ne_zero
  obtain ⟨κ₀, c₁, cΓ, hκ₀, hc₁, hcΓ, hS⟩ := x110MovingReferenceShellBounds F D hchart
  obtain ⟨r₀, hr₀, _, hwindow⟩ := criticalCanonicalReferenceNormalization_uniform_window D₀
  obtain ⟨κ, ρ, r, K, hκ, hκle, hρ, hr, hK, hres, hbudget⟩ :=
    coefficientRgSampledQuarticInput_normAt_le_of_shellControl hκ₀ hc₁ hcΓ
  obtain ⟨rS, hrS, hSupp⟩ :=
    coefficientRgComplexReferenceMomentumSupport_uniform_of_shellBounds hκ₀ hc₁ hcΓ
  let e := min r₀ (min (1 / 96) (min r (min rS (cΓ / (c₁ * K)))))
  have he : 0 < e := lt_min hr₀ (lt_min (by norm_num)
    (lt_min hr (lt_min hrS (div_pos hcΓ (mul_pos hc₁ hK)))))
  refine ⟨e / Δ₀, div_pos he hΔ, ?_⟩
  intro yBase u hu j
  let l := fun _ : ℕ => Δ₀ * u
  let R₀ := criticalCausalNormalization (criticalCanonicalNormalizationJet D₀ l)
  let z := R₀.z
  let zc := fun k => (z k : ℂ)
  let g := criticalComplexShells D₀ zc true
  have hl (k : ℕ) : |l k| ≤ e := by
    rw [show l k = Δ₀ * u from rfl, abs_mul, abs_of_pos hΔ, mul_comm]
    exact (le_div_iff₀ hΔ).mp hu
  have hz : z 0 = 0 := R₀.z_zero
  have hze : ∀ k, |z k| ≤ e := (hwindow l e he.le (min_le_left _ _) hl).1
  have hzSmall (k : ℕ) : |z k| ≤ 1 / 96 := (hze k).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hzSmallC (k : ℕ) : ‖zc k‖ ≤ 1 / 96 := by
    simpa only [zc, Complex.norm_real, Real.norm_eq_abs] using hzSmall k
  have hg (k : ℕ) : SourceRGShellBounds D₀ k κ₀ c₁ cΓ (g k) :=
    hS y₀ zc k (hzSmallC k)
  have hNorm (k : ℕ) :
      (x110CanonicalInput D₀ l z k).normAt κ ρ (infraredScale D₀.shell k) ≤
        ENNReal.ofReal (K * e) := by
    rw [show x110CanonicalInput D₀ l z k = _ from
      criticalCanonicalReferenceInput_eq_complex_ofReal _ _ _ hz k]
    exact hbudget D₀ (fun k => (l k : ℂ)) zc k (fun j => sourceRGShellPairing D₀ (g j)) e he.le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      (fun i _ => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hl i)
      (fun i _ => hzSmallC i) (fun i _ => (hg i).1.2)
  have hExact (k : ℕ) :
      (x110CanonicalInput D₀ l z k).ExactMomentumSupport (jetEnlargedSamplingRadius D₀ k) := by
    rw [show x110CanonicalInput D₀ l z k = _ from
      criticalCanonicalReferenceInput_eq_complex_ofReal _ _ _ hz k]
    exact (hSupp D₀ (fun k => (l k : ℂ)) zc k e he.le
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      (fun i _ => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hl i)
      (fun i _ => hzSmallC i) (fun i _ => hg i)).1 k le_rfl
  have hg' (k : ℕ) : SourceRGShellBounds D₀ k κ c₁ cΓ (g k) :=
    ⟨⟨(hg k).1.1, referencePlanar_shellControl_mono (hg k).1.2.some hκ.le hκle⟩, (hg k).2⟩
  have hres' (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) :
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    refine le_trans ?_ (hres ζ hζ)
    gcongr
    linarith
  have hsmall : c₁ / cΓ * (K * e) ≤ 1 := by
    have h' : e ≤ cΓ / (c₁ * K) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
    calc
      _ ≤ c₁ / cΓ * (K * (cΓ / (c₁ * K))) := by gcongr
      _ = 1 := by field_simp
  have h := x110CanonicalPretrim_quarterTurn_of_control D₀ l z hz hzSmall hκ
    (zero_lt_one.trans_le hρ) (mul_nonneg hK.le he.le) hsmall hres' hg' hNorm hExact j
  have ht : Tendsto D₀.A.symm (𝓝 (0 : ℝ × ℝ)) (𝓝 (0 : ℝ × ℝ)) := by
    have hc : ContinuousAt D₀.A.symm (0 : ℝ × ℝ) := D₀.A.symm.continuous.continuousAt
    simpa only [map_zero] using hc.tendsto
  have hq := ht.eventually (x110QuarterTurnAt_germ D₀ j _ h 0)
  filter_upwards [hq] with p hp
  change (criticalCanonicalReferenceUnrescaled D₀ l z j).symbol 1 (jetQuadraticLabels 0)
    (fun _ => x110QuarterTurn D₀ (D₀.A.symm p)) =
      (∏ i, referenceWickQuarterTurnLegPhase (jetQuadraticLabels 0 i)) *
        (criticalCanonicalReferenceUnrescaled D₀ l z j).symbol 1 (jetQuadraticLabels 0)
          (fun _ => D₀.A.symm p) at hp
  simpa only [x110QuarterTurn_apply, D₀.A.apply_symm_apply,
    coefficientRgReferenceQuadraticWord_adaptedPhases.1] using hp

/-- Exact determinant scaling of the physical constant-history reference beta.
The radius is in normalized coupling units and is chosen before the
physical chart and shell index (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). The zero physical
member defines the common function B₀. -/
theorem x110MovingReferenceBeta_scaling
    (F : DressedDispersionSourceFastFamily)
    (D : DressedSourceParameter F.s₀.val F.bStar → AdaptedInfraredCutoffData)
    (hchart : ∀ y, S2PhysicalChart F y (D y)) :
    ∃ η > 0, ∀ (y : DressedSourceParameter F.s₀.val F.bStar) (t : ℝ),
      let y₀ : DressedSourceParameter F.s₀.val F.bStar := ⟨0, by
        simpa [physicalChartParameterNorm] using mul_nonneg F.bStar_pos.le F.s₀.property.le⟩
      let Δ := |(D y).A.toLinearEquiv.toLinearMap.det|
      let Δ₀ := |(D y₀).A.toLinearEquiv.toLinearMap.det|
      let B₀ := fun u j => normalizedPureReferenceBeta (D y₀) (fun _ => Δ₀ * u) j / Δ₀
      |t / Δ| ≤ η → ∀ j, normalizedPureReferenceBeta (D y) (fun _ => t) j = Δ * B₀ (t / Δ) j := by
  obtain ⟨r, hr, hquarter⟩ := x110MovingReference_baseQuarterTurn F D hchart
  exact x110MovingReferenceBeta_scaling_of_baseQuarterTurn F D hchart r hr hquarter

/-- Statement (eq. (5.17) [`eq:reference-constant-history`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]).
On the physical Kasteleyn family specified by `hsource` and `hchart`, the
zero chart supplies the S2 estimate and the common determinant-scaling
window transfers it to every member. The witnesses precede `y`, `t` and
`j`, with physical radius `ε * Δmin` and constant `C / Δmin`. -/
theorem criticalMovingReferenceBeta_uniform_of_S2_and_chartTies
    (S2 : TiltedIsing.Impl.RG.S2) (w : LiquidHoneycombWeights)
    (F : DressedDispersionSourceFastFamily)
    (hsource : F.source.toDressedDispersionSourceData = kasteleynDressedDispersionSourceData w)
    (D : DressedSourceParameter F.s₀.val F.bStar → AdaptedInfraredCutoffData)
    (hchart : ∀ y, S2PhysicalChart F y (D y)) :
    let Δmin := criticalMovingReferenceDetMin F.source
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ y t, |t| ≤ ε * Δmin → ∀ j,
        |normalizedPureReferenceBeta (D y) (fun _ => t) j| ≤
          (C / Δmin) * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j) := by
  obtain ⟨η, hη, hscale⟩ := x110MovingReferenceBeta_scaling F D hchart
  apply criticalMovingReferenceBeta_uniform_of_S2_and_smallCouplingScaling
    S2 w F hsource D hchart η hη
  intro y₀ Δ y u hu j
  have hΔ : Δ y ≠ 0 := abs_ne_zero.mpr
    (LinearEquiv.isUnit_det' (D y).A.toLinearEquiv).ne_zero
  have hrescale : Δ y * u / Δ y = u := mul_div_cancel_left₀ u hΔ
  have hs : |Δ y * u / Δ y| ≤ η := by rw [hrescale]; exact hu
  have he := hscale y (Δ y * u) hs j
  change normalizedPureReferenceBeta (D y) (fun _ => Δ y * u) j =
    Δ y * (normalizedPureReferenceBeta (D y₀) (fun _ => Δ y₀ * (Δ y * u / Δ y)) j / Δ y₀) at he
  rw [hrescale] at he
  exact he

end TiltedIsing.Impl.RG
