-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickChartScaling
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickAdaptedLines
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickProjectedPhase
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickSymbolPhase
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickRouteCarrier
import all TiltedIsing.Impl.RG.CoefficientRgReferenceWickIntegralPhase
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import Mathlib.Tactic

/-! # Adapted phase covariance of the actual signed reference contraction -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The momentum action, label action and leg factors of a reference
shell symmetry. The shell contributes the inverse of the two
contracted leg factors (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
structure ReferenceShellSymmetry where
  rotation : ReferenceSamplingPlane ≃ₗᵢ[ℝ] ReferenceSamplingPlane
  label : Equiv.Perm (Fin 4)
  flavor : Equiv.Perm (Fin 2)
  phase : Fin 4 → ℂ
  charge : ∀ a f, referenceFlavorCharge (label a) (flavor f) = referenceFlavorCharge a f
  black : ∀ f, label (jetBlackLabel f) = jetBlackLabel (flavor f)
  white : ∀ f, label (jetWhiteLabel f) = jetWhiteLabel (flavor f)
  parity : ∀ a, (label a).val % 2 = a.val % 2
  line : ∀ (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) j w k,
    let c := phase (jetBlackLabel w) * phase (jetWhiteLabel w)
    c ≠ 0 ∧
      criticalComplexShells D z true j (flavor w)
        (referenceWickAngularMomentum (referenceAdaptedFrequencySymmetry D rotation k)) =
      c⁻¹ * criticalComplexShells D z true j w (referenceWickAngularMomentum k)

/-- The quarter-turn leaves all flavor labels in place. -/
@[expose] noncomputable def ReferenceShellSymmetry.quarterTurn : ReferenceShellSymmetry where
  rotation := referenceSamplingQuarterTurn
  label := Equiv.refl _
  flavor := Equiv.refl _
  phase := referenceWickQuarterTurnLegPhase
  charge _ _ := rfl
  black _ := rfl
  white _ := rfl
  parity _ := rfl
  line D z j w k := ⟨(coefficientRgReferenceRoutedLine_adaptedPhases D z j w k).1,
    (coefficientRgReferenceRoutedLine_adaptedPhases D z j w k).2.2.1⟩

/-- The reflection also exchanges the two flavors. -/
@[expose] noncomputable def ReferenceShellSymmetry.reflection : ReferenceShellSymmetry where
  rotation := referenceSamplingFlavorReflection
  label := criticalQuarticExchange
  flavor := Equiv.swap 0 1
  phase := referenceWickReflectionLegPhase
  charge := by decide
  black := by decide
  white := by decide
  parity := by decide
  line D z j w k := by
    have hw : (Equiv.swap (0 : Fin 2) 1) w = 1 - w := by fin_cases w <;> decide
    rw [hw]
    exact ⟨(coefficientRgReferenceRoutedLine_adaptedPhases D z j w k).2.1,
      (coefficientRgReferenceRoutedLine_adaptedPhases D z j w k).2.2.2⟩

/-- Physical angular momentum action corresponding to the adapted symmetry. -/
@[expose] noncomputable def ReferenceShellSymmetry.momentum
    (Q : ReferenceShellSymmetry) (D : AdaptedInfraredCutoffData) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (((D.A.trans referencePairCoordinates.symm).trans Q.rotation.toContinuousLinearEquiv).trans
    referencePairCoordinates).trans D.A.symm

theorem ReferenceShellSymmetry.momentum_norm
    (Q : ReferenceShellSymmetry) (D : AdaptedInfraredCutoffData) (q : ℝ × ℝ) :
    momentumNorm (D.A (Q.momentum D q)) = momentumNorm (D.A q) := by
  simp only [momentum, ContinuousLinearEquiv.trans_apply, D.A.apply_symm_apply,
    referencePairCoordinates_norm, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.norm_map]
  rw [← referencePairCoordinates_norm, ContinuousLinearEquiv.apply_symm_apply]

theorem ReferenceShellSymmetry.flavorNeutral_iff
    (Q : ReferenceShellSymmetry) {n : ℕ} (α : Fin n → Fin 4) :
    (∑ i, referenceFlavorCharge ((Q.label ∘ α) i)) = 0 ↔
      (∑ i, referenceFlavorCharge (α i)) = 0 :=
  referenceFlavorCharge_sum_eq_zero_iff α Q.label Q.flavor Q.charge

theorem ReferenceShellSymmetry.momentum_sum_eq_zero
    (Q : ReferenceShellSymmetry) (D : AdaptedInfraredCutoffData)
    {n : ℕ} (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ)
    (hα : ∑ i, referenceFlavorCharge (α i) = 0)
    (hu : ∑ i, infraredPhysicalMomenta D.shell.p α u i = 0) :
    ∑ i, infraredPhysicalMomenta D.shell.p (Q.label ∘ α) (Q.momentum D ∘ u) i = 0 := by
  rw [jetPhysicalMomentum_sum, referenceWordMomentum_eq_zero_of_flavorNeutral _ _
    ((Q.flavorNeutral_iff α).mpr hα), zero_add]
  rw [jetPhysicalMomentum_sum, referenceWordMomentum_eq_zero_of_flavorNeutral _ _ hα,
    zero_add] at hu
  unfold jetQuasiMomentum at hu ⊢
  simp only [Function.comp_apply, jetLabelSign, Q.parity, ← map_smul, ← map_sum]
  change Q.momentum D (∑ i, jetLabelSign (α i) • u i) = 0
  rw [hu, map_zero]

/-- Covariance of the full incoming symbols in the open adapted shell
region, on the conserved reciprocal branch. -/
@[expose] def JetKernel.ReferenceSymbolPhaseAt
    (Q : ReferenceShellSymmetry) (D : AdaptedInfraredCutoffData) (j : ℕ)
    (K : JetKernel D.shell.p) : Prop :=
  ∀ n (α : Fin (n + 2) → Fin 4) (u : Fin (n + 2) → ℝ × ℝ),
    (∀ i, momentumNorm (D.A (u i)) < 2 * infraredScale D.shell j) →
    (∑ i, infraredPhysicalMomenta D.shell.p α u i) = 0 →
    K.symbol (n + 1) (Q.label ∘ α) (Q.momentum D ∘ u) =
      (∏ i, Q.phase (α i)) * K.symbol (n + 1) α u

/-- Phase transport on a complete signed Wick contraction, with the
same exterior projection and color restrictions on both sides.
Every inherited vertex is tested at its routed conserved momentum
in the open adapted support (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem JetKernel.oneStepMaskedContraction_referenceSymbolPhaseAt
    (Q : ReferenceShellSymmetry) (D : AdaptedInfraredCutoffData)
    (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r q n : ℕ} [Nonempty (Fin r)]
    (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 2)))
    (heven : ∀ v, Even (A.words v).length)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel D.shell.p) (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    {κ ρ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true j))
      κ s c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hK : ∀ v, (K v).FiniteAt κ ρ s)
    (hExact : ∀ v, (K v).ExactMomentumSupport (jetEnlargedSamplingRadius D j))
    (hflavor : ∀ v, (K v).ReferenceFlavorNeutral)
    (hmask : ∀ v b, mask v (Q.label ∘ b) ↔ mask v b)
    (hphase : ∀ v, JetKernel.ReferenceSymbolPhaseAt Q D j (K v))
    (α : Fin (n + 2) → Fin 4) (u : Fin (n + 2) → ℝ × ℝ)
    (hα : ∑ i, referenceFlavorCharge (α i) = 0)
    (hret : ∑ i, infraredPhysicalMomenta D.shell.p α u i = 0)
    (hu : ∀ i, momentumNorm (D.A (u i)) < 2 * infraredScale D.shell j) :
    let g := sourceRGShellPairing D (criticalComplexShells D z true j)
    let M (v : Fin r) (a : Fin (A.words v).length → JetLeg) :=
      mask v (fun i => (a (Fin.cast (hd v).symm i)).1)
    let C := JetKernel.oneStepMaskedContraction g A (by omega) heven M K
    C.symbol (n + 1) (Q.label ∘ α) (Q.momentum D ∘ u) =
      (∏ i, Q.phase (α i)) * C.symbol (n + 1) α u := by
  intro g M C
  let R := referenceAdaptedFrequencySymmetry D Q.rotation
  let T := Q.momentum D
  have hT (x : ReferenceSamplingPlane) :
      referenceWickAngularMomentum (R x) = T (referenceWickAngularMomentum x) :=
    referenceWickAngularMomentum_adaptedFrequencySymmetry D Q.rotation x
  have hr : MeasurePreserving R :=
    (referenceAdapted_isometry_measurePreserving _ Q.rotation).1
  have hsmall (i : Fin (n + 2)) : momentumNorm (u i) ≤ jetEnlargedSamplingRadius D j :=
    (momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt D j _ (hu i)).le
  have hsmall' (i : Fin (n + 2)) : momentumNorm ((T ∘ u) i) ≤ jetEnlargedSamplingRadius D j := by
    apply (momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt D j _ ?_).le
    simpa only [T, Function.comp_apply, Q.momentum_norm] using hu i
  have hrec (x : ℝ × ℝ) (hx : x = 0) : InfraredReciprocalMomentum x :=
    ⟨0, 0, by rw [hx]; simp only [Int.cast_zero, mul_zero]; exact Prod.ext rfl rfl⟩
  apply JetKernel.oneStepMaskedContraction_phase_of_routedIntegrals D z j hz A heven d hd K mask
    S hκ hρ hK hExact α (Q.label ∘ α) u (T ∘ u) ⟨hsmall, hrec _ hret⟩
    ⟨hsmall', hrec _ (Q.momentum_sum_eq_zero D α u hα hret)⟩
    (Equiv.piCongrRight fun _ => Q.flavor)
  intro π σ w
  let b := α ∘ π
  let p := u ∘ π
  have hneutral : ∑ i, referenceFlavorCharge (b i) = 0 :=
    (Equiv.sum_comp π (referenceFlavorCharge ∘ α)).trans hα
  have hprod : (∏ i, Q.phase (b i)) = ∏ i, Q.phase (α i) :=
    Equiv.prod_comp π (Q.phase ∘ α)
  rw [← hprod]
  change coefficientRgReferenceWickRoutedIntegral D z j A σ (Q.flavor ∘ w)
      (Q.label ∘ b) (T ∘ p) d hd K mask = _
  apply coefficientRgReferenceWickRoutedIntegral_phase_of_routedSymbol D z j A σ w b p d hd K mask
    hflavor Q.label Q.flavor Q.charge Q.black Q.white R hr T.toLinearEquiv.toAddEquiv hT (T ∘ p)
    (fun i => by
      simp only [Function.comp_apply, jetLabelSign, Q.parity]
      exact (T.map_smul _ _).symm) hneutral
  intro hc hsum root G a k
  let x := G.routeMomenta a k
  let t := referenceWickAngularMomentum ∘ x
  apply coefficientRgReferenceRoutedSymbol_phase_of_vertexPhases D z j A σ w (Q.flavor ∘ w)
    b (Q.label ∘ b) p (T ∘ p) d hd K mask x (R ∘ x) Q.phase
    (fun e => (Q.line D z j (w e) (x e)).2) (fun e => (Q.line D z j (w e) (x e)).1)
  intro ht v
  let labels := Fin.append (Fin.append (jetBlackLabel ∘ w ∘ σ.symm) (jetWhiteLabel ∘ w)) b
  let mom := Fin.append (Fin.append (t ∘ σ.symm) t) p
  let slot (i : Fin (d v + 2)) := A.routedSlotsEquiv d hd ⟨v, i⟩
  have hl : Fin.append (Fin.append (jetBlackLabel ∘ (Q.flavor ∘ w) ∘ σ.symm)
      (jetWhiteLabel ∘ (Q.flavor ∘ w))) (Q.label ∘ b) = Q.label ∘ labels := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · simp only [labels, Fin.append_left, Function.comp_apply, Q.black]
      · simp only [labels, Fin.append_left, Fin.append_right, Function.comp_apply, Q.white]
    · simp only [labels, Fin.append_right, Function.comp_apply]
  have hp : Fin.append (Fin.append (referenceWickAngularMomentum ∘ (R ∘ x) ∘ σ.symm)
      (referenceWickAngularMomentum ∘ (R ∘ x))) (T ∘ p) = T ∘ mom := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · simp only [mom, t, Fin.append_left, Function.comp_apply, hT]
      · simp only [mom, t, Fin.append_left, Fin.append_right, Function.comp_apply, hT]
    · simp only [mom, Fin.append_right, Function.comp_apply]
  let masked (b : Fin (q + q + (n + 2)) → Fin 4)
      (u : Fin (q + q + (n + 2)) → ℝ × ℝ) :=
    if mask v (b ∘ slot) then (K v).symbol (d v + 1) (b ∘ slot) (u ∘ slot) else 0
  have he := congrArg₂ masked hl hp
  refine he.trans ?_
  change (if mask v ((Q.label ∘ labels) ∘ slot) then
      (K v).symbol (d v + 1) ((Q.label ∘ labels) ∘ slot) ((T ∘ mom) ∘ slot) else 0) =
    (∏ i, Q.phase (labels (slot i))) * masked labels mom
  simp only [Function.comp_assoc, hmask, masked]
  by_cases hm : mask v (labels ∘ slot)
  · simp only [hm, ite_true]
    have hword := referenceWickWord_adaptedNorm_lt D z j A σ w p t d hd
      (fun i => hu (π i)) ht v
    have ht' (e : Fin q) : momentumNorm (t e) ≤ jetEnlargedSamplingRadius D j :=
      (momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt D j _
        (criticalComplexReferenceShell_adaptedNorm_lt D z j (w e) (t e) (ht e))).le
    have hv := A.wickWord_carrier_of_routeMomenta root
      σ hc D.shell.p w b p d hd hsum (fun i => hsmall (π i)) k ht' v
    exact hphase v (d v) (labels ∘ slot) (mom ∘ slot) hword hv.2
  · simp only [hm, ite_false, mul_zero]

end TiltedIsing.Impl.RG
