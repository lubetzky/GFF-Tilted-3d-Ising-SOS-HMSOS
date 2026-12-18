-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
import TiltedIsing.Impl.RG.JetKernelOneStepMaskedContraction
import Mathlib.Tactic

/-! # Translation of the signed running source action -/

public section

namespace TiltedIsing.Impl.RG

/-- A simultaneous translation of the source and fermion positions
carries the full fermion word character. -/
@[expose] def SourceRGRawTranslates (p : Fin 2 → ℝ × ℝ) (t : ℤ × ℤ)
    (K' K : SourceRGRawKernel) : Prop :=
  ∀ n a x, K' n a (fun j => x j + t) =
    K n a x * renormalizedLatticeCharacter (jetWordMomentum p a) t

private theorem sourceRGAlternatingContraction_translate
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (t : ℤ × ℤ)
    {s q n : ℕ} [Nonempty (Fin s)] (d : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (d.words i).length)
    (mask : (i : Fin s) → (Fin (d.words i).length → JetLeg) → Prop)
    {K' K : Fin s → SourceRGRawKernel} (hK : ∀ i, SourceRGRawTranslates p t (K' i) (K i))
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    jetKernelOneStepAlternatingContraction d g.value (sourceRGRawMaskedInput d mask K') a
        (fun j => x j + t) =
      jetKernelOneStepAlternatingContraction d g.value (sourceRGRawMaskedInput d mask K) a x *
        renormalizedLatticeCharacter (jetWordMomentum p a) t := by
  classical
  let phase (l : JetLeg) :=
    renormalizedLatticeCharacter (infraredSignedMomentum l.1 (p (infraredLabelFlavor l.1))) t
  have hword {k : ℕ} (α : Fin k → JetLeg) :
      renormalizedLatticeCharacter (jetWordMomentum p α) t = ∏ j, phase (α j) := by
    simp only [phase, jetWordMomentum, renormalizedLatticeCharacter_sum]
  have hphase (l m : JetLeg × (ℤ × ℤ)) (h : g.value l m ≠ 0) : phase l.1 * phase m.1 = 1 := by
    dsimp only [phase]
    rw [← renormalizedLatticeCharacter_add_momentum, g.momentum l m h]
    simp [renormalizedLatticeCharacter, sourceMomentumDot]
  have hmask (i) (α) (x) :
      sourceRGRawMaskedInput d mask K' i α (fun j => x j + t) =
        sourceRGRawMaskedInput d mask K i α x * ∏ j, phase (α j) := by
    by_cases hm : mask i α
    · simp only [sourceRGRawMaskedInput, hm, ite_true, hK i _ _ _, hword]
    · simp only [sourceRGRawMaskedInput, hm, ite_false, zero_mul]
  rw [hword]
  unfold jetKernelOneStepAlternatingContraction
  have hc (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      jetKernelOneStepNormalizedContraction d g.value (sourceRGRawMaskedInput d mask K') α
          (fun j => x j + t) =
        jetKernelOneStepNormalizedContraction d g.value (sourceRGRawMaskedInput d mask K) α x *
          ∏ j, phase (α j) := by
    unfold jetKernelOneStepNormalizedContraction
    rw [mul_assoc]
    apply congrArg (jetKernelOneStepDatumNormalization d * ·)
    let e : (Fin (q + q) → JetLeg × (ℤ × ℤ)) ≃ (Fin (q + q) → JetLeg × (ℤ × ℤ)) :=
      Equiv.piCongrRight fun _ => Equiv.prodCongr (Equiv.refl JetLeg) (Equiv.addRight t)
    unfold jetKernelOneStepContraction
    rw [← e.tsum_eq, ← tsum_mul_right]
    apply tsum_congr
    intro z
    have hcov : jetKernelOneStepCovariance g.value (e z) =
        jetKernelOneStepCovariance g.value z := by
      ext i j
      exact g.translate t _ _
    rw [hcov]
    have hy (j : Fin (q + q + n)) :
        jetKernelOneStepOccurrences (e z) α (fun j => x j + t) j =
          ((jetKernelOneStepOccurrences z α x j).1,
            (jetKernelOneStepOccurrences z α x j).2 + t) := by
      refine Fin.addCases ?_ ?_ j
      · intro i
        simp [jetKernelOneStepOccurrences, e, Prod.map]
      · intro i
        simp [jetKernelOneStepOccurrences]
    have hp : jetKernelOneStepInputProduct d (sourceRGRawMaskedInput d mask K')
        (jetKernelOneStepOccurrences (e z) α (fun j => x j + t)) =
        jetKernelOneStepInputProduct d (sourceRGRawMaskedInput d mask K)
          (jetKernelOneStepOccurrences z α x) *
            ((∏ i, phase (z (Fin.castAdd q i)).1) *
              (∏ j, phase (z (Fin.natAdd q j)).1) * ∏ j, phase (α j)) := by
      unfold jetKernelOneStepInputProduct
      simp_rw [hy, hmask]
      rw [Finset.prod_mul_distrib, jetKernelOneStep_prod_occurrences d
        (fun j => phase (jetKernelOneStepOccurrences z α x j).1)]
      simp only [jetKernelOneStepOccurrences, Fin.prod_univ_add,
        Fin.append_left, Fin.append_right]
    rw [hp]
    by_cases hz : renormalizedVertexCumulant d (jetKernelOneStepCovariance g.value z) = 0
    · simp only [hz, mul_zero, zero_mul]
    · have hh := jetKernelOneStep_cumulant_phase d heven g.value (fun l => phase l.1)
        hphase (fun i => z (Fin.castAdd q i)) (fun j => z (Fin.natAdd q j)) hz
      rw [hh, one_mul]
      ring
  unfold jetKernelOneStepAlternating
  simp only [Function.comp_def]
  have hperm (π : Equiv.Perm (Fin n)) :
      jetKernelOneStepNormalizedContraction d g.value (sourceRGRawMaskedInput d mask K')
          (fun j => a (π j)) (fun j => x (π j) + t) =
        jetKernelOneStepNormalizedContraction d g.value (sourceRGRawMaskedInput d mask K)
          (fun j => a (π j)) (fun j => x (π j)) * ∏ j, phase (a j) := by
    have h := hc (a ∘ π) (x ∘ π)
    change _ = _ * ∏ j, phase (a (π j)) at h
    rw [Equiv.prod_comp π (fun j => phase (a j))] at h
    exact h
  simp only [hperm, ← mul_assoc, ← Finset.sum_mul]

private theorem sourceRGRawColorContraction_translate
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (t : ℤ × ℤ)
    {r : ℕ} (d : JetKernelOneStepColorDatum r) {K' K : Fin r → SourceRGRawKernel}
    (hK : ∀ i, SourceRGRawTranslates p t (K' i) (K i)) :
    SourceRGRawTranslates p t (sourceRGRawColorContraction g r d K')
      (sourceRGRawColorContraction g r d K) := by
  let : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
  intro n a x
  by_cases hn : n = firstTreeRoleCount (jetKernelOneStepInputRole d.selection
      (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .external
  · subst n
    unfold sourceRGRawColorContraction sourceRGRawSector
    rw [dite_eq_left rfl, dite_eq_left rfl]
    exact sourceRGAlternatingContraction_translate g t d.family
      (fun i => d.length i ▸ d.even i) d.mask hK a x
  · simp only [sourceRGRawColorContraction, sourceRGRawSector, hn, dite_false, zero_mul]

/-- The actual signed Gaussian step preserves the simultaneous
translation law, using momentum cancellation on the contracted labels
(the proof of Theorem 5.34 [`thm:bulk-source-functional`]). -/
theorem sourceRGRawGaussianStep_translate
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (t : ℤ × ℤ)
    {K' K : SourceRGRawKernel} (hK : SourceRGRawTranslates p t K' K) :
    SourceRGRawTranslates p t (sourceRGRawGaussianStep g K') (sourceRGRawGaussianStep g K) := by
  intro n a x
  unfold sourceRGRawGaussianStep
  simp_rw [hK n a x, sourceRGRawColorContraction_translate g t _ (fun _ => hK) n a x,
    ← mul_assoc, tsum_mul_right]
  ring

/-- Translating the initial source field transports all the running
source differences. The ordinary input at each step is the sampled
jet kernel and supplies its existing character law. -/
theorem sourceRGSourceFieldDifference_translate
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    {F F' : Finset CoefficientRgEdge}
    (K : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (K' : CoefficientRgFiniteSource F' → SourceRGRawKernel)
    (t : ℤ × ℤ) (A : CoefficientRgFiniteSource F) (A' : CoefficientRgFiniteSource F')
    (hK : SourceRGRawTranslates D.shell.p t (K' A') (K A)) (j : ℕ) :
    SourceRGRawTranslates D.shell.p t
      (sourceRGSourceFieldDifference D shells H V K' j A')
      (sourceRGSourceFieldDifference D shells H V K j A) := by
  induction j with
  | zero => exact hK
  | succ j ih =>
    let O := sourceRGSourceFreeInput D shells H V j
    have hadd : SourceRGRawTranslates D.shell.p t
        (sourceRGRawAdd O.value (sourceRGSourceFieldDifference D shells H V K' j A'))
        (sourceRGRawAdd O.value (sourceRGSourceFieldDifference D shells H V K j A)) := by
      intro n a x
      simp only [sourceRGRawAdd, O.translate, ih n a x, add_mul]
    intro n a x
    simp only [sourceRGSourceFieldDifference, sourceRGRawNormalize, sourceRGRawSub]
    rw [sourceRGRawGaussianStep_translate (sourceRGPairing D shells j) t hadd n a x,
      sourceRGRawGaussianStep_translate (sourceRGPairing D shells j) t
        (K := O.value) (fun n a x => O.translate n a x t) n a x]
    ring

private theorem sourceRGVacuumContraction_translate
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (t : ℤ × ℤ)
    {r : ℕ} (d : SourceRGVacuumColorDatum r) {K' K : Fin r → SourceRGRawKernel}
    (hK : ∀ i, SourceRGRawTranslates p t (K' i) (K i)) :
    sourceRGVacuumContraction g r d K' = sourceRGVacuumContraction g r d K := by
  let : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
  let a : Fin _ → JetLeg := fun i => (Fin.cast d.vacuum i).elim0
  let x : Fin _ → ℤ × ℤ := fun i => (Fin.cast d.vacuum i).elim0
  have hx : (fun j => x j + t) = x := funext fun j => (Fin.cast d.vacuum j).elim0
  have hzero : jetWordMomentum p a = 0 := by
    let : IsEmpty (Fin _) := ⟨fun i => (Fin.cast d.vacuum i).elim0⟩
    simp [jetWordMomentum]
  have he := sourceRGAlternatingContraction_translate g t d.family
    (fun i => d.length i ▸ d.even i) d.mask hK a x
  rw [hx, hzero] at he
  simpa [sourceRGVacuumContraction, a, x, renormalizedLatticeCharacter, sourceMomentumDot] using he

/-- Each running scalar is invariant under a physical translation of
the source field. The complete vacuum word has zero external momentum,
so the finite-step identity has no residual phase. -/
theorem sourceRGSourceOnlyScaleTerm_translate
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    {F F' : Finset CoefficientRgEdge}
    (K : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (K' : CoefficientRgFiniteSource F' → SourceRGRawKernel)
    (t : ℤ × ℤ) (A : CoefficientRgFiniteSource F) (A' : CoefficientRgFiniteSource F')
    (hK : SourceRGRawTranslates D.shell.p t (K' A') (K A)) (j : ℕ) :
    sourceRGSourceOnlyScaleTerm D shells H V K' j A' =
      sourceRGSourceOnlyScaleTerm D shells H V K j A := by
  classical
  unfold sourceRGSourceOnlyScaleTerm sourceRGSourceOnlyIncrement
  refine tsum_congr fun r => tsum_congr fun d =>
    congrArg (fun z : ℂ => ((r + 1).factorial : ℂ)⁻¹ * z) ?_
  refine Finset.sum_congr rfl fun M _ => sourceRGVacuumContraction_translate _ t d ?_
  intro i
  by_cases hi : i ∈ M
  · simp only [hi, ite_true]
    exact sourceRGSourceFieldDifference_translate D shells H V K K' t A A' hK j
  · simp only [hi, ite_false]
    exact fun n a x => (sourceRGSourceFreeInput D shells H V j).translate n a x t

end TiltedIsing.Impl.RG

end
