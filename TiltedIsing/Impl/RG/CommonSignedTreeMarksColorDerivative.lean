-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPhysicalContractionDerivative

import Mathlib.Tactic

/-! # Signed covariance marks in the alternating color operator -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

/-- Sum the signed covariance marks in the ordered physical row.
The pin phase restores the original external positions and the factor
(c^{-1}) restores the contracted field and retained jet units. -/
@[expose] noncomputable def physicalNormalizedContractionMarks
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (g dg : JetKernelOneStepPairingData p) (s cΓ : ℝ)
    (K : Fin (r + 1) → JetKernel p)
    (α : Fin a.external → JetLeg) (x : Fin a.external → ℤ × ℤ) : ℂ :=
  let pin : Fin a.external := ⟨0, by have hn := a.nonconstant; change 2 ≤ a.external at hn; omega⟩
  let c : ℂ := (((cΓ * s : ℝ) : ℂ)⁻¹) ^ a.pairs * (s : ℂ) ^ jetWordOrder α
  let y := fun i => x i - x pin
  let G := jetKernelOneStepUnitPairing s cΓ g.value
  let dG := jetKernelOneStepUnitPairing s cΓ dg.value
  let F := jetKernelOneStepMaskedInput a.family a.mask (fun i => ((K i).rescaleJets s).smul 1)
  renormalizedLatticeCharacter (jetWordMomentum p α) (x pin) *
    ((c⁻¹ * jetKernelOneStepDatumNormalization a.family) *
      ∑' z : Fin (a.pairs + a.pairs) → JetLeg × (ℤ × ℤ),
        jetWickCompleteSignedMarks a.family G dG F (jetKernelOneStepOccurrences z α y))

/-- The finite exterior average acts on the signed derivative with the
same permutation signs as on the original production color operator. -/
theorem oneStepColorContraction_hasDerivAt_signedMarks
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (g dg : JetKernelOneStepPairingData p) (κ b s c₁ cΓ d : ℝ)
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (T : JetKernelTreeShellControl dg κ s (d * c₁) (d * cΓ))
    (hd : 0 < d) (hb : 0 < b)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt κ b s)
    (α : Fin a.external → JetLeg) (x : Fin a.external → ℤ × ℤ) :
    HasDerivAt (fun θ : ℂ => (JetKernel.oneStepColorContraction (g.perturb dg θ)
      (r + 1) a K).value a.external α x)
      (jetKernelOneStepAlternating (physicalNormalizedContractionMarks a g dg s (2 * cΓ) K) α x) 0 := by
  have hrow (l : Fin a.external → JetLeg) (u : Fin a.external → ℤ × ℤ) :
      HasDerivAt (fun θ : ℂ =>
        jetKernelOneStepNormalizedContraction a.family (g.perturb dg θ).value
          (jetKernelOneStepMaskedInput a.family a.mask K) l u)
        (physicalNormalizedContractionMarks a g dg s (2 * cΓ) K l u) 0 := by
    let pin : Fin a.external := ⟨0, by have hn := a.nonconstant; change 2 ≤ a.external at hn; omega⟩
    let y := fun i => u i - u pin
    have hy : y pin = 0 := sub_self _
    obtain ⟨_, h⟩ := physicalNormalizedContraction_hasDerivAt_signedMarks a g dg κ b s c₁ cΓ d
      S T hd hb K hK l y hy
    have h' := h.const_mul (renormalizedLatticeCharacter (jetWordMomentum p l) (u pin))
    refine h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ => ?_)
    have ht := jetKernelTree_masked_normalized_translate (g.perturb dg θ) a.family
      (fun i => (a.length i).symm ▸ a.even i) a.mask K l y (u pin)
    simp only [y, sub_add_cancel] at ht
    exact ht.trans (mul_comm _ _)
  have havg := HasDerivAt.const_mul ((a.external.factorial : ℂ)⁻¹)
    (HasDerivAt.fun_sum (u := Finset.univ) (fun (π : Equiv.Perm (Fin a.external)) _ =>
      (hrow (α ∘ π) (x ∘ π)).const_mul (Equiv.Perm.sign π : ℂ)))
  refine havg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ => ?_)
  exact JetKernel.oneStepColorContraction_value (g.perturb dg θ) (r + 1) a K α x

/-- The derivative coefficient of the production selected datum, with
its original sibling factorial and normalization (at ratio one). -/
@[expose] noncomputable def signedCovarianceDatumCoefficient
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (g dg : JetKernelOneStepPairingData p) (s cΓ : ℝ)
    (K : Fin (r + 1) → JetKernel p)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) : ℂ :=
  if hn : n = a.external then
    ((Nat.factorial (r + 1) : ℂ)⁻¹) *
      jetKernelOneStepAlternating (physicalNormalizedContractionMarks a g dg s (2 * cΓ) K)
        (α ∘ Fin.cast hn.symm) (x ∘ Fin.cast hn.symm)
  else 0

/-- The actual selected datum has the signed marked derivative at every
coefficient, with a zero derivative in the other output sectors. -/
theorem normalizedDatum_hasDerivAt_signedCovarianceCoefficient
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (g dg : JetKernelOneStepPairingData p) (κ b s c₁ cΓ d : ℝ)
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (T : JetKernelTreeShellControl dg κ s (d * c₁) (d * cΓ))
    (hd : 0 < d) (hb : 0 < b)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt κ b s)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    HasDerivAt (fun θ : ℂ => (jetPropagatorMarkNormalizedDatum a g dg K 1 θ).value n α x)
      (signedCovarianceDatumCoefficient a g dg s cΓ K n α x) 0 := by
  by_cases hn : n = a.external
  · subst n
    simp only [signedCovarianceDatumCoefficient, dite_true, Fin.cast_refl, Function.comp_id]
    have h := (oneStepColorContraction_hasDerivAt_signedMarks a g dg κ b s c₁ cΓ d
      S T hd hb K hK α x).const_mul ((Nat.factorial (r + 1) : ℂ)⁻¹)
    simpa only [jetPropagatorMarkNormalizedDatum, JetKernel.normalize, JetKernel.smul,
      inv_one, one_pow, one_mul] using h
  · rw [signedCovarianceDatumCoefficient, dite_eq_right hn]
    have hz (θ : ℂ) : (jetPropagatorMarkNormalizedDatum a g dg K 1 θ).value n α x = 0 := by
      unfold JetKernelOneStepColorDatum.external at hn
      simp [jetPropagatorMarkNormalizedDatum, JetKernel.normalize, JetKernel.smul,
        JetKernel.oneStepColorContraction, JetKernel.oneStepMaskedContraction, JetKernel.oneStepSector, hn]
    exact (hasDerivAt_const (x := (0 : ℂ)) (c := (0 : ℂ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hz)

end TiltedIsing.Impl.RG.Packet3
