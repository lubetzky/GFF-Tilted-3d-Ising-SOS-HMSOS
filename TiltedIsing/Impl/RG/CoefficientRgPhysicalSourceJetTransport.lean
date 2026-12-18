-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMatchedGram
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceSelectedGluing
public import TiltedIsing.Impl.RG.JetKernelOneStepRowTransport
import Mathlib.Tactic

/-! # Jet transport for the physical marked contraction -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators InnerProductSpace

/-- Strip the two jet scale powers from the physical pairing while
preserving its charge and translation laws (eq. (5.13) [`eq:infrared-endpoint-norm`]). -/
@[expose] noncomputable def sourceRGRescaledPairing
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (s : ℝ) :
    JetKernelOneStepPairingData p where
  value := jetKernelOneStepJetPairing s g.value
  translate t l m := by simp [jetKernelOneStepJetPairing, g.translate]
  color l m h := g.color l m (fun hzero => h (by simp [jetKernelOneStepJetPairing, hzero]))
  momentum l m h := g.momentum l m (fun hzero => h (by simp [jetKernelOneStepJetPairing, hzero]))

/-- The original signed contraction, with all occurrence factorials,
transports to the rescaled pairing and rescaled raw inputs. The sole
remaining factor is the jet weight on the retained word. This includes
a marked input whose coefficients are not translation covariant
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGAlternatingContraction_rescaleJets
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (ha : ∀ i, Even (a.words i).length)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (K : (i : Fin r) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    {s : ℝ} (hs : 0 < s) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    jetKernelOneStepAlternatingContraction a (jetKernelOneStepJetPairing s g)
        (fun i β y => (s : ℂ) ^ jetWordOrder β * K i β y) α x =
      (s : ℂ) ^ jetWordOrder α * jetKernelOneStepAlternatingContraction a g K α x := by
  classical
  unfold jetKernelOneStepAlternatingContraction jetKernelOneStepAlternating
  have hj (β : Fin n → JetLeg) (y : Fin n → ℤ × ℤ) :
      jetKernelOneStepNormalizedContraction a (jetKernelOneStepJetPairing s g)
        (fun i γ z => (s : ℂ) ^ jetWordOrder γ * K i γ z) β y =
      (s : ℂ) ^ jetWordOrder β * jetKernelOneStepNormalizedContraction a g K β y :=
    jetKernelOneStepNormalizedContraction_jet_transport a ha g K s hs β y
  simp_rw [hj]
  have horder (π : Equiv.Perm (Fin n)) : jetWordOrder (α ∘ π) = jetWordOrder α :=
    Equiv.sum_comp π (fun i => (α i).2.order)
  simp_rw [horder]
  rw [mul_left_comm ((s : ℂ) ^ jetWordOrder α)]
  apply congrArg ((n.factorial : ℂ)⁻¹ * ·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  ring

/-- Specialization to the actual masked raw color term. Every degree
uses the same transport, including the zero sectors outside the
retained degree (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawColorContraction_rescaleJets
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} [Nonempty (Fin r)] (d : JetKernelOneStepColorDatum r)
    (K : Fin r → SourceRGRawKernel) {s : ℝ} (hs : 0 < s) :
    ∀ n α x,
      sourceRGRawColorContraction (sourceRGRescaledPairing g s) r d
          (fun i n β y => (s : ℂ) ^ jetWordOrder β * K i n β y) n α x =
        (s : ℂ) ^ jetWordOrder α * sourceRGRawColorContraction g r d K n α x := by
  intro n α x
  by_cases h : n = d.external
  · subst n
    change sourceRGRawSector (n := d.external) _ d.external α x =
      _ * sourceRGRawSector (n := d.external) _ d.external α x
    simp only [sourceRGRawSector]
    have hmask :
        sourceRGRawMaskedInput d.family d.mask
          (fun i n β y => (s : ℂ) ^ jetWordOrder β * K i n β y) =
        fun i β y => (s : ℂ) ^ jetWordOrder β *
          sourceRGRawMaskedInput d.family d.mask K i β y := by
      funext i β y
      by_cases hm : d.mask i β <;> simp [sourceRGRawMaskedInput, hm]
    rw [hmask]
    exact sourceRGAlternatingContraction_rescaleJets d.family
      (fun i => (d.length i).symm ▸ d.even i) g.value _ hs α x
  · change sourceRGRawSector (n := d.external) _ n α x =
      _ * sourceRGRawSector (n := d.external) _ n α x
    simp only [sourceRGRawSector, dite_eq_right h, mul_zero]

end TiltedIsing.Impl.RG
