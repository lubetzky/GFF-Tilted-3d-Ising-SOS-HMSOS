-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickMatchedIntegral
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickFlavorJets
import Mathlib.Tactic

/-! # The normalized ordered reference symbol as a sum of exact integrals -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The integral of the exact routed product of a connected signed
matching. The graph is rooted at the first retained occurrence.
The original datum normalization and the Wick permutation sign
are included. Nonzero reciprocal external momentum gives zero. -/
@[expose] noncomputable def coefficientRgReferenceWickRoutedIntegral
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 1)))
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) (α : Fin (n + 1) → Fin 4)
    (u : Fin (n + 1) → ℝ × ℝ) (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel D.shell.p) (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop) : ℂ :=
  if hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
    let root := A.owner (Fin.natAdd (q + q) (0 : Fin (n + 1)))
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let a := A.wickCenterCharges σ D.shell.p w α u
    jetKernelOneStepDatumNormalization A * ((Equiv.Perm.sign σ : ℤ) *
      ∫ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
        if (∑ i, infraredPhysicalMomenta D.shell.p α u i) = 0 then
          coefficientRgReferenceRoutedSymbol D z j A σ w α u d hd K mask (G.routeMomenta a k)
        else 0)
  else 0

/-- The actual signed ordered coefficient on the physical carrier,
tested with the full Fourier word, equals the sum of the exact routed
integrals of its Wick matchings. The original ordering sign multiplies
the entire sum. This equality is at a fixed selection datum; all leg
jets and the common flavor of each line are included
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem coefficientRgReferenceOrderedSymbol_eq_routedIntegrals_of_shellControl
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 1)))
    (heven : ∀ v, Even (A.words v).length)
    (α : Fin (n + 1) → Fin 4) (u : Fin (n + 1) → ℝ × ℝ)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel D.shell.p) (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    {κ ρ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true j))
      κ s c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hK : ∀ v, (K v).FiniteAt κ ρ s)
    (hExact : ∀ v, (K v).ExactMomentumSupport (jetEnlargedSamplingRadius D j))
    (hu : JetPhysicalCarrier D.shell.p (jetEnlargedSamplingRadius D j) α u) :
    let g := sourceRGShellPairing D (criticalComplexShells D z true j)
    let M (v : Fin r) (c : Fin (A.words v).length → JetLeg) :=
      mask v (fun i => (c (Fin.cast (hd v).symm i)).1)
    coefficientRgOrderedSymbol
        (jetKernelOneStepNormalizedContraction A g.value (jetKernelOneStepMaskedInput A M K)) α u =
      A.wickSign * ∑ σ : Equiv.Perm (Fin q), ∑ w : Fin q → Fin 2,
        coefficientRgReferenceWickRoutedIntegral D z j A σ w α u d hd K mask := by
  intro g M
  let pivot (v : Fin r) : Fin (A.words v).length := ⟨0, by rw [hd]; omega⟩
  let ret : Fin (n + 1) → Fin (q + q + (n + 1)) := Fin.natAdd (q + q)
  let pin := ret (0 : Fin (n + 1))
  let root := A.owner pin
  let piv := A.vertexPivotsAt pivot pin
  have hword (v : Fin r) : 2 ≤ (A.words v).length := by rw [hd]; omega
  have hp : (A.words root).get (piv root) = pin := by
    change (A.words (A.owner pin)).get (Function.update pivot (A.owner pin) (A.wordSlot pin)
      (A.owner pin)) = pin
    rw [Function.update_self, A.get_wordSlot]
  let X := {x : Fin (q + q + (n + 1)) → ℤ × ℤ // x pin = 0}
  let E := (Equiv.subtypeEquivRight (fun x : Fin (q + q + (n + 1)) → ℤ × ℤ =>
    show x pin = 0 ↔ x ((A.words root).get (piv root)) = 0 by rw [hp])).trans
      (A.vertexPositionEquiv piv root (ℤ × ℤ))
  let V := jetKernelOneStepMaskedInput A M K
  let T (m : Fin (n + 1) → JetMultiIndex) (σ : Equiv.Perm (Fin q))
      (b : Fin (q + q) → JetLeg) (x : X) :=
    jetWickMatchingTerm A g.value V σ (fun i =>
      (Fin.append b (fun l => (α l, m l)) i, x.val i)) *
        (jetSymbolPhase α u (x.val ∘ ret) * jetWordMultiplier α m u)
  have hT (m : Fin (n + 1) → JetMultiIndex) (σ : Equiv.Perm (Fin q))
      (b : Fin (q + q) → JetLeg) : Summable (T m σ b) := by
    apply E.symm.summable_iff.mp
    apply Summable.of_norm
    have h := coefficientRgReferenceWickMatching_pinnedSummable_of_shellControl
      A piv root hword M K S hκ hρ hK (Fin.append b (fun l => (α l, m l))) σ
    have ht (x : X) : ‖jetSymbolPhase α u (x.val ∘ ret)‖ = 1 := by
      simp [jetSymbolPhase, Complex.norm_exp]
    apply (h.mul_right ‖jetWordMultiplier α m u‖).congr
    intro x
    dsimp only [T, Function.comp_apply]
    rw [norm_mul, norm_mul, ht, one_mul]
    rfl
  rw [(coefficientRgOrderedSymbol_eq_wickExpansion_of_shellControl A pivot hword heven
    M K S hκ hρ hK α u).2]
  have h₁ :
      (∑ m, (∑ σ, ∑ b, ∑' x : X,
        jetWickMatchingTerm A g.value V σ (fun i =>
          (Fin.append b (fun l => (α l, m l)) i, x.val i)) *
            jetSymbolPhase α u (x.val ∘ ret)) * jetWordMultiplier α m u) =
      ∑ σ, ∑ w : Fin q → Fin 2, ∑ m₀ : Fin (q + q) → JetMultiIndex, ∑ m : Fin (n + 1) → JetMultiIndex,
        ∑' x, T m σ (coefficientRgReferenceWickJetWord σ w m₀) x := by
    simp only [Finset.sum_mul, ← tsum_mul_right, mul_assoc]
    change (∑ m, ∑ σ, ∑ b, ∑' x, T m σ b x) = _
    rw [Finset.sum_comm]
    congr 1
    funext σ
    have ht (m : Fin (n + 1) → JetMultiIndex) :
        (∑ b, ∑' x, T m σ b x) =
          ∑ w : Fin q → Fin 2, ∑ m₀ : Fin (q + q) → JetMultiIndex,
            ∑' x, T m σ (coefficientRgReferenceWickJetWord σ w m₀) x :=
      coefficientRgReferenceWickMatching_test_labelSum_eq_flavorJetSum_of_summable
        D (criticalComplexShells D z true j) A M K σ (fun l => (α l, m l))
        (fun x : X => x.val) (fun x => jetSymbolPhase α u (x.val ∘ ret) * jetWordMultiplier α m u)
        (hT m σ)
    simp_rw [ht]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.sum_comm]
  change (jetKernelOneStepDatumNormalization A * A.wickSign) * _ = _
  rw [h₁, mul_comm (jetKernelOneStepDatumNormalization A) A.wickSign, mul_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  · rw [coefficientRgReferenceWickRoutedIntegral, dite_eq_left hc]
    let J := Fin.appendEquiv (α := JetMultiIndex) (q + q) (n + 1)
    rw [← Fintype.sum_prod_type' (fun m₀ m => ∑' x, T m σ
      (coefficientRgReferenceWickJetWord σ w m₀) x)]
    have h := coefficientRgReferenceWickMatching_pinnedSymbol_eq_integral D z j hz A σ hc
      w α u d hd K mask S hκ hρ hK hExact hu
    refine (congrArg (jetKernelOneStepDatumNormalization A * ·) ?_).trans h
    apply Fintype.sum_equiv J
    intro m
    apply tsum_congr
    intro x
    have hb : (fun i => (Fin.append (Fin.append (jetBlackLabel ∘ w ∘ σ.symm) (jetWhiteLabel ∘ w)) α i,
        J m i)) = Fin.append (coefficientRgReferenceWickJetWord σ w m.1) (fun l => (α l, m.2 l)) := by
      funext i
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i <;>
        simp [J, coefficientRgReferenceWickJetWord]
    have hm : J m ∘ ret = m.2 := by
      funext l
      simp [J, ret]
    dsimp only [T]
    apply congrArg₂ (· * ·)
    · exact congrArg (fun a : Fin (q + q + (n + 1)) → JetLeg =>
        jetWickMatchingTerm A g.value V σ (fun i => (a i, x.val i))) hb.symm
    · exact congrArg (fun m => jetSymbolPhase α u (x.val ∘ ret) * jetWordMultiplier α m u)
        hm.symm
  · simp [T, jetWickMatchingTerm, hc, coefficientRgReferenceWickRoutedIntegral]

end TiltedIsing.Impl.RG
