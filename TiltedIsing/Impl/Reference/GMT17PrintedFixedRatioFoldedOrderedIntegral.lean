-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedPinnedMatching
public import TiltedIsing.Impl.RG.CoefficientRgReferenceOrderedSymbol
import all TiltedIsing.Impl.RG.CoefficientRgReferenceWickFlavorJets
import Mathlib.Tactic

/-! # Ordered coefficients of the folded Taylor contraction -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem foldedTaylorMatching_labelSum_eq_flavorJetSum
    (F : Fin 2 → ℝ × ℝ → ℂ) {r q n : ℕ}
    (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (mask : (i : Fin r) → (Fin (A.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel chartCellFermi) (σ : Equiv.Perm (Fin q))
    (a : Fin n → JetLeg) (x : Fin (q + q + n) → ℤ × ℤ) :
    let M (b : Fin (q + q) → JetLeg) := jetWickMatchingTerm A (printedFoldedPairing F).value
      (jetKernelOneStepMaskedInput A mask K) σ (fun i => (Fin.append b a i, x i))
    (∑ b, M b) = ∑ w : Fin q → Fin 2, ∑ m : Fin (q + q) → JetMultiIndex,
      M (coefficientRgReferenceWickJetWord σ w m) := by
  intro M
  let W (wm : (Fin q → Fin 2) × (Fin (q + q) → JetMultiIndex)) :=
    coefficientRgReferenceWickJetWord σ wm.1 wm.2
  have hsub : Function.support M ⊆ Set.range W := by
    intro b hb
    change M b ≠ 0 at hb
    have hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ := by
      by_contra hn
      exact hb (by simp [M, jetWickMatchingTerm, hn])
    let C := jetKernelOneStepCovariance (printedFoldedPairing F).value
      (fun i => (b i, x (Fin.castAdd n i)))
    have hC : gaussianMomentCoefficient C σ ≠ 0 := by
      intro hz
      apply hb
      simp only [M, jetWickMatchingTerm, ite_eq_left hc, Fin.append_left]
      change _ * gaussianMomentCoefficient C σ = 0
      rw [hz, mul_zero]
    let w (e : Fin q) := infraredLabelFlavor (b (Fin.natAdd q e)).1
    have hline (e : Fin q) :
        ((b (Fin.castAdd q (σ e))).1.val % 2 = 0 ∧
          (b (Fin.natAdd q e)).1.val % 2 = 1 ∧
          infraredLabelFlavor (b (Fin.castAdd q (σ e))).1 = w e) := by
      have he := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hC).2 e (Finset.mem_univ e)
      by_contra h
      exact he (by
        simp only [C, jetKernelOneStepCovariance, printedFoldedPairing,
          jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing]
        exact ite_eq_right h)
    have hbLabel (l : Fin 4) (h : l.val % 2 = 0) :
        jetBlackLabel (infraredLabelFlavor l) = l := by
      fin_cases l <;> first | rfl | contradiction
    have hwLabel (l : Fin 4) (h : l.val % 2 = 1) :
        jetWhiteLabel (infraredLabelFlavor l) = l := by
      fin_cases l <;> first | rfl | contradiction
    refine ⟨(w, fun i => (b i).2), funext (fun i => Fin.addCases (fun e => ?_) (fun e => ?_) i)⟩
    · have h := hline (σ.symm e)
      rw [Equiv.apply_symm_apply] at h
      simp only [W, coefficientRgReferenceWickJetWord, Fin.append_left, Function.comp_apply]
      exact Prod.ext ((congrArg jetBlackLabel h.2.2).symm.trans (hbLabel _ h.1)) rfl
    · simp only [W, coefficientRgReferenceWickJetWord, Fin.append_right, Function.comp_apply]
      exact Prod.ext (hwLabel _ (hline e).2.1) rfl
  let E := Equiv.ofInjective W (referenceWickJetWord_injective σ)
  calc
    _ = ∑' b, M b := (tsum_fintype M).symm
    _ = ∑' b : Set.range W, M b.val := (tsum_subtype_eq_of_support_subset hsub).symm
    _ = ∑' wm, M (W wm) := (E.tsum_eq (fun b : Set.range W => M b.val)).symm
    _ = _ := (tsum_fintype (M ∘ W)).trans (Fintype.sum_prod_type _)

/-- The flavor reduction survives an absolutely convergent spatial
test. The spatial coordinate map and the test are shared by the
two sums, and the output word is kept fixed. -/
private theorem foldedTaylorMatching_test_labelSum_eq_flavorJetSum_of_summable
    (F : Fin 2 → ℝ × ℝ → ℂ) {r q n : ℕ}
    (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (mask : (i : Fin r) → (Fin (A.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel chartCellFermi) (σ : Equiv.Perm (Fin q)) (a : Fin n → JetLeg)
    {X : Type*} (x : X → Fin (q + q + n) → ℤ × ℤ) (test : X → ℂ) :
    let M (b : Fin (q + q) → JetLeg) (y : X) :=
      jetWickMatchingTerm A (printedFoldedPairing F).value
        (jetKernelOneStepMaskedInput A mask K) σ (fun i => (Fin.append b a i, x y i)) * test y
    (∀ b, Summable (M b)) →
    (∑ b, ∑' y, M b y) = ∑ w : Fin q → Fin 2, ∑ m : Fin (q + q) → JetMultiIndex,
      ∑' y, M (coefficientRgReferenceWickJetWord σ w m) y := by
  intro M hM
  have h (y : X) :
      (∑ b, M b y) = ∑ w : Fin q → Fin 2, ∑ m : Fin (q + q) → JetMultiIndex,
        M (coefficientRgReferenceWickJetWord σ w m) y := by
    dsimp only [M]
    simp only [← Finset.sum_mul]
    exact congrArg (· * test y)
      (foldedTaylorMatching_labelSum_eq_flavorJetSum F A mask K σ a (x y))
  rw [← Summable.tsum_finsetSum (fun b _ => hM b)]
  simp_rw [h]
  rw [Summable.tsum_finsetSum (fun w _ => summable_sum (fun m _ => hM
    (coefficientRgReferenceWickJetWord σ w m)))]
  apply Finset.sum_congr rfl
  intro w _
  exact Summable.tsum_finsetSum (fun m _ => hM (coefficientRgReferenceWickJetWord σ w m))

/-- The integral of the exact routed product of a connected signed
matching. The graph is rooted at the first retained occurrence.
The original datum normalization and the Wick permutation sign
are included. Nonzero reciprocal external momentum gives zero. -/
@[expose] noncomputable def foldedTaylorWickRoutedIntegral
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℝ) (j : ℕ)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 1)))
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) (α : Fin (n + 1) → Fin 4)
    (u : Fin (n + 1) → ℝ × ℝ) (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel chartCellFermi) (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop) : ℂ :=
  if hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
    let root := A.owner (Fin.natAdd (q + q) (0 : Fin (n + 1)))
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let a := A.wickCenterCharges σ chartCellFermi w α u
    jetKernelOneStepDatumNormalization A * ((Equiv.Perm.sign σ : ℤ) *
      ∫ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
        if (∑ i, infraredPhysicalMomenta chartCellFermi α u i) = 0 then
          let π := A.routedSlotsEquiv d hd
          let slot (v : Fin r) (i : Fin (d v + 2)) := π ⟨v, i⟩
          let b := Fin.append (Fin.append (jetBlackLabel ∘ w ∘ σ.symm) (jetWhiteLabel ∘ w)) α
          let t := referenceWickAngularMomentum ∘ G.routeMomenta a k
          let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
          (∏ e, printedFixedRatioFoldedCausalTaylorMultiplier D z j (w e) (t e)) *
            ∏ v, if mask v (b ∘ slot v) then
              (K v).symbol (d v + 1) (b ∘ slot v) (ℓ ∘ slot v) else 0
        else 0)
  else 0

/-- The actual signed ordered coefficient on the physical carrier,
tested with the full Fourier word, equals the sum of the exact routed
integrals of its Wick matchings. The original ordering sign multiplies
the entire sum. This equality is at a fixed selection datum; all leg
jets and the common flavor of each line are included
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem foldedTaylorOrderedSymbol_eq_routedIntegrals_of_shellControl
    (D : AdaptedInfraredCutoffData) (E₀ : InfraredShellData) (w₀ z : ℕ → ℝ)
    (hz : z 0 = 0) {j : ℕ} (hj : 1 ≤ j) (hguard : ∀ k ≤ j, |z k| ≤ 1 / 96)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 1)))
    (heven : ∀ v, Even (A.words v).length)
    (α : Fin (n + 1) → Fin 4) (u : Fin (n + 1) → ℝ × ℝ)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel chartCellFermi) (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    {κ ρ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (printedFixedRatioFoldedLine E₀ w₀ z j 1)
      κ s c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hK : ∀ v, (K v).FiniteAt κ ρ s)
    (hExact : ∀ v, (K v).ExactMomentumSupport (chartCellSamplingRadius E₀ j))
    (hu : JetPhysicalCarrier chartCellFermi (chartCellSamplingRadius E₀ j) α u) :
    let g := printedFixedRatioFoldedLine E₀ w₀ z j 1
    let M (v : Fin r) (c : Fin (A.words v).length → JetLeg) :=
      mask v (fun i => (c (Fin.cast (hd v).symm i)).1)
    coefficientRgOrderedSymbol
        (jetKernelOneStepNormalizedContraction A g.value (jetKernelOneStepMaskedInput A M K)) α u =
      A.wickSign * ∑ σ : Equiv.Perm (Fin q), ∑ w : Fin q → Fin 2,
        foldedTaylorWickRoutedIntegral D z j A σ w α u d hd K mask := by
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
      by
        have hg : g = printedFoldedPairing (printedFixedRatioFoldedCausalTaylorMultiplier D z j) :=
          printedFixedRatioFoldedLine_eq_causalTaylorPair D E₀ w₀ z hz hj hguard
        simpa only [T, ← hg] using
          foldedTaylorMatching_test_labelSum_eq_flavorJetSum_of_summable
            (printedFixedRatioFoldedCausalTaylorMultiplier D z j) A M K σ (fun l => (α l, m l))
            (fun x : X => x.val) (fun x => jetSymbolPhase α u (x.val ∘ ret) * jetWordMultiplier α m u)
            (by simpa only [T, ← hg] using hT m σ)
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
  · rw [foldedTaylorWickRoutedIntegral, dite_eq_left hc]
    let J := Fin.appendEquiv (α := JetMultiIndex) (q + q) (n + 1)
    rw [← Fintype.sum_prod_type' (fun m₀ m => ∑' x, T m σ
      (coefficientRgReferenceWickJetWord σ w m₀) x)]
    have h := foldedTaylorWickMatching_pinnedSymbol_eq_integral D E₀ w₀ z hz hj hguard A σ hc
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
  · simp [T, jetWickMatchingTerm, hc, foldedTaylorWickRoutedIntegral]

end TiltedIsing.Impl.Reference.GMT17Printed
