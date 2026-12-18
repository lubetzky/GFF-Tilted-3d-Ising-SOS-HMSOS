-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickOrderedExpansion
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
import Mathlib.Tactic

/-! # Flavor and derivative labels in the complete signed matching -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The common flavor of each line and all its independent incoming
leg jets give the complete paired internal word. The black flavor
uses the inverse of the Wick permutation on row indices. -/
@[expose] def coefficientRgReferenceWickJetWord {q : ℕ}
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (m : Fin (q + q) → JetMultiIndex) : Fin (q + q) → JetLeg :=
  fun i => (Fin.append (jetBlackLabel ∘ w ∘ σ.symm) (jetWhiteLabel ∘ w) i, m i)

private theorem referenceWickJetWord_injective {q : ℕ} (σ : Equiv.Perm (Fin q)) :
    Function.Injective (fun wm : (Fin q → Fin 2) × (Fin (q + q) → JetMultiIndex) =>
      coefficientRgReferenceWickJetWord σ wm.1 wm.2) := by
  intro u v h
  have hW (w : Fin 2) : infraredLabelFlavor (jetWhiteLabel w) = w := by fin_cases w <;> decide
  apply Prod.ext
  · funext e
    have he := congrArg (fun b : Fin (q + q) → JetLeg =>
      infraredLabelFlavor (b (Fin.natAdd q e)).1) h
    simpa only [coefficientRgReferenceWickJetWord, Fin.append_right, Function.comp_apply, hW] using he
  · exact congrArg (fun b : Fin (q + q) → JetLeg => fun i => (b i).2) h

/-- For the actual reference shell and a fixed Wick permutation only
the common flavor of each paired line is constrained. All derivatives
remain in the finite sum. This gives a signed equality at every
pinned position and for arbitrary inherited words
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem coefficientRgReferenceWickMatching_labelSum_eq_flavorJetSum
    (D : AdaptedInfraredCutoffData) (F : Fin 2 → ℝ × ℝ → ℂ) {r q n : ℕ}
    (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (mask : (i : Fin r) → (Fin (A.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel D.shell.p) (σ : Equiv.Perm (Fin q))
    (a : Fin n → JetLeg) (x : Fin (q + q + n) → ℤ × ℤ) :
    let M (b : Fin (q + q) → JetLeg) := jetWickMatchingTerm A (sourceRGShellPairing D F).value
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
    let C := jetKernelOneStepCovariance (sourceRGShellPairing D F).value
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
        simp only [C, jetKernelOneStepCovariance, sourceRGShellPairing,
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
theorem coefficientRgReferenceWickMatching_test_labelSum_eq_flavorJetSum_of_summable
    (D : AdaptedInfraredCutoffData) (F : Fin 2 → ℝ × ℝ → ℂ) {r q n : ℕ}
    (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (mask : (i : Fin r) → (Fin (A.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel D.shell.p) (σ : Equiv.Perm (Fin q)) (a : Fin n → JetLeg)
    {X : Type*} (x : X → Fin (q + q + n) → ℤ × ℤ) (test : X → ℂ) :
    let M (b : Fin (q + q) → JetLeg) (y : X) :=
      jetWickMatchingTerm A (sourceRGShellPairing D F).value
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
      (coefficientRgReferenceWickMatching_labelSum_eq_flavorJetSum D F A mask K σ a (x y))
  rw [← Summable.tsum_finsetSum (fun b _ => hM b)]
  simp_rw [h]
  rw [Summable.tsum_finsetSum (fun w _ => summable_sum (fun m _ => hM
    (coefficientRgReferenceWickJetWord σ w m)))]
  apply Finset.sum_congr rfl
  intro w _
  exact Summable.tsum_finsetSum (fun m _ => hM (coefficientRgReferenceWickJetWord σ w m))

end TiltedIsing.Impl.RG
