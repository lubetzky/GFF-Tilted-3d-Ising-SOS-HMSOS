-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickRoutedWord
import Mathlib.Tactic

/-! # Complete symbol classes in the routed incoming product -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Moving the complete Fourier phase and all leg multipliers through
the occurrence partition splits them into the factors of the incoming
words. The pin of each child is arbitrary. -/
theorem jetRoutedWord_product_eq_vertexFactors {r N : ℕ} (n : Fin r → ℕ)
    (π : (Σ i : Fin r, Fin (n i + 2)) ≃ Fin N)
    (α : Fin N → Fin 4) (q : Fin N → ℝ × ℝ)
    (m : (i : Fin r) → Fin (n i + 2) → JetMultiIndex)
    (x : (i : Fin r) → Fin (n i + 2) → ℤ × ℤ) :
    let slot (i : Fin r) (j : Fin (n i + 2)) := π ⟨i, j⟩
    jetSymbolPhase α q (fun j => x (π.symm j).1 (π.symm j).2) *
        jetWordMultiplier α (fun j => m (π.symm j).1 (π.symm j).2) q =
      ∏ i, jetSymbolPhase (α ∘ slot i) (q ∘ slot i) (x i) *
        jetWordMultiplier (α ∘ slot i) (m i) (q ∘ slot i) := by
  intro slot
  rw [Finset.prod_mul_distrib]
  congr 1
  · unfold jetSymbolPhase
    rw [← π.sum_comp, Fintype.sum_sigma]
    simp only [slot, Function.comp_apply, Finset.mul_sum, Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    rw [π.symm_apply_apply]
  · unfold jetWordMultiplier
    rw [← π.prod_comp, Fintype.prod_sigma]
    simp only [slot, Function.comp_apply]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    rw [π.symm_apply_apply]

/-- The joint pinned incoming sum, with the complete phase and both
internal and retained leg multipliers, depends only on the incoming
symbols on this physical reciprocal branch. An occurrence partition
lists each original slot once, so there is no new permutation sign
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem coefficientRgReferenceRoutedVertexProduct_eq_symbols
    {p : Fin 2 → ℝ × ℝ} {r N : ℕ} (n : Fin r → ℕ)
    (π : (Σ i : Fin r, Fin (n i + 2)) ≃ Fin N)
    (K : Fin r → JetKernel p) {κ ρ s R : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : ∀ i, (K i).FiniteAt κ ρ s)
    (pin : (i : Fin r) → Fin (n i + 2)) (α : Fin N → Fin 4) (q : Fin N → ℝ × ℝ)
    (mask : (i : Fin r) → (Fin (n i + 2) → Fin 4) → Prop) :
    let slot (i : Fin r) (j : Fin (n i + 2)) := π ⟨i, j⟩
    let X (i : Fin r) := (Fin (n i + 2) → JetMultiIndex) × JetAnchoredPositionTupleAt (n i + 1) (pin i)
    let x (b : (i : Fin r) → X i) (j : Fin N) := (b (π.symm j).1).2.val (π.symm j).2
    let m (b : (i : Fin r) → X i) (j : Fin N) := (b (π.symm j).1).1 (π.symm j).2
    (∀ i, JetPhysicalCarrier p R (α ∘ slot i) (q ∘ slot i)) →
    (∑' b : (i : Fin r) → X i,
      (∏ i, if mask i (α ∘ slot i) then
        (K i).value (n i + 2) (fun j => (α (slot i j), (b i).1 j)) (b i).2.val else 0) *
        (jetSymbolPhase α q (x b) * jetWordMultiplier α (m b) q)) =
      ∏ i, if mask i (α ∘ slot i) then (K i).symbol (n i + 1) (α ∘ slot i) (q ∘ slot i) else 0 := by
  intro slot X x m hc
  refine (tsum_congr fun b => ?_).trans
    (coefficientRgReferenceVertexProduct_eq_symbols_of_carriers n K hκ hρ hs hK pin
      (fun i => α ∘ slot i) (fun i => q ∘ slot i) mask hc)
  rw [show jetSymbolPhase α q (x b) * jetWordMultiplier α (m b) q = _ from
    jetRoutedWord_product_eq_vertexFactors n π α q (fun i => (b i).1) (fun i => (b i).2.val),
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact (mul_assoc _ _ _).symm

end TiltedIsing.Impl.RG
