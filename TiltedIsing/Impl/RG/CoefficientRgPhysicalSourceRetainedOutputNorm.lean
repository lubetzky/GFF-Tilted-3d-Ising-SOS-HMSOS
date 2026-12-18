-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceDatumNorm
import Mathlib.Tactic

/-! # Next-scale normalized mass of a retained source kernel -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The source-anchored positional weight is invariant under reordering
the retained fields, with the source position kept fixed. -/
theorem sourceRGRetainedPositionWeight_perm
    {n : ℕ} (x : Fin n → ℤ × ℤ) (π : Equiv.Perm (Fin n))
    {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t) :
    jetPositionWeight κ t (Fin.cons (0 : ℤ × ℤ) (x ∘ π)) =
      jetPositionWeight κ t (Fin.cons (0 : ℤ × ℤ) x) := by
  have h (y : Fin n → ℤ × ℤ) (σ : Equiv.Perm (Fin n)) :
      jetPositionWeight κ t (Fin.cons (0 : ℤ × ℤ) (y ∘ σ)) ≤
        jetPositionWeight κ t (Fin.cons (0 : ℤ × ℤ) y) := by
    let f : Fin (n + 1) → Fin (n + 1) := Fin.cons 0 (Fin.succ ∘ σ)
    have hf : Fin.cons (0 : ℤ × ℤ) (y ∘ σ) = Fin.cons (0 : ℤ × ℤ) y ∘ f := by
      funext i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [f]
      · simp [f, Function.comp_def]
    rw [hf]
    exact jetPositionWeight_comap_le _ _ hκ ht
  exact le_antisymm (h x π) (by simpa [Function.comp_def] using h (x ∘ π) π.symm)

/-- After the physical lattice representative is formed, external
antisymmetrization and the factorials of the connected step give the
next-scale mass bound. The inverse area of the representative is already
included in `W`. The smaller cutoff pays the retained jet orders while retaining the initial spatial weight
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedOutput_halfScaleMass_of_summable
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (W : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ)
    {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    let Y := (Fin n → JetLeg) × (Fin n → ℤ × ℤ)
    let input (u : Y) := jetPositionWeight κ s (Fin.cons (0 : ℤ × ℤ) u.2) *
      s ^ jetWordOrder u.1 * ‖W u.1 u.2‖
    let c : ℝ := ((r + 1).factorial : ℝ)⁻¹ *
      (n.factorial : ℝ) / (∏ i, ((a.words i).length.factorial : ℝ))
    let out (u : Y) := jetPositionWeight κ s (Fin.cons (0 : ℤ × ℤ) u.2) *
      (s / 2) ^ jetWordOrder u.1 *
      ‖(c : ℂ) * jetKernelOneStepAlternating W u.1 u.2‖ / (n.factorial : ℝ)
    Summable input → Summable out ∧
      (∑' u, out u) ≤
        (((r + 1).factorial : ℝ)⁻¹ / (∏ i, ((a.words i).length.factorial : ℝ))) *
          ∑' u, input u := by
  intro Y input c out hInput
  let v (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :=
    jetPositionWeight κ s (Fin.cons (0 : ℤ × ℤ) x) * s ^ jetWordOrder α
  have hhalf : 0 ≤ s / 2 := div_nonneg hs (by norm_num)
  have hv (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) : 0 ≤ v α x :=
    mul_nonneg (Real.exp_nonneg _) (pow_nonneg hs _)
  have hperm (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) (π : Equiv.Perm (Fin n)) :
      v (α ∘ π) (x ∘ π) = v α x := by
    have horder : jetWordOrder (α ∘ π) = jetWordOrder α :=
      Equiv.sum_comp π (fun i => (α i).2.order)
    unfold v
    rw [horder, sourceRGRetainedPositionWeight_perm x π hκ hs]
  let d : ℝ := ((r + 1).factorial : ℝ)⁻¹ / (∏ i, ((a.words i).length.factorial : ℝ))
  let major (u : Y) := v u.1 u.2 * ‖jetKernelOneStepAlternating W u.1 u.2‖
  have hAlt := sourceRGWeightedAlternatingNorm_le W v hv hperm hInput
  have hd : 0 ≤ d := by unfold d; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hcf : c = d * (n.factorial : ℝ) := by unfold c d; ring
  have hmajor : Summable (fun u => d * major u) := hAlt.1.mul_left d
  have hout (u : Y) : out u ≤ d * major u := by
    let x : Fin (n + 1) → ℤ × ℤ := Fin.cons (0 : ℤ × ℤ) u.2
    have hpow : (s / 2) ^ jetWordOrder u.1 ≤ s ^ jetWordOrder u.1 :=
      pow_le_pow_left₀ hhalf (by linarith) _
    have hweight : jetPositionWeight κ s x * (s / 2) ^ jetWordOrder u.1 ≤ v u.1 u.2 :=
      mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)
    unfold out major
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc, hcf]
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    calc
      _ = d * ((jetPositionWeight κ s x * (s / 2) ^ jetWordOrder u.1) *
          ‖jetKernelOneStepAlternating W u.1 u.2‖) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hweight (norm_nonneg _)) hd
  have hsum := hmajor.of_nonneg_of_le (fun u => div_nonneg
      (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg hhalf _)) (norm_nonneg _))
      (Nat.cast_nonneg _)) hout
  refine ⟨hsum, (hsum.tsum_le_tsum hout hmajor).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hAlt.2 hd

end TiltedIsing.Impl.RG
