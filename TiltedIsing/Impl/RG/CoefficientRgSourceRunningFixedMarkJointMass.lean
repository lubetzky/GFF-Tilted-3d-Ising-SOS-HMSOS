-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkSeriesBudget
import Mathlib.Tactic

/-! # From counted arities to the joint Taylor mass -/

public section

namespace TiltedIsing.Impl.RG

/-- If each Taylor order has a summable row on every arity, a joint
scalar envelope over arity and order gives the absolute mass over all
datums on any support whose cardinality fits the radius. -/
theorem sourceRGFixedMarkSupport_sigmaMajorant_summable
    {E : Type*} [Fintype E] {I : ℕ → Type*}
    {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hPack : (Fintype.card E : ℝ) * r ≤ R)
    (a : (m : ℕ) → (Fin m → E) → (k : ℕ) → I k → ℝ) (B : ℕ → ℕ → ℝ)
    (ha : ∀ m e k i, 0 ≤ a m e k i) (hB : ∀ k m, 0 ≤ B k m)
    (hSum : Summable fun u : ℕ × ℕ => B u.1 (u.2 + 1))
    (hRow : ∀ m (e : Fin (m + 1) → E) k, Summable (a (m + 1) e k) ∧
      (∑' i, a (m + 1) e k i) * R ^ (m + 1) ≤ B k (m + 1)) :
    Summable fun u : Σ k, I k × ℕ =>
      (∑ e : Fin (u.2.2 + 1) → E, a (u.2.2 + 1) e u.1 u.2.1) * r ^ (u.2.2 + 1) := by
  classical
  let f (u : Σ k, I k × ℕ) :=
    (∑ e : Fin (u.2.2 + 1) → E, a (u.2.2 + 1) e u.1 u.2.1) * r ^ (u.2.2 + 1)
  have hf₀ (u : Σ k, I k × ℕ) : 0 ≤ f u :=
    mul_nonneg (Finset.sum_nonneg fun e _ => ha _ e _ _) (pow_nonneg hr _)
  have hf (k : ℕ) : Summable (fun u : I k × ℕ => f ⟨k, u⟩) :=
    sourceRGFixedMarkSupport_majorant_summable hR hr hPack
      (fun m e i => a m e k i) (B k) (fun m e i => ha m e k i) (hB k)
      (hSum.prod_factor k) (fun m e => hRow m e k)
  have hUpper (k m : ℕ) : (∑' i : I k, f ⟨k, i, m⟩) ≤ B k (m + 1) := by
    have hRpow : 0 < R ^ (m + 1) := pow_pos hR _
    have hrpow : 0 ≤ r ^ (m + 1) := pow_nonneg hr _
    have hsum (e : Fin (m + 1) → E) := (le_div_iff₀ hRpow).mpr (hRow m e k).2
    change (∑' i : I k, (∑ e : Fin (m + 1) → E, a (m + 1) e k i) * r ^ (m + 1)) ≤ _
    rw [tsum_mul_right, Summable.tsum_finsetSum (fun e _ => (hRow m e k).1)]
    calc
      _ ≤ (∑ _ : Fin (m + 1) → E, B k (m + 1) / R ^ (m + 1)) * r ^ (m + 1) :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun e _ => hsum e) hrpow
      _ = (B k (m + 1) / R ^ (m + 1)) * ((Fintype.card E : ℝ) * r) ^ (m + 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, mul_pow]
        ring
      _ ≤ (B k (m + 1) / R ^ (m + 1)) * R ^ (m + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hr) hPack _)
          (div_nonneg (hB _ _) hRpow.le)
      _ = _ := div_mul_cancel₀ _ hRpow.ne'
  have hBound (k : ℕ) : (∑' u : I k × ℕ, f ⟨k, u⟩) ≤ ∑' m, B k (m + 1) := by
    let g (u : ℕ × I k) := f ⟨k, u.2, u.1⟩
    have hg : Summable g := (hf k).prod_symm
    calc
      _ = ∑' u : ℕ × I k, g u := (Equiv.prodComm (I k) ℕ).tsum_eq g
      _ = ∑' m, ∑' i, f ⟨k, i, m⟩ := hg.tsum_prod
      _ ≤ _ := ((summable_prod_of_nonneg fun u => hf₀ ⟨k, u.2, u.1⟩).mp hg).2.tsum_le_tsum
        (hUpper k) (hSum.prod_factor k)
  have hOuter : Summable fun k => ∑' m, B k (m + 1) := (summable_prod_of_nonneg
    (fun u : ℕ × ℕ => hB u.1 (u.2 + 1))).mp hSum |>.2
  exact (summable_sigma_of_nonneg hf₀).mpr
    ⟨hf, hOuter.of_nonneg_of_le (fun k => tsum_nonneg (fun u => hf₀ ⟨k, u⟩)) hBound⟩

end TiltedIsing.Impl.RG

end
