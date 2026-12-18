-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeNormalStep
import Mathlib.Tactic

/-!
# Positive sums with one distinguished input

The other
inputs are charged by their positive endpoint mass, before signed summation.
The distinguished slot is counted once for each possible position.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The marked slot has its own index type; all other slots use the
unmarked family. No unused child choice is included at the marked slot. -/
@[expose] def JetKernelTreeMarkedSlotIndex (I J : Type) {r : ℕ}
    (i j : Fin r) : Type _ := if j = i then J else I

/-- The literal kernel in a selected marked or unmarked slot. -/
@[expose] noncomputable def jetKernelTreeMarkedSlot
    {p : Fin 2 → ℝ × ℝ} {I J : Type} (K : I → JetKernel p)
    (M : J → JetKernel p) {r : ℕ} (i j : Fin r) :
    JetKernelTreeMarkedSlotIndex I J i j → JetKernel p := fun t =>
  if hj : j = i then M (cast (by simp [JetKernelTreeMarkedSlotIndex, hj]) t)
  else K (cast (by simp [JetKernelTreeMarkedSlotIndex, hj]) t)

/-- Every arity, marked slot, datum and independent child choice. -/
abbrev JetKernelTreeMarkedBranchingIndex {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (h : ℕ) (I J : Type) :=
  Σ r : ℕ, Σ i : Fin (r + 2), G.branchingDatum h (r + 2) ×
    ((j : Fin (r + 2)) → JetKernelTreeMarkedSlotIndex I J i j)

/-- The signed contraction with exactly one distinguished child,
including the original factorial and normalization. -/
@[expose] noncomputable def jetKernelTreeMarkedBranchingTerm
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    {I J : Type} (K : I → JetKernel p) (M : J → JetKernel p) (ζ : ℂ)
    (t : JetKernelTreeMarkedBranchingIndex G h I J) : JetKernel p :=
  ((G.branching h (t.1 + 2) t.2.2.1
    (fun j => jetKernelTreeMarkedSlot K M t.2.1 j (t.2.2.2 j))).smul
      ((Nat.factorial (t.1 + 2) : ℂ)⁻¹)).normalize ζ

set_option backward.isDefEq.respectTransparency false in
/-- The marked arity series is bounded before any signed sum. -/
theorem jetKernelTreeMarkedBranchingTerm_sum_pretrimNorm_le
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
    (hA : G.OneStepEstimate h κ ρ s c₁ cΓ Cs ε ζ)
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    {I J : Type} (K : I → JetKernel p) (M : J → JetKernel p)
    (x m : ℝ) (hx : 0 ≤ x) (hm : 0 ≤ m)
    (hK : (∑' i, (K i).normAt κ ρ s) ≤ ENNReal.ofReal x)
    (hM : (∑' i, (M i).normAt κ ρ s) ≤ ENNReal.ofReal m)
    (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1) :
    (∑' t, (jetKernelTreeMarkedBranchingTerm G h K M ζ t).pretrimNorm κ ρ s) ≤
      ENNReal.ofReal (4 * (c₁ / cΓ) * x * m) := by
  have hslot {r : ℕ} (i j : Fin r) :
      (∑' t, (jetKernelTreeMarkedSlot K M i j t).normAt κ ρ s) ≤
        Function.update (fun _ : Fin r => ENNReal.ofReal x) i (ENNReal.ofReal m) j := by
    by_cases hj : j = i
    · have he : JetKernelTreeMarkedSlotIndex I J i j = J := by
        simp [JetKernelTreeMarkedSlotIndex, hj]
      simp only [jetKernelTreeMarkedSlot, dif_pos hj, Function.update_apply, if_pos hj]
      change (∑' t, (M (Equiv.cast he t)).normAt κ ρ s) ≤ _
      exact ((Equiv.cast he).tsum_eq (fun t => (M t).normAt κ ρ s)).le.trans hM
    · have he : JetKernelTreeMarkedSlotIndex I J i j = I := by
        simp [JetKernelTreeMarkedSlotIndex, hj]
      simp only [jetKernelTreeMarkedSlot, dif_neg hj, Function.update_apply, if_neg hj]
      change (∑' t, (K (Equiv.cast he t)).normAt κ ρ s) ≤ _
      exact ((Equiv.cast he).tsum_eq (fun t => (K t).normAt κ ρ s)).le.trans hK
  have harity (r : ℕ) (i : Fin (r + 2)) :
      (∑' a : G.branchingDatum h (r + 2),
        ∑' t : (j : Fin (r + 2)) → JetKernelTreeMarkedSlotIndex I J i j,
          (((G.branching h (r + 2) a
            (fun j => jetKernelTreeMarkedSlot K M i j (t j))).smul
              ((Nat.factorial (r + 2) : ℂ)⁻¹)).normalize ζ).pretrimNorm κ ρ s) ≤
        ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
          (c₁ / cΓ) ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹) *
            (ENNReal.ofReal m * ENNReal.ofReal x ^ (r + 1)) := by
    have hb := jetKernelTree_branching_sum_of_oneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ
      (G.branchingDatum h) (G.selfDatum h) (G.branching h) (G.self h)
      hA hζ hreserve (r + 2) (by omega)
      (JetKernelTreeMarkedSlotIndex I J i) (jetKernelTreeMarkedSlot K M i)
    simp only [show r + 2 - 1 = r + 1 from by omega] at hb
    apply hb.trans
    apply mul_le_mul_right
    apply (Finset.prod_le_prod' (fun j _ => hslot i j)).trans_eq
    rw [Finset.prod_update_of_mem (Finset.mem_univ i)]
    simp [Finset.sdiff_singleton_eq_erase]
  have hgeom :
      (∑' r : ℕ, ENNReal.ofReal ((c₁ / cΓ) * x * m * (1 / 2 : ℝ) ^ r)) =
        ENNReal.ofReal (2 * (c₁ / cΓ) * x * m) := by
    calc
      _ = ENNReal.ofReal ((c₁ / cΓ) * x * m) * ∑' r : ℕ, (2⁻¹ : ENNReal) ^ r := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro r
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      _ = _ := by
        rw [ENNReal.tsum_geometric_two]
        rw [show (2 : ENNReal) = ENNReal.ofReal (2 : ℝ) by norm_num,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (c₁ / cΓ) * x * m)]
        congr 1
        ring
  unfold JetKernelTreeMarkedBranchingIndex jetKernelTreeMarkedBranchingTerm
  rw [ENNReal.tsum_sigma']
  apply le_trans _ (hgeom.le.trans (ENNReal.ofReal_le_ofReal (by
    nlinarith [mul_nonneg (mul_nonneg hlam hx) hm])))
  apply ENNReal.tsum_le_tsum
  intro r
  rw [ENNReal.tsum_sigma']
  apply le_trans (b := ∑' _i : Fin (r + 2),
    ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
      (c₁ / cΓ) ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹) *
        (ENNReal.ofReal m * ENNReal.ofReal x ^ (r + 1)))
  · apply ENNReal.tsum_le_tsum
    intro i
    rw [ENNReal.tsum_prod']
    exact harity r i
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_mul hm,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hp := pow_le_one₀ (mul_nonneg hlam hx) hsmall (n := r)
  have hd : (1 : ℝ) ≤ (r + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 r
  calc
    _ = (c₁ / cΓ) * x * m * ((c₁ / cΓ) * x) ^ r *
        (1 / 2 : ℝ) ^ r / (r + 1 : ℕ) := by
      push_cast
      simp only [pow_add, pow_one, mul_pow, inv_pow, div_pow, one_pow]
      field_simp
      <;> ring
    _ ≤ (c₁ / cΓ) * x * m * ((c₁ / cΓ) * x) ^ r * (1 / 2 : ℝ) ^ r :=
      div_le_self (by positivity) hd
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hp
        (by positivity : 0 ≤ (c₁ / cΓ) * x * m * (1 / 2 : ℝ) ^ r)
      nlinarith

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetKernelTreeMarkedBranchingTerm_sum_pretrimNorm_le`

```lean
theorem jetKernelTreeMarkedBranchingTerm_sum_pretrimNorm_le
 {p: Fin 2 → ℝ × ℝ} (G: JetKernelIntegration p) (h: ℕ)
 (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
 (hA: G.OneStepEstimate h κ ρ s c₁ cΓ Cs ε ζ)
 (hζ : ‖ζ - 1‖ ≤ ε)
 (hreserve: (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
 {I J: Type} (K: I → JetKernel p) (M: J → JetKernel p)
 (x m: ℝ) (hx: 0 ≤ x) (hm: 0 ≤ m)
 (hK: (∑' i, (K i).normAt κ ρ s) ≤ ENNReal.ofReal x)
 (hM: (∑' i, (M i).normAt κ ρ s) ≤ ENNReal.ofReal m)
 (hlam: 0 ≤ c₁ / cΓ) (hsmall: (c₁ / cΓ) * x ≤ 1):
 (∑' t, (jetKernelTreeMarkedBranchingTerm G h K M ζ t).pretrimNorm κ ρ s) ≤
 ENNReal.ofReal (4 * (c₁ / cΓ) * x * m)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
