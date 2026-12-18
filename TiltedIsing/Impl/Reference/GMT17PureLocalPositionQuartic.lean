-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalBeta
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic

/-!
# The local quartic in position space

Ingredient (a) of the cluster bound (sub-step (3) of the construction lemma ): the
local quartic `F(φ) = ∫_Λ φ^+_{x,+}φ^-_{x,+}φ^+_{x,-}φ^-_{x,-} dx` of GMT17 (6.47) and
GMT20 (4.11), (6.37) (arXiv:1406.7710, arXiv:1904.07526) is defined in `GMT17PureLocalBeta` in
modes, `F = L^{-6} Σ_{n₁,n₂,n₃} φ̂^+_{n₁,+} φ̂^-_{n₂,+} φ̂^+_{n₃,-} φ̂^-_{n₁-n₂+n₃,-}`. The fields
are band-limited (`|q| < c₀`), so the integral is exactly a Riemann sum on a fine sample grid.
This is the position-space form used by the tree (BBF) bound.

## Statement

* `positionField c0 L N plus w j` is `ψ^±_{x_j,ω} = L^{-2} Σ_{n} e^{±i p_n·x_j} φ̂^±_{n,ω}` at the
 sample point `x_j = (L/N) j`, `j ∈ (ℤ/Nℤ)²`, in adapted coordinates; `p_n = (2π/L)(n + ½)` is
 `adaptedMode L n`, so `p_n · x_j = 2π((n₁+½)j₁ + (n₂+½)j₂)/N` (`samplePhase`).
* `localQuartic_eq_sampled` (PROVEN): if `4|n_i| < N` for every infrared mode `n` (true for
 `N > 4·irBoxRadius c0 L`, `exists_sampleSize`), then
 `F = (L/N)² Σ_j ψ^+_{x_j,+} ψ^-_{x_j,+} ψ^+_{x_j,-} ψ^-_{x_j,-}`.
 The proof is the discrete orthogonality `Σ_j e^{2πi m·j/N} = N² [m = 0]` for `|m_i| < N`
 (`sum_fin_prod_exp`).
-/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TwoBlock

/-! ### Discrete Fourier orthogonality -/

/-- `Σ_{k<N} e^{2πi m k/N} = N [m = 0]` for `|m| < N`. -/
theorem sum_range_exp_int {N : ℕ} (hN : 0 < N) {m : ℤ} (hm : |m| < N) :
    ∑ k ∈ Finset.range N, Complex.exp (2 * Real.pi * Complex.I * m * k / N) =
      if m = 0 then (N : ℂ) else 0 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  set z := Complex.exp (2 * Real.pi * Complex.I * m / N) with hz
  have hterm : ∀ k : ℕ, Complex.exp (2 * Real.pi * Complex.I * m * k / N) = z ^ k := by
    intro k
    rw [hz, ← Complex.exp_nat_mul]
    congr 1; ring
  simp_rw [hterm]
  split_ifs with h0
  · subst h0
    simp [hz]
  · have hz1 : z ≠ 1 := by
      intro h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
      have e : 2 * Real.pi * Complex.I * m / N = ((m : ℂ) / N) * (2 * Real.pi * Complex.I) := by
        ring
      rw [e] at hn
      have hmn : (m : ℂ) / N = n := mul_right_cancel₀ hc hn
      rw [div_eq_iff hN'] at hmn
      have hmn' : m = n * N := by exact_mod_cast hmn
      have hn0 : n ≠ 0 := by rintro rfl; simp at hmn'; exact h0 hmn'
      have habs : |m| = |n| * N := by
        rw [hmn', abs_mul, Nat.abs_cast]
      have h1n : 1 ≤ |n| := Int.one_le_abs hn0
      rw [habs] at hm
      nlinarith
    rw [geom_sum_eq hz1, hz, ← Complex.exp_nat_mul]
    have e : (N : ℂ) * (2 * Real.pi * Complex.I * m / N) = m * (2 * Real.pi * Complex.I) := by
      field_simp
    rw [e, Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]

/-- Two-dimensional discrete orthogonality: `Σ_{j ∈ (ℤ/Nℤ)²} e^{2πi m·j/N} = N² [m = 0]`. -/
theorem sum_fin_prod_exp {N : ℕ} (hN : 0 < N) {m : ℤ × ℤ} (h1 : |m.1| < N) (h2 : |m.2| < N) :
    ∑ j : Fin N × Fin N, Complex.exp (2 * Real.pi * Complex.I *
      ((m.1 : ℂ) * ((j.1 : ℕ) : ℂ) + (m.2 : ℂ) * ((j.2 : ℕ) : ℂ)) / N) =
      if m = 0 then (N : ℂ) ^ 2 else 0 := by
  have hsplit : ∀ j : Fin N × Fin N, Complex.exp (2 * Real.pi * Complex.I *
      ((m.1 : ℂ) * ((j.1 : ℕ) : ℂ) + (m.2 : ℂ) * ((j.2 : ℕ) : ℂ)) / N) =
      Complex.exp (2 * Real.pi * Complex.I * m.1 * ((j.1 : ℕ) : ℂ) / N) *
        Complex.exp (2 * Real.pi * Complex.I * m.2 * ((j.2 : ℕ) : ℂ) / N) := by
    intro j
    rw [← Complex.exp_add]
    congr 1; ring
  simp_rw [hsplit]
  simp only [Fintype.sum_prod_type]
  rw [← Finset.sum_mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k => Complex.exp (2 * Real.pi * Complex.I * m.1 * k / N)),
    Fin.sum_univ_eq_sum_range (fun k => Complex.exp (2 * Real.pi * Complex.I * m.2 * k / N)),
    sum_range_exp_int hN h1, sum_range_exp_int hN h2]
  by_cases ha : m.1 = 0 <;> by_cases hb : m.2 = 0
  · have : m = 0 := Prod.ext ha hb
    simp [ha, hb, this, sq]
  · have : m ≠ 0 := fun h => hb (by rw [h]; rfl)
    simp [ha, hb, this]
  · have : m ≠ 0 := fun h => ha (by rw [h]; rfl)
    simp [ha, hb, this]
  · have : m ≠ 0 := fun h => ha (by rw [h]; rfl)
    simp [ha, hb, this]

theorem sum2_mul {A ι : Type*} [Ring A] (s : Finset ι) (U : ι → ι → A) (V : ι → A) :
    (∑ i ∈ s, ∑ j ∈ s, U i j) * (∑ k ∈ s, V k) = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, U i j * V k := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

theorem sum3_mul {A ι : Type*} [Ring A] (s : Finset ι) (U : ι → ι → ι → A) (V : ι → A) :
    (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, U i j k) * (∑ l ∈ s, V l) =
      ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, U i j k * V l := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact sum2_mul s (U i) V

/-- Expansion of a product of four linear combinations. -/
theorem sum_smul_mul_four {A ι : Type*} [Ring A] [Algebra ℂ A] (s : Finset ι)
    (a b c d : ι → ℂ) (x y z w : ι → A) :
    (∑ i ∈ s, a i • x i) * (∑ i ∈ s, b i • y i) * (∑ i ∈ s, c i • z i) *
        (∑ i ∈ s, d i • w i) =
      ∑ i₁ ∈ s, ∑ i₂ ∈ s, ∑ i₃ ∈ s, ∑ i₄ ∈ s,
        (a i₁ * b i₂ * c i₃ * d i₄) • (x i₁ * y i₂ * z i₃ * w i₄) := by
  rw [Finset.sum_mul_sum, sum2_mul, sum3_mul]
  simp only [smul_mul_smul_comm]

/-- Moving an outer sum inside four inner sums. -/
theorem sum_comm_five {β κ ι : Type*} [AddCommMonoid β] (t : Finset κ) (s : Finset ι)
    (F : κ → ι → ι → ι → ι → β) :
    ∑ j ∈ t, ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, F j a b c d =
      ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, ∑ j ∈ t, F j a b c d :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)))

namespace GMT20Parameters

variable (c0 : ℝ)

/-- `e^{i p_n · x_j}` at `x_j = (L/N) j`: `exp(2πi((n₁+½)j₁ + (n₂+½)j₂)/N)`. -/
noncomputable def samplePhase (N : ℕ) (n : ℤ × ℤ) (j : Fin N × Fin N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    (((n.1 : ℂ) + 1 / 2) * ((j.1 : ℕ) : ℂ) + ((n.2 : ℂ) + 1 / 2) * ((j.2 : ℕ) : ℂ)) / N)

/-- The position field `ψ^±_{x_j,ω} = L^{-2} Σ_n e^{±i p_n·x_j} φ̂^±_{n,ω}` at a sample point. -/
noncomputable def positionField (L : ℝ) (N : ℕ) (plus : Bool) (w : ℤˣ) (j : Fin N × Fin N) :
    Alg (irDim c0 L) :=
  ∑ n ∈ irModes c0 L, (((L : ℂ) ^ 2)⁻¹ *
    (if plus then samplePhase N n j else (samplePhase N n j)⁻¹)) • phiMode c0 L plus n w

theorem samplePhase_product (N : ℕ) (n₁ n₂ n₃ n₄ : ℤ × ℤ) (j : Fin N × Fin N) :
    samplePhase N n₁ j * (samplePhase N n₂ j)⁻¹ * samplePhase N n₃ j * (samplePhase N n₄ j)⁻¹ =
      Complex.exp (2 * Real.pi * Complex.I *
        ((((n₁ - n₂ + n₃ - n₄).1 : ℤ) : ℂ) * ((j.1 : ℕ) : ℂ) +
          (((n₁ - n₂ + n₃ - n₄).2 : ℤ) : ℂ) * ((j.2 : ℕ) : ℂ)) / N) := by
  simp only [samplePhase, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

/-- **The local quartic as a sampled position integral** (PROVEN). -/
theorem localQuartic_eq_sampled (L : ℝ) (hL : L ≠ 0) (N : ℕ) (hN0 : 0 < N)
    (hN : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N) :
    localQuartic c0 L = ((L : ℂ) / N) ^ 2 • ∑ j : Fin N × Fin N,
      positionField c0 L N true 1 j * positionField c0 L N false 1 j *
        positionField c0 L N true (-1) j * positionField c0 L N false (-1) j := by
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
  set s := irModes c0 L
  set ℓ : ℂ := ((L : ℂ) ^ 2)⁻¹
  -- expand each sample
  have hexp : ∀ j : Fin N × Fin N,
      positionField c0 L N true 1 j * positionField c0 L N false 1 j *
        positionField c0 L N true (-1) j * positionField c0 L N false (-1) j =
      ∑ n₁ ∈ s, ∑ n₂ ∈ s, ∑ n₃ ∈ s, ∑ n₄ ∈ s,
        (ℓ ^ 4 * (samplePhase N n₁ j * (samplePhase N n₂ j)⁻¹ * samplePhase N n₃ j *
          (samplePhase N n₄ j)⁻¹)) •
        (phiMode c0 L true n₁ 1 * phiMode c0 L false n₂ 1 * phiMode c0 L true n₃ (-1) *
          phiMode c0 L false n₄ (-1)) := by
    intro j
    unfold positionField
    rw [sum_smul_mul_four]
    refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ =>
      Finset.sum_congr rfl fun n₃ _ => Finset.sum_congr rfl fun n₄ _ => ?_
    simp only [if_true, Bool.false_eq_true, if_false]
    congr 1
    ring
  -- the phase sum
  have hphase : ∀ n₁ ∈ s, ∀ n₂ ∈ s, ∀ n₃ ∈ s, ∀ n₄ ∈ s,
      ∑ j : Fin N × Fin N, ℓ ^ 4 * (samplePhase N n₁ j * (samplePhase N n₂ j)⁻¹ *
        samplePhase N n₃ j * (samplePhase N n₄ j)⁻¹) =
      if n₁ - n₂ + n₃ = n₄ then ℓ ^ 4 * (N : ℂ) ^ 2 else 0 := by
    intro n₁ h₁ n₂ h₂ n₃ h₃ n₄ h₄
    rw [← Finset.mul_sum]
    simp_rw [samplePhase_product]
    obtain ⟨a₁, b₁⟩ := hN n₁ h₁
    obtain ⟨a₂, b₂⟩ := hN n₂ h₂
    obtain ⟨a₃, b₃⟩ := hN n₃ h₃
    obtain ⟨a₄, b₄⟩ := hN n₄ h₄
    have hm1 : |(n₁ - n₂ + n₃ - n₄).1| < N := by
      simp only [Prod.fst_sub, Prod.fst_add]
      rw [abs_lt]; constructor <;>
        linarith [abs_le.mp (le_refl |n₁.1|), abs_le.mp (le_refl |n₂.1|),
          abs_le.mp (le_refl |n₃.1|), abs_le.mp (le_refl |n₄.1|)]
    have hm2 : |(n₁ - n₂ + n₃ - n₄).2| < N := by
      simp only [Prod.snd_sub, Prod.snd_add]
      rw [abs_lt]; constructor <;>
        linarith [abs_le.mp (le_refl |n₁.2|), abs_le.mp (le_refl |n₂.2|),
          abs_le.mp (le_refl |n₃.2|), abs_le.mp (le_refl |n₄.2|)]
    rw [sum_fin_prod_exp hN0 hm1 hm2]
    have hiff : n₁ - n₂ + n₃ - n₄ = 0 ↔ n₁ - n₂ + n₃ = n₄ := sub_eq_zero
    by_cases h : n₁ - n₂ + n₃ = n₄
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h, mul_zero]
  -- assemble
  have hR : ((L : ℂ) / N) ^ 2 • ∑ j : Fin N × Fin N,
      positionField c0 L N true 1 j * positionField c0 L N false 1 j *
        positionField c0 L N true (-1) j * positionField c0 L N false (-1) j =
      ∑ n₁ ∈ s, ∑ n₂ ∈ s, ∑ n₃ ∈ s, ∑ n₄ ∈ s, ∑ j : Fin N × Fin N,
        ((L : ℂ) / N) ^ 2 • ((ℓ ^ 4 * (samplePhase N n₁ j * (samplePhase N n₂ j)⁻¹ *
          samplePhase N n₃ j * (samplePhase N n₄ j)⁻¹)) •
        (phiMode c0 L true n₁ 1 * phiMode c0 L false n₂ 1 * phiMode c0 L true n₃ (-1) *
          phiMode c0 L false n₄ (-1))) := by
    rw [Finset.sum_congr rfl fun j _ => hexp j, sum_comm_five]
    simp only [Finset.smul_sum]
  rw [hR]
  unfold localQuartic
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun n₁ h₁ => Finset.sum_congr rfl fun n₂ h₂ =>
    Finset.sum_congr rfl fun n₃ h₃ => ?_
  have h4 : ∀ n₄ ∈ s, ∑ j : Fin N × Fin N,
      ((L : ℂ) / N) ^ 2 • ((ℓ ^ 4 * (samplePhase N n₁ j * (samplePhase N n₂ j)⁻¹ *
          samplePhase N n₃ j * (samplePhase N n₄ j)⁻¹)) •
        (phiMode c0 L true n₁ 1 * phiMode c0 L false n₂ 1 * phiMode c0 L true n₃ (-1) *
          phiMode c0 L false n₄ (-1))) =
      if n₁ - n₂ + n₃ = n₄ then (((L : ℂ) / N) ^ 2 * (ℓ ^ 4 * (N : ℂ) ^ 2)) •
        (phiMode c0 L true n₁ 1 * phiMode c0 L false n₂ 1 * phiMode c0 L true n₃ (-1) *
          phiMode c0 L false n₄ (-1)) else 0 := by
    intro n₄ h₄
    rw [← Finset.smul_sum, ← Finset.sum_smul, hphase n₁ h₁ n₂ h₂ n₃ h₃ n₄ h₄]
    split_ifs <;> simp [smul_smul]
  rw [Finset.sum_congr rfl h4, Finset.sum_ite_eq]
  have hzero : n₁ - n₂ + n₃ ∉ s → phiMode c0 L false (n₁ - n₂ + n₃) (-1) = 0 := by
    intro h
    unfold phiMode
    rw [dif_neg h]
  by_cases hm : n₁ - n₂ + n₃ ∈ s
  · rw [if_pos hm]
    congr 1
    simp only [ℓ]
    field_simp
  · rw [if_neg hm, hzero hm, mul_zero, smul_zero]

/-- A sample size satisfying the hypothesis of `localQuartic_eq_sampled` exists at every `L`. -/
theorem exists_sampleSize (L : ℝ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N := by
  set R := irBoxRadius c0 L
  have hR : 0 ≤ |R| := abs_nonneg R
  have hN : (((4 * |R| + 1).toNat : ℕ) : ℤ) = 4 * |R| + 1 := Int.toNat_of_nonneg (by linarith)
  refine ⟨(4 * |R| + 1).toNat, ?_, fun n hn => ?_⟩
  · have : (0 : ℤ) < ((4 * |R| + 1).toNat : ℕ) := by rw [hN]; linarith
    exact_mod_cast this
  unfold irModes at hn
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hn
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hn
  rw [hN]
  have hR1 : R ≤ |R| := le_abs_self R
  have hR2 : -|R| ≤ -R := neg_le_neg hR1
  have ha : |n.1| ≤ |R| := abs_le.mpr ⟨by linarith, by linarith⟩
  have hb : |n.2| ≤ |R| := abs_le.mpr ⟨by linarith, by linarith⟩
  constructor <;> linarith


end GMT20Parameters

end TiltedIsing.Impl.Reference
