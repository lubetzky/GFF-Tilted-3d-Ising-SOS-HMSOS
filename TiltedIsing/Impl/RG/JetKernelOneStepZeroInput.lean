-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepColorOperators
public import TiltedIsing.Impl.RG.JetKernelNorm
import Mathlib.Tactic

/-! # Zero input norms and the actual contraction

 Strictly positive spatial and dimensional weights detect
all coefficients; zero input norms therefore annihilate each datum.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A zero concrete norm at positive scales forces every actual input
coefficient to vanish, including unpinned position tuples. -/
theorem JetKernel.value_eq_zero_of_normAt_eq_zero
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (κ ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (hK : K.normAt κ ρ s = 0)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) : K.value n α x = 0 := by
  by_cases hn : 2 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hd := (ENNReal.tsum_eq_zero.mp hK) m
    have hdp : ENNReal.ofReal (ρ ^ (m + 2) * s ^ ((m + 2 : ℝ) / 2 - 2)) ≠ 0 := by
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
    have hdeg : K.degreeNorm κ s m = 0 := (mul_eq_zero.mp hd).resolve_left hdp
    unfold degreeNorm at hdeg
    have hfac : ((m + 2).factorial : ENNReal)⁻¹ ≠ 0 := by simp
    have hsec := (ENNReal.tsum_eq_zero.mp ((mul_eq_zero.mp hdeg).resolve_left hfac)) α
    rw [K.sectorNorm_eq_at κ s (m + 1) α 0] at hsec
    let z : RGAnchoredPositionTuple (m + 1) := ⟨fun i => x i - x 0, sub_self _⟩
    have hz := (ENNReal.tsum_eq_zero.mp hsec) z
    simp only [add_zero] at hz
    have hp : 0 < s ^ jetWordOrder α * jetPositionWeight κ s z.val := by
      unfold jetPositionWeight
      positivity
    have hz' : ‖K.value (m + 2) α z.val‖ = 0 := by
      have hh := ENNReal.ofReal_eq_zero.mp hz
      have hh' := norm_nonneg (K.value (m + 2) α z.val)
      nlinarith
    have ht := congrArg norm (K.translate (m + 2) α z.val (x 0))
    simp only [norm_mul, renormalizedLatticeCharacter_norm, mul_one] at ht
    have he : (fun i => z.val i + x 0) = x := by funext i; dsimp [z]; abel
    rw [he] at ht
    exact norm_eq_zero.mp (ht.trans hz')
  · exact K.support n α (fun h => hn h.1) x

/-- A vanishing actual input coefficient annihilates every canonical
color contraction, before taking norms or infinite datum sums. -/
theorem JetKernel.oneStepColorContraction_value_zero_of_input_zero
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (K : Fin r → JetKernel p)
    (i : Fin r) (hK : ∀ n α x, (K i).value n α x = 0)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (JetKernel.oneStepColorContraction g r d K).value n α x = 0 := by
  letI : Nonempty (Fin r) := ⟨i⟩
  have hp (z) : jetKernelOneStepInputProduct d.family
      (jetKernelOneStepMaskedInput d.family d.mask K) z = 0 := by
    unfold jetKernelOneStepInputProduct
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    unfold jetKernelOneStepMaskedInput
    split_ifs <;> simp [hK]
  have hr (β : Fin d.external → JetLeg) (y : Fin d.external → ℤ × ℤ) :
      jetKernelOneStepNormalizedContraction d.family g.value
        (jetKernelOneStepMaskedInput d.family d.mask K) β y = 0 := by
    unfold jetKernelOneStepNormalizedContraction jetKernelOneStepContraction
    simp only [hp, zero_mul, tsum_zero, mul_zero]
  by_cases hn : n = d.external
  · subst n
    dsimp only [JetKernelOneStepColorDatum.external] at hr
    rw [JetKernel.oneStepColorContraction_value]
    simp only [jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
      hr, mul_zero, Finset.sum_const_zero]
  · dsimp only [JetKernelOneStepColorDatum.external] at hn
    simp only [oneStepColorContraction, oneStepMaskedContraction,
      oneStepSector, dite_eq_right hn, id]

/-- A coefficientwise zero carrier has zero pre-trimming norm. -/
theorem JetKernel.oneStep_pretrimNorm_zero_of_values_zero
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (κ ρ s : ℝ)
    (hK : ∀ n α x, K.value n α x = 0) : K.pretrimNorm κ ρ s = 0 := by
  simp [pretrimNorm, pretrimDegreeNorm, RenormalizedCovariantKernel.pinnedNorm,
    RenormalizedCovariantKernel.anchorMass, JetKernel.sector, hK]

/-- A zero input norm annihilates each normalized canonical output,
without finiteness assumptions on the other original inputs. -/
theorem JetKernel.oneStepColorContraction_pretrimNorm_zero_of_input_norm_zero
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (K : Fin r → JetKernel p)
    (κ ρ s : ℝ) (ζ c : ℂ) (hρ : 0 < ρ) (hs : 0 < s)
    (i : Fin r) (hK : (K i).normAt κ ρ s = 0) :
    (((JetKernel.oneStepColorContraction g r d K).smul c).normalize ζ).pretrimNorm κ ρ s = 0 := by
  apply JetKernel.oneStep_pretrimNorm_zero_of_values_zero
  intro n α x
  simp only [JetKernel.normalize, JetKernel.smul,
    JetKernel.oneStepColorContraction_value_zero_of_input_zero g d K i
      ((K i).value_eq_zero_of_normAt_eq_zero κ ρ s hρ hs hK), mul_zero]

end TiltedIsing.Impl.RG

/-!
## Assembly statements (this continuation)

These declarations implement on the actual occurrence and jet carriers.

### `JetKernel.value_eq_zero_of_normAt_eq_zero`

```lean
theorem JetKernel.value_eq_zero_of_normAt_eq_zero
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (κ ρ s: ℝ)
 (hρ : 0 < ρ) (hs: 0 < s) (hK: K.normAt κ ρ s = 0)
 (n: ℕ) (α : Fin n → JetLeg) (x: Fin n → ℤ × ℤ): K.value n α x = 0
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `JetKernel.oneStepColorContraction_value_zero_of_input_zero`

```lean
theorem JetKernel.oneStepColorContraction_value_zero_of_input_zero
 {p: Fin 2 → ℝ × ℝ} (g: JetKernelOneStepPairingData p)
 {r: ℕ} (d: JetKernelOneStepColorDatum r) (K: Fin r → JetKernel p)
 (i: Fin r) (hK: ∀ n α x, (K i).value n α x = 0)
 (n: ℕ) (α : Fin n → JetLeg) (x: Fin n → ℤ × ℤ):
 (JetKernel.oneStepColorContraction g r d K).value n α x = 0
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `JetKernel.oneStep_pretrimNorm_zero_of_values_zero`

```lean
theorem JetKernel.oneStep_pretrimNorm_zero_of_values_zero
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (κ ρ s: ℝ)
 (hK: ∀ n α x, K.value n α x = 0): K.pretrimNorm κ ρ s = 0
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `JetKernel.oneStepColorContraction_pretrimNorm_zero_of_input_norm_zero`

```lean
theorem JetKernel.oneStepColorContraction_pretrimNorm_zero_of_input_norm_zero
 {p: Fin 2 → ℝ × ℝ} (g: JetKernelOneStepPairingData p)
 {r: ℕ} (d: JetKernelOneStepColorDatum r) (K: Fin r → JetKernel p)
 (κ ρ s: ℝ) (ζ c: ℂ) (hρ : 0 < ρ) (hs: 0 < s)
 (i: Fin r) (hK: (K i).normAt κ ρ s = 0):
 (((JetKernel.oneStepColorContraction g r d K).smul c).normalize ζ).pretrimNorm κ ρ s = 0
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.
-/
