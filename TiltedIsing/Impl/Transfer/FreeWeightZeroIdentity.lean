-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.FreeWeightTorusDistance
public import TiltedIsing.Impl.Transfer.FreeWeightDifferential
import TiltedIsing.Impl.Transfer.FreeWeightUniformRemainder
import TiltedIsing.Impl.Transfer.FreeWeightCompactLower
import Mathlib.Tactic

/-! # The prescribed free zeros, uniformly on compact density sets

Source: `sec:fixed-sector-limit#zero-identity`, §5.5.3 [`sec:fixed-sector-limit`]; the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG

private theorem continuous_freeZeroDistance_joint :
    Continuous (fun t : OpenDensitySimplex × (ℝ × ℝ) => freeZeroDistance t.1 t.2) := by
  unfold freeZeroDistance momentumNorm
  have hp := continuous_freeFermiMomentum.comp (continuous_fst :
    Continuous (Prod.fst : OpenDensitySimplex × (ℝ × ℝ) → OpenDensitySimplex))
  exact ((((continuous_snd.fst.sub hp.fst).pow 2).add
    ((continuous_snd.snd.sub hp.snd).pow 2)).sqrt).min
    ((((continuous_snd.fst.sub hp.fst.neg).pow 2).add
      ((continuous_snd.snd.sub hp.snd.neg).pow 2)).sqrt)

private theorem continuous_freeDispersion_joint :
    Continuous (fun t : OpenDensitySimplex × (ℝ × ℝ) =>
      freeDispersion (freeWeights t.1) t.2) := by
  unfold freeDispersion
  exact (continuous_const.add
    ((Complex.continuous_ofReal.comp ((continuous_freeWeights 1).comp continuous_fst)).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_snd.fst).mul continuous_const)))).add
    ((Complex.continuous_ofReal.comp ((continuous_freeWeights 2).comp continuous_fst)).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_snd.snd).mul continuous_const)))

private theorem momentumNorm_neg (q : ℝ × ℝ) : momentumNorm (-q) = momentumNorm q := by
  simp [momentumNorm]

/-- Uniform global linear lower bound, with the density quantified after the constant. -/
private theorem freeDispersion_uniform_near_lower (K : Set OpenDensitySimplex) (hK : IsCompact K) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ ρ ∈ K, ∀ k : ℝ × ℝ,
      freeZeroDistance ρ k < r →
      c * freeZeroDistance ρ k ≤ ‖freeDispersion (freeWeights ρ) k‖ := by
  obtain ⟨r, c, hr, hc, hlocal⟩ := freeDispersion_uniform_local_lower K hK
  have hnear (ρ : OpenDensitySimplex) (hρ : ρ ∈ K) (k : ℝ × ℝ)
      (hd : freeZeroDistance ρ k < r) :
      c * freeZeroDistance ρ k ≤ ‖freeDispersion (freeWeights ρ) k‖ := by
    rcases le_total (momentumNorm (k - freeFermiMomentum ρ))
        (momentumNorm (k - (-freeFermiMomentum ρ))) with h | h
    · have heq : freeZeroDistance ρ k = momentumNorm (k - freeFermiMomentum ρ) := min_eq_left h
      rw [heq] at hd ⊢
      simpa using hlocal ρ hρ (k - freeFermiMomentum ρ) hd
    · have heq : freeZeroDistance ρ k = momentumNorm (k - (-freeFermiMomentum ρ)) := min_eq_right h
      rw [heq] at hd ⊢
      have hneg : momentumNorm (-(k - (-freeFermiMomentum ρ))) < r := by
        rw [momentumNorm_neg]
        exact hd
      have hl := hlocal ρ hρ (-(k - (-freeFermiMomentum ρ))) hneg
      have hid : freeFermiMomentum ρ + -(k - (-freeFermiMomentum ρ)) = -k := by abel
      rw [hid, momentumNorm_neg, freeDispersion_neg] at hl
      simpa using hl
  exact ⟨r, c, hr, hc, hnear⟩

/-- Uniform global linear lower bound, with the density quantified after the constant. -/
theorem freeDispersion_uniform_global_lower (K : Set OpenDensitySimplex) (hK : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ ∈ K, ∀ k ∈ momentumSquare,
      c * freeZeroDistance ρ k ≤ ‖freeDispersion (freeWeights ρ) k‖ := by
  obtain ⟨r, c, hr, hc, hnear⟩ := freeDispersion_uniform_near_lower K hK
  have hS : IsCompact (K ×ˢ momentumSquare) := hK.prod (isCompact_Icc.prod isCompact_Icc)
  have hzero (t : OpenDensitySimplex × (ℝ × ℝ)) (ht : t ∈ K ×ˢ momentumSquare)
      (hz : ‖freeDispersion (freeWeights t.1) t.2‖ = 0) : freeZeroDistance t.1 t.2 = 0 := by
    have hz' := norm_eq_zero.mp hz
    rcases (freeDispersion_zero_iff t.1 t.2 ht.2).mp hz' with heq | heq
    all_goals simp [freeZeroDistance, heq, momentumNorm, Real.sqrt_nonneg]
  obtain ⟨C, hC, hb⟩ := compact_global_lower_of_local (K ×ˢ momentumSquare) hS
    (fun t => freeZeroDistance t.1 t.2)
    (fun t => ‖freeDispersion (freeWeights t.1) t.2‖)
    continuous_freeZeroDistance_joint continuous_freeDispersion_joint.norm
    (fun t => freeZeroDistance_nonneg t.1 t.2) (fun _ => norm_nonneg _) hzero
    r c hr hc (fun t ht => hnear t.1 ht.1 t.2)
  exact ⟨C, hC, fun ρ hρ k hk => hb (ρ, k) ⟨hρ, hk⟩⟩

theorem freeDispersionJacobianDeterminant_ne_zero (ρ : OpenDensitySimplex) (p : ℝ × ℝ)
    (hp : p = freeFermiMomentum ρ ∨ p = -freeFermiMomentum ρ) :
    freeDispersionJacobianDeterminant ρ p ≠ 0 := by
  have hj := densityLiquid_jacobian_ne_zero ρ p hp
  rw [kasteleynJacobianDeterminant_eq] at hj
  have hs : Real.sin (p.2 - p.1) ≠ 0 := fun hz => hj (by rw [hz, mul_zero])
  rw [freeDispersionJacobianDeterminant_eq]
  exact mul_ne_zero (mul_ne_zero (ne_of_gt (freeWeights_positive ρ 1))
    (ne_of_gt (freeWeights_positive ρ 2))) hs

/-- The prescribed free zeros, their uniform real independence and simplicity, and the global
uniform linear lower bound (`sec:fixed-sector-limit#zero-identity`). -/
theorem freeWeights_zero_identity (K : Set OpenDensitySimplex) (hK : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ ∈ K,
      (freeDispersion (freeWeights ρ) (freeFermiMomentum ρ) = 0 ∧
        freeDispersion (freeWeights ρ) (-freeFermiMomentum ρ) = 0) ∧
      LinearIndependent ℝ (freeFermiPhase ρ) ∧
      c ≤ (freeFermiPhase ρ 0).re * (freeFermiPhase ρ 1).im -
        (freeFermiPhase ρ 0).im * (freeFermiPhase ρ 1).re ∧
      (∀ k ∈ momentumSquare, freeDispersion (freeWeights ρ) k = 0 ↔
        k = freeFermiMomentum ρ ∨ k = -freeFermiMomentum ρ) ∧
      (∀ p, p = freeFermiMomentum ρ ∨ p = -freeFermiMomentum ρ →
        freeDispersionJacobianDeterminant ρ p ≠ 0) ∧
      (∀ k ∈ momentumSquare,
        c * freeTorusZeroDistance ρ k ≤ ‖freeDispersion (freeWeights ρ) k‖) := by
  obtain ⟨c₁, hc₁, hdet⟩ := freeFermiPhase_uniform_determinant K hK
  obtain ⟨c₂, hc₂, hbound⟩ := freeDispersion_uniform_global_lower K hK
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro ρ hρ
  refine ⟨freeDispersion_prescribed_zeros ρ, freeFermiPhase_linearIndependent ρ,
    (min_le_left _ _).trans (hdet ρ hρ), freeDispersion_zero_iff ρ,
    freeDispersionJacobianDeterminant_ne_zero ρ, ?_⟩
  intro k hk
  calc
    min c₁ c₂ * freeTorusZeroDistance ρ k ≤
        min c₁ c₂ * freeZeroDistance ρ k :=
      mul_le_mul_of_nonneg_left (freeTorusZeroDistance_le ρ k) (le_min hc₁.le hc₂.le)
    _ ≤ c₂ * freeZeroDistance ρ k :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (freeZeroDistance_nonneg ρ k)
    _ ≤ _ := hbound ρ hρ k hk

/-!
## Statement — `sec:fixed-sector-limit#zero-identity`

Lean statement, verbatim:

```lean
theorem freeWeights_zero_identity (K : Set OpenDensitySimplex) (hK : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ ∈ K,
      (freeDispersion (freeWeights ρ) (freeFermiMomentum ρ) = 0 ∧
        freeDispersion (freeWeights ρ) (-freeFermiMomentum ρ) = 0) ∧
      LinearIndependent ℝ (freeFermiPhase ρ) ∧
      c ≤ (freeFermiPhase ρ 0).re * (freeFermiPhase ρ 1).im -
        (freeFermiPhase ρ 0).im * (freeFermiPhase ρ 1).re ∧
      (∀ k ∈ momentumSquare, freeDispersion (freeWeights ρ) k = 0 ↔
        k = freeFermiMomentum ρ ∨ k = -freeFermiMomentum ρ) ∧
      (∀ p, p = freeFermiMomentum ρ ∨ p = -freeFermiMomentum ρ →
        freeDispersionJacobianDeterminant ρ p ≠ 0) ∧
      (∀ k ∈ momentumSquare,
        c * freeTorusZeroDistance ρ k ≤ ‖freeDispersion (freeWeights ρ) k‖)
```

- Densities have positive components summing to one: the `OpenDensitySimplex` carrier.
- The density set is a fixed compact subset of the open simplex: `K`, `hK`.
- Constants are uniform on that set: `∃ c, 0 < c` precedes `∀ ρ ∈ K` and every momentum.
- Direct substitution at both prescribed points (§5.5.3 [`sec:fixed-sector-limit`]): the first conjunction.
- Real independence of the two phases (§5.5.3 [`sec:fixed-sector-limit`]): `LinearIndependent ℝ`.
- Uniform independence on the compact density set: their oriented real determinant is at least `c`.
- Exactly the two zero classes on the torus: `∀ k ∈ momentumSquare`, the zero-set equivalence;
  the prescribed zeros lie strictly inside the square, so no boundary classes are lost.
- Both zeros are simple: the nonzero `freeDispersionJacobianDeterminant` clause. Its definition
  uses `fderiv` of the actual `freeDispersion`; `freeDispersion_hasFDerivAt` and
  `freeDispersionJacobianDeterminant_eq` prove the derivative and the explicit formula.
- The global lower bound (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]): the final clause, using `freeTorusZeroDistance`, the
  infimum of Euclidean distances over all `(2πℤ)²` translates.
- No theorem-shaped proof ingredient is a source hypothesis.
-/

end TiltedIsing.Impl.Transfer
