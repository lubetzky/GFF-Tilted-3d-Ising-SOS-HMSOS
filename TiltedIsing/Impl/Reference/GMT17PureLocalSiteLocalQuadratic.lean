-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalPositionQuartic
import Mathlib.Tactic

/-!
# Site form of the subtracted local quadratic (construction lemma, item N3)

The step exponent subtracts the local part
`localQuadratic c₀ L ν G + λ F` of `V^{(J)}` (`pureLocalStep`). `localQuartic_eq_siteQuartic`
(`GMT17PureLocalSiteScale`) gives the site form of `F`; this file gives the site form of the local
quadratic.

**Localization.** This file uses the zero-momentum Taylor localization
of [GMT20, Eq. (6.37)] (§5.4.1 [`sec:infrared-scales`]; GMT20 = Giuliani, Mastropietro,
Toninelli, arXiv:1904.07526): the local part of the two-point kernel is `ŵ(0) + q·∂ŵ(0)`, i.e. the
differential operator `∫ ψ^+ (ν − i G·∇) ψ^-` acting on the field. In the finite model the field is
band-limited to the infrared modes (`irModes`), so the sharp mode set enters only through the field;
the operator itself is local. Written with DERIVATIVE probes `i∂_α ψ^-(x_j) =
L^{-2} Σ_n (p_n)_α e^{-i p_n·x_j} φ̂^-_n` (`p_n = adaptedMode L n`, the momentum of `samplePhase`),
the local quadratic is a sum of two-site monomials at single sample points
(`localQuadratic_eq_sampled`, `weightedField_quadWeight`): no slowly decaying kernel appears.

## Statement (helpers; no source statement is claimed here)

* `weightedField c₀ L N f ω j` (definition): `L^{-2} Σ_{n ∈ irModes} e^{-i p_n·x_j} f(n) φ̂^-_{n,ω}`;
 `positionField_false_eq_weightedField` (PROVEN): `f ≡ 1` is the value probe `ψ^-_ω(x_j)`;
 `weightedField_add`, `weightedField_smul` (PROVEN): linear in `f`.
* `sampled_pair_eq` (PROVEN; premises `L ≠ 0`, `0 < N`, `2|n_i| < N` on the infrared modes):
 `(L/N)² Σ_j ψ^+_ω(x_j) ψ^-_{ω,f}(x_j) = L^{-2} Σ_n f(n) φ̂^+_{n,ω} φ̂^-_{n,ω}` (orthogonality of
 the sample characters, `sum_fin_prod_exp`).
* `localQuadratic_eq_sampled` (PROVEN; same premises; all `ν`, `G`):
 `localQuadratic c₀ L ν G = (L/N)² Σ_j Σ_ω ψ^+_ω(x_j) ψ^-_{ω, ν_ω + p·G_ω}(x_j)`.
* `weightedField_quadWeight` (PROVEN): `ψ^-_{ω, ν+p·G} = ν_ω ψ^-_ω + G_{ω,1} ψ^-_{ω,p_1} + G_{ω,2} ψ^-_{ω,p_2}`
 (value probe and the two derivative probes).
* Not done here: the derivative probes as GENERATORS of an enlarged site algebra (sites
 `(x_j, ω, α)`, `α ∈ {0, 1, 2}`) with their pulled-back covariance `∂^α G^{(k,z)}`, Gram vectors
 (gain `2^{-k}` per derivative) and rows; this is the first step of item N4.
-/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Reference.TwoBlock

variable (c0 : ℝ)

/-- The momentum-weighted black position field `L^{-2} Σ_n e^{-i p_n·x_j} f(n) φ̂^-_{n,ω}`. With
`f(n) = (p_n)_α` it is the derivative field `i ∂_α ψ^-_ω(x_j)`. -/
noncomputable def weightedField (L : ℝ) (N : ℕ) (f : ℤ × ℤ → ℂ) (w : ℤˣ) (j : Fin N × Fin N) :
    Alg (irDim c0 L) :=
  ∑ n ∈ irModes c0 L, (((L : ℂ) ^ 2)⁻¹ * (samplePhase N n j)⁻¹ * f n) • phiMode c0 L false n w

theorem positionField_false_eq_weightedField (L : ℝ) (N : ℕ) (w : ℤˣ) (j : Fin N × Fin N) :
    positionField c0 L N false w j = weightedField c0 L N (fun _ => 1) w j := by
  unfold positionField weightedField
  refine Finset.sum_congr rfl fun n _ => ?_
  simp

theorem weightedField_add (L : ℝ) (N : ℕ) (f g : ℤ × ℤ → ℂ) (w : ℤˣ) (j : Fin N × Fin N) :
    weightedField c0 L N (f + g) w j = weightedField c0 L N f w j + weightedField c0 L N g w j := by
  unfold weightedField
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← add_smul]
  congr 1
  simp only [Pi.add_apply]
  ring

theorem weightedField_smul (L : ℝ) (N : ℕ) (c : ℂ) (f : ℤ × ℤ → ℂ) (w : ℤˣ)
    (j : Fin N × Fin N) :
    weightedField c0 L N (c • f) w j = c • weightedField c0 L N f w j := by
  unfold weightedField
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_smul]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem samplePhase_pair (N : ℕ) (n n' : ℤ × ℤ) (j : Fin N × Fin N) :
    samplePhase N n j * (samplePhase N n' j)⁻¹ =
      Complex.exp (2 * Real.pi * Complex.I *
        ((((n - n').1 : ℤ) : ℂ) * ((j.1 : ℕ) : ℂ) + (((n - n').2 : ℤ) : ℂ) * ((j.2 : ℕ) : ℂ)) / N) := by
  simp only [samplePhase, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  simp only [Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

/-- **Sampled pair integral** (PROVEN): if the grid resolves differences of infrared modes
(`2|n_i| < N`), `(L/N)² Σ_j ψ^+_ω(x_j) ψ^-_{ω,f}(x_j) = L^{-2} Σ_n f(n) φ̂^+_{n,ω} φ̂^-_{n,ω}`. -/
theorem sampled_pair_eq (L : ℝ) (hL : L ≠ 0) (N : ℕ) (hN0 : 0 < N)
    (hN : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N) (f : ℤ × ℤ → ℂ) (w : ℤˣ) :
    ((L : ℂ) / N) ^ 2 • ∑ j : Fin N × Fin N,
        positionField c0 L N true w j * weightedField c0 L N f w j =
      ((L : ℂ) ^ 2)⁻¹ • ∑ n ∈ irModes c0 L,
        f n • (phiMode c0 L true n w * phiMode c0 L false n w) := by
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
  set s := irModes c0 L
  set ℓ : ℂ := ((L : ℂ) ^ 2)⁻¹
  have hexp : ∀ j : Fin N × Fin N, positionField c0 L N true w j * weightedField c0 L N f w j =
      ∑ n ∈ s, ∑ n' ∈ s, ((ℓ * ℓ * f n') * (samplePhase N n j * (samplePhase N n' j)⁻¹)) •
        (phiMode c0 L true n w * phiMode c0 L false n' w) := by
    intro j
    unfold positionField weightedField
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun n' _ => ?_
    rw [smul_mul_smul_comm]
    simp only [ite_true]
    congr 1
    ring
  have hphase : ∀ n ∈ s, ∀ n' ∈ s,
      ∑ j : Fin N × Fin N, samplePhase N n j * (samplePhase N n' j)⁻¹ =
        if n = n' then (N : ℂ) ^ 2 else 0 := by
    intro n hn n' hn'
    simp_rw [samplePhase_pair]
    obtain ⟨a₁, b₁⟩ := hN n hn
    obtain ⟨a₂, b₂⟩ := hN n' hn'
    have hm1 : |(n - n').1| < N := by
      simp only [Prod.fst_sub]
      rw [abs_lt]; constructor <;>
        linarith [abs_le.mp (le_refl |n.1|), abs_le.mp (le_refl |n'.1|)]
    have hm2 : |(n - n').2| < N := by
      simp only [Prod.snd_sub]
      rw [abs_lt]; constructor <;>
        linarith [abs_le.mp (le_refl |n.2|), abs_le.mp (le_refl |n'.2|)]
    rw [sum_fin_prod_exp hN0 hm1 hm2]
    by_cases h : n = n'
    · simp [h]
    · simp [h, sub_eq_zero]
  rw [Finset.sum_congr rfl fun j _ => hexp j, Finset.sum_comm, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.sum_comm, Finset.smul_sum]
  have h2 : ∀ n' ∈ s, ((L : ℂ) / N) ^ 2 • ∑ j : Fin N × Fin N,
      ((ℓ * ℓ * f n') * (samplePhase N n j * (samplePhase N n' j)⁻¹)) •
        (phiMode c0 L true n w * phiMode c0 L false n' w) =
      if n = n' then (ℓ * f n) • (phiMode c0 L true n w * phiMode c0 L false n w) else 0 := by
    intro n' hn'
    rw [← Finset.sum_smul, ← Finset.mul_sum, hphase n hn n' hn', smul_smul]
    split_ifs with h
    · subst h
      congr 1
      simp only [ℓ]
      field_simp
    · simp
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq]
  simp only [hn, ite_true, smul_smul]

/-- The weight `ν_ω + q·G_ω` of the local quadratic at the mode `n`. -/
noncomputable def quadWeight (L : ℝ) (nu : ℤˣ → ℂ) (grad : ℤˣ → ℂ × ℂ) (w : ℤˣ) (n : ℤ × ℤ) : ℂ :=
  nu w + ((adaptedMode L n).1 : ℂ) * (grad w).1 + ((adaptedMode L n).2 : ℂ) * (grad w).2

/-- **The local quadratic as a sampled position integral** (PROVEN): if the grid resolves
differences of infrared modes, `L^{-2} Σ_{n,ω} φ̂^+[ν_ω + q·G_ω]φ̂^- =
(L/N)² Σ_j Σ_ω ψ^+_ω(x_j) ψ^-_{ω,ν+q·G}(x_j)`. -/
theorem localQuadratic_eq_sampled (L : ℝ) (hL : L ≠ 0) (N : ℕ) (hN0 : 0 < N)
    (hN : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N) (nu : ℤˣ → ℂ)
    (grad : ℤˣ → ℂ × ℂ) :
    localQuadratic c0 L nu grad = ((L : ℂ) / N) ^ 2 • ∑ j : Fin N × Fin N, ∑ w : ℤˣ,
      positionField c0 L N true w j * weightedField c0 L N (quadWeight L nu grad w) w j := by
  rw [Finset.sum_comm, Finset.smul_sum]
  simp only [sampled_pair_eq c0 L hL N hN0 hN]
  unfold localQuadratic
  rw [Finset.sum_comm, Finset.smul_sum]
  rfl

/-- **Value and derivative probes** (PROVEN): the weighted field of the local quadratic is the
combination of the value probe and the two momentum (derivative) probes. -/
theorem weightedField_quadWeight (L : ℝ) (N : ℕ) (nu : ℤˣ → ℂ) (grad : ℤˣ → ℂ × ℂ) (w : ℤˣ)
    (j : Fin N × Fin N) :
    weightedField c0 L N (quadWeight L nu grad w) w j =
      nu w • weightedField c0 L N (fun _ => 1) w j +
        (grad w).1 • weightedField c0 L N (fun n => ((adaptedMode L n).1 : ℂ)) w j +
        (grad w).2 • weightedField c0 L N (fun n => ((adaptedMode L n).2 : ℂ)) w j := by
  have hf : quadWeight L nu grad w = nu w • (fun _ => (1 : ℂ)) +
      (grad w).1 • (fun n : ℤ × ℤ => ((adaptedMode L n).1 : ℂ)) +
      (grad w).2 • (fun n : ℤ × ℤ => ((adaptedMode L n).2 : ℂ)) := by
    funext n
    simp only [quadWeight, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hf, weightedField_add, weightedField_add, weightedField_smul, weightedField_smul,
    weightedField_smul]

end TiltedIsing.Impl.Reference.GMT20Parameters
