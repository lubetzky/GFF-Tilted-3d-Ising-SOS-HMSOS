-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Height.HeightTestSummable
import Mathlib.Tactic

/-!
# B3: the tested lattice expansion

Lemma 5.52 [`lem:low-momentum-density-comparison`]; the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`]: the lattice covariance `κ(x)` on a smooth
test `ψ̌` is the sum of the ultraviolet multiplier and the dyadic shell multipliers tested against `ψ`.
For an `ℓ¹` family `a : ℤ² → ℂ` the lattice multiplier is `p ↦ ∑_x e^{-ip·x} a(x)`, and the pairing
`∑_x a(x) ψ̌(x) = ∫ ψ(p) (∑_x e^{-ip·x} a(x)) dp` (`hasSum_mul_heightLatticeTransform`, Fubini);
a lattice expansion `κ = uv + ∑_j ell_j` with `‖ell_j(x)‖ ≤ A_j`, `∑_j A_j < ∞` and `ψ̌ ∈ ℓ¹` (B2')
then gives the tested expansion `tested_lattice_expansion`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace TiltedIsing.Impl.Height

noncomputable section

local notation "Plane" => HeightTestPlane

/-- The lattice multiplier `p ↦ ∑_x e^{-ip·x} a(x)` of a lattice kernel `a`. -/
def latticeMultiplier (a : ℤ × ℤ → ℂ) (p : Plane) : ℂ :=
  ∑' x : ℤ × ℤ, heightTestPhase p (-x) * a x

theorem continuous_heightTestPhase' (x : ℤ × ℤ) :
    Continuous fun p : Plane => heightTestPhase p x := by
  unfold heightTestPhase heightTestAngle
  fun_prop

/-- Fubini: the pairing of an `ℓ¹` lattice kernel with `ψ̌` is the integral of its multiplier
against `ψ`. -/
theorem hasSum_mul_heightLatticeTransform {ψ : Plane → ℝ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) {a : ℤ × ℤ → ℂ} (ha : Summable fun x => ‖a x‖) :
    HasSum (fun x => a x * heightLatticeTransform ψ x)
      (∫ p, (ψ p : ℂ) * latticeMultiplier a p) := by
  set Fx : ℤ × ℤ → Plane → ℂ := fun x q => (ψ q : ℂ) * (heightTestPhase q (-x) * a x) with hFx
  have hcont : ∀ x, Continuous (Fx x) := fun x => by
    have := continuous_heightTestPhase' (-x)
    simp only [hFx]; fun_prop
  have hcs : ∀ x, HasCompactSupport (Fx x) := fun x => by
    have h1 : HasCompactSupport fun q => (ψ q : ℂ) := hc.comp_left Complex.ofReal_zero
    exact h1.mul_right
  have hint : ∀ x, Integrable (Fx x) volume := fun x => (hcont x).integrable_of_hasCompactSupport (hcs x)
  have hψint : Integrable (fun q => ‖(ψ q : ℂ)‖) volume := by
    have h1 : HasCompactSupport fun q => (ψ q : ℂ) := hc.comp_left Complex.ofReal_zero
    exact ((Complex.continuous_ofReal.comp hψ).norm).integrable_of_hasCompactSupport h1.norm
  have hnorm : ∀ x, ∫ q, ‖Fx x q‖ = ‖a x‖ * ∫ q, ‖(ψ q : ℂ)‖ := fun x => by
    simp only [hFx, norm_mul, norm_heightTestPhase, one_mul]
    rw [integral_mul_const, mul_comm]
  have hsum : Summable fun x => ∫ q, ‖Fx x q‖ := by
    simp only [hnorm]; exact ha.mul_right _
  have h := hasSum_integral_of_summable_integral_norm hint hsum
  have e1 : ∀ x, ∫ q, Fx x q = a x * heightLatticeTransform ψ x := fun x => by
    simp only [hFx, heightLatticeTransform]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    ring
  have e2 : ∫ q, ∑' x, Fx x q = ∫ p, (ψ p : ℂ) * latticeMultiplier a p := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [hFx, latticeMultiplier]
    rw [tsum_mul_left]
  simp only [e1, e2] at h
  exact h

/-- **B3 (tested lattice expansion).** If the lattice covariance is `κ = uv + ∑_j ell_j` with
`‖ell_j(x)‖ ≤ A_j` uniformly in `x`, `A` summable, and `uv`, `ell_j` in `ℓ¹`, then for every
`ψ ∈ C_c^∞` the pairing `∑_x κ(x) ψ̌(x)` is the ultraviolet multiplier tested against `ψ` plus the
sum of the shell multipliers tested against `ψ`, and the shell series converges absolutely. -/
theorem tested_lattice_expansion {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (κ uv : ℤ × ℤ → ℂ) (ell : ℕ → ℤ × ℤ → ℂ) (A : ℕ → ℝ)
    (hκ : ∀ x, κ x = uv x + ∑' j, ell j x) (hA : Summable A)
    (hell : ∀ j x, ‖ell j x‖ ≤ A j) (huv : Summable fun x => ‖uv x‖)
    (hell1 : ∀ j, Summable fun x => ‖ell j x‖) :
    Summable (fun j => ‖∫ p, (ψ p : ℂ) * latticeMultiplier (ell j) p‖) ∧
    HasSum (fun x => κ x * heightLatticeTransform ψ x)
      ((∫ p, (ψ p : ℂ) * latticeMultiplier uv p) +
        ∑' j, ∫ p, (ψ p : ℂ) * latticeMultiplier (ell j) p) := by
  have hψc : Continuous ψ := hψ.continuous
  have hS := summable_norm_heightLatticeTransform hψ hc
  have hnA : ∀ j x, ‖ell j x‖ ≤ A j := hell
  have hA0 : ∀ j, 0 ≤ A j := fun j => (norm_nonneg _).trans (hell j 0)
  -- the double family
  have hprod : Summable (fun q : ℕ × (ℤ × ℤ) => ‖ell q.1 q.2 * heightLatticeTransform ψ q.2‖) := by
    have hm : Summable (fun q : ℕ × (ℤ × ℤ) => A q.1 * ‖heightLatticeTransform ψ q.2‖) :=
      Summable.mul_of_nonneg hA hS (fun j => hA0 j) (fun x => norm_nonneg _)
    refine Summable.of_nonneg_of_le (fun q => norm_nonneg _) (fun q => ?_) hm
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hell q.1 q.2) (norm_nonneg _)
  have hprodc : Summable (fun q : ℕ × (ℤ × ℤ) => ell q.1 q.2 * heightLatticeTransform ψ q.2) :=
    hprod.of_norm
  -- shell sums
  have hshell : ∀ j, HasSum (fun x => ell j x * heightLatticeTransform ψ x)
      (∫ p, (ψ p : ℂ) * latticeMultiplier (ell j) p) :=
    fun j => hasSum_mul_heightLatticeTransform hψc hc (hell1 j)
  have huvs : HasSum (fun x => uv x * heightLatticeTransform ψ x)
      (∫ p, (ψ p : ℂ) * latticeMultiplier uv p) :=
    hasSum_mul_heightLatticeTransform hψc hc huv
  have hinner : ∀ j, ∑' x, ell j x * heightLatticeTransform ψ x =
      ∫ p, (ψ p : ℂ) * latticeMultiplier (ell j) p := fun j => (hshell j).tsum_eq
  -- summability of the shell tested values
  have hsjn : Summable (fun j => ‖∫ p, (ψ p : ℂ) * latticeMultiplier (ell j) p‖) := by
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) hprod.prod
    rw [← (hshell j).tsum_eq]
    exact norm_tsum_le_tsum_norm (hprod.prod_factor j)
  refine ⟨hsjn, ?_⟩
  -- the family on `ℤ² × ℕ`, fibered over `x`
  have hswap : Summable (fun q : (ℤ × ℤ) × ℕ => ell q.2 q.1 * heightLatticeTransform ψ q.1) :=
    (Equiv.summable_iff (Equiv.prodComm (ℤ × ℤ) ℕ)).2 hprodc
  have hfib : ∀ x : ℤ × ℤ, HasSum (fun j => ell j x * heightLatticeTransform ψ x)
      (∑' j, ell j x * heightLatticeTransform ψ x) := fun x =>
    (hswap.prod_factor x).hasSum
  have hg : HasSum (fun x : ℤ × ℤ => ∑' j, ell j x * heightLatticeTransform ψ x)
      (∑' q : (ℤ × ℤ) × ℕ, ell q.2 q.1 * heightLatticeTransform ψ q.1) :=
    hswap.hasSum.prod_fiberwise hfib
  have hval : (∑' q : (ℤ × ℤ) × ℕ, ell q.2 q.1 * heightLatticeTransform ψ q.1) =
      ∑' j, ∫ p, (ψ p : ℂ) * latticeMultiplier (ell j) p := by
    have h1 := (Equiv.prodComm (ℤ × ℤ) ℕ).tsum_eq
      (fun q : ℕ × (ℤ × ℤ) => ell q.1 q.2 * heightLatticeTransform ψ q.2)
    have h2 := hprodc.tsum_prod
    have h1' : (∑' q : (ℤ × ℤ) × ℕ, ell q.2 q.1 * heightLatticeTransform ψ q.1) =
        ∑' q : ℕ × (ℤ × ℤ), ell q.1 q.2 * heightLatticeTransform ψ q.2 := h1
    rw [h1', h2]
    exact tsum_congr fun j => (hshell j).tsum_eq
  have hsum := huvs.add hg
  have hκs : (fun x => κ x * heightLatticeTransform ψ x) = fun x =>
      uv x * heightLatticeTransform ψ x + ∑' j, ell j x * heightLatticeTransform ψ x := by
    funext x
    rw [hκ x, add_mul, tsum_mul_right]
  rw [hκs, ← hval]
  exact hsum

end

end TiltedIsing.Impl.Height

