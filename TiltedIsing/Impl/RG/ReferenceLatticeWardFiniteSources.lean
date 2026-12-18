-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardGaussianScalarBound
import Mathlib.Tactic

/-! # The scalar Ward bound for finitely many sources with square-summable Sobolev cost -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Fourier projection of two integral source coefficient functions onto a finite transfer set. -/
@[expose] noncomputable def referenceLatticeWardProjectedSource (F : Finset (ℤ × ℤ))
    (A : Bool → (ℤ × ℤ) → ℂ) : ReferenceDensityTorusSource :=
  (Finset.univ.product F).map
    ⟨fun x : Bool × (ℤ × ℤ) => ⟨x.1, x.2, A x.1 x.2⟩,
      fun x y h => Prod.ext (congrArg ReferenceDensityTorusSourceTerm.chirality h)
        (congrArg ReferenceDensityTorusSourceTerm.momentum h)⟩

private theorem referenceLatticeWardProjectedSource_coefficient (F : Finset (ℤ × ℤ))
    (A : Bool → (ℤ × ℤ) → ℂ) (ω : Bool) (p : ℤ × ℤ) :
    referenceLatticeWardSourceCoefficient (referenceLatticeWardProjectedSource F A) ω p =
      if p ∈ F then A ω p else 0 := by
  unfold referenceLatticeWardSourceCoefficient referenceLatticeWardProjectedSource
  rw [Finset.sum_map]
  change (∑ x ∈ (Finset.univ : Finset Bool) ×ˢ F,
    if x.1 = ω ∧ x.2 = p then A x.1 x.2 else 0) = _
  rw [Finset.sum_product]
  cases ω <;> simp [Fintype.sum_bool, Finset.sum_ite_eq']

private theorem referenceLatticeWardProjectedSource_cost (F : Finset (ℤ × ℤ))
    (B : Matrix (Fin 2) (Fin 2) ℝ) (A : Bool → (ℤ × ℤ) → ℂ) :
    referenceLatticeWardSourceCost B (referenceLatticeWardProjectedSource F A) =
      (∑ p ∈ F, referenceLatticeWardSobolevWeight B p *
        (‖A true p‖ ^ 2 + ‖A false p‖ ^ 2)) / referenceLatticeVolume B := by
  unfold referenceLatticeWardSourceCost
  have hF : (referenceLatticeWardProjectedSource F A).image (fun j => j.momentum) = F := by
    ext p
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, hp⟩
      obtain ⟨⟨ω, q⟩, hq, rfl⟩ := Finset.mem_map.mp hj
      change q = p at hp
      subst p
      exact (Finset.mem_product.mp hq).2
    · intro hp
      refine ⟨⟨true, p, A true p⟩, Finset.mem_map.mpr ?_, rfl⟩
      exact ⟨(true, p), Finset.mem_product.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
  rw [hF]
  congr 1
  exact Finset.sum_congr rfl fun p hp => by simp [referenceLatticeWardProjectedSource_coefficient, hp]

private theorem referenceLatticeWardSourceCombination_norm_sq_le (m : ℕ) (z A : Fin m → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖∑ i, z i * A i‖ ^ 2 ≤ (m : ℝ) * ∑ i, ‖A i‖ ^ 2 := by
  have hn : ‖∑ i, z i * A i‖ ≤ ∑ i, ‖A i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hz i)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ (fun _ : Fin m => 1)
      (fun i => ‖A i‖))

/-- A finite list of source Fourier sequences of finite (H^2) cost has a common scalar bound in
the amplitude polydisc. The cost uses the full grid and controls every finite Fourier projection.
The coupling radius is the same across the compact shape family. -/
theorem referenceLatticeWardFiniteSources_bounded_of_sobolevSummable
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ γ > (0 : ℝ), ∀ S ∈ K, ∀ V ≥ (1 : ℝ),
      let B := Real.sqrt V • S
      ∀ (hB : B.det ≠ 0) (m : ℕ) (A : Fin m → Bool → (ℤ × ℤ) → ℂ),
      (∀ i ω, Summable (fun p => referenceLatticeWardSobolevWeight B p * ‖A i ω p‖ ^ 2)) →
      ∃ M > (0 : ℝ), ∀ (N : ℕ) (g : ℂ), ‖g‖ < γ →
      ∀ (z : Fin m → ℂ), (∀ i, ‖z i‖ ≤ 1) → ∀ F : Finset (ℤ × ℤ),
        ‖referenceLatticeTorusPartition χ B hB N g
          (fun p => (referenceLatticeWardGaussianWeight 0 (referenceLatticePeriodicMomentum B p) : ℂ))
          (referenceLatticeWardProjectedSource F (fun ω p => ∑ i, z i * A i ω p))‖ ≤ M := by
  obtain ⟨C, γ, hC, hγ, h⟩ :=
    referenceLatticeWardGeneratingPolynomial_norm_le_of_unitShift χ K hK hvol
  refine ⟨γ, hγ, ?_⟩
  intro S hS V hV B hB m A hA
  let H := referenceLatticeWardSobolevWeight B
  let W := ∑' p, H p * referenceLatticeWardGaussianWeight 0 (referenceLatticePeriodicMomentum B p)
  let E := ((m : ℝ) * ∑ i, ((∑' p, H p * ‖A i true p‖ ^ 2) +
      ∑' p, H p * ‖A i false p‖ ^ 2)) / referenceLatticeVolume B
  let M := Real.exp (2 * C * E + 2 * C * V + 8 * C * γ * W)
  refine ⟨M, Real.exp_pos _, ?_⟩
  intro N g hg z hz F
  let J := referenceLatticeWardProjectedSource F (fun ω p => ∑ i, z i * A i ω p)
  have hcost : referenceLatticeWardSourceCost B J ≤ E := by
    rw [referenceLatticeWardProjectedSource_cost]
    apply div_le_div_of_nonneg_right _ (referenceLatticeVolume_pos B hB).le
    calc
      _ ≤ ∑ p ∈ F, H p * ((m : ℝ) * ∑ i, (‖A i true p‖ ^ 2 + ‖A i false p‖ ^ 2)) := by
        apply Finset.sum_le_sum
        intro p _
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        rw [Finset.sum_add_distrib, mul_add]
        exact add_le_add (referenceLatticeWardSourceCombination_norm_sq_le m z _ hz)
          (referenceLatticeWardSourceCombination_norm_sq_le m z _ hz)
      _ = (m : ℝ) * ∑ i, ((∑ p ∈ F, H p * ‖A i true p‖ ^ 2) +
          ∑ p ∈ F, H p * ‖A i false p‖ ^ 2) := by
        simp_rw [mul_left_comm (H _), Finset.mul_sum, mul_add]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro i _
        exact add_le_add ((hA i true).sum_le_tsum F fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
          ((hA i false).sum_le_tsum F fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  exact (h S hS V hV hB 0 (by norm_num) N g hg J).trans
    (Real.exp_le_exp.mpr (by dsimp [M]; gcongr))

end TiltedIsing.Impl.RG
