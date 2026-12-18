-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20FiniteModelInteraction
import Mathlib.Tactic

/-! # Coupling normalization for the GMT20 interaction

The interaction in GMT20 (4.11) is linear in the physical coupling.  The
power identity records the corresponding factor at every finite expansion
order, before the spatial selected-measure identification.
-/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.Grassmann

/-- The actual coefficientwise-integrated interaction is linear in its
physical coupling. -/
theorem gmt20_interactionOf_coupling (P : GMT20Parameters) (L : ℝ) (N : ℤ)
    (lam : ℝ) (Φ : Bool → ℤˣ → ℝ × ℝ → Algebra (P.dim L N)) :
    P.interactionOf L N lam Φ = (lam : ℂ) • P.interactionOf L N 1 Φ := by
  unfold GMT20Parameters.interactionOf
  simp only [Complex.ofReal_one, smul_smul]
  congr 1
  ring

/-- The coupling factor at order `r` in the actual GMT20 interaction. -/
theorem gmt20_interactionOf_pow_coupling (P : GMT20Parameters) (L : ℝ) (N : ℤ)
    (lam : ℝ) (Φ : Bool → ℤˣ → ℝ × ℝ → Algebra (P.dim L N)) (r : ℕ) :
    (P.interactionOf L N lam Φ)^r = (lam : ℂ)^r • (P.interactionOf L N 1 Φ)^r := by
  rw [gmt20_interactionOf_coupling]
  exact smul_pow _ _ _

/-- The actual finite GMT20 Boltzmann factor is a polynomial in the physical
coupling with the factorial normalization of the exponential. -/
theorem gmt20_boltzmann_coupling_series (P : GMT20Parameters) (L : ℝ) (N : ℤ)
    (lam : ℝ) :
    P.boltzmann L N lam =
      ∑ r ∈ Finset.range ((Finset.univ : Finset (Finset (Fin (2 * P.dim L N)))).card + 1),
        ((Nat.factorial r : ℂ)⁻¹ * (lam : ℂ)^r) • (P.scaledInteraction L N 1)^r := by
  unfold GMT20Parameters.boltzmann grassmannExp finiteExp
  apply Finset.sum_congr rfl
  intro r hr
  unfold GMT20Parameters.scaledInteraction
  rw [gmt20_interactionOf_pow_coupling]
  simp only [smul_smul]

/-- The finite partition value has the corresponding coupling polynomial,
with coefficients given by the actual GMT20 Wick functional. -/
theorem gmt20_partitionValue_coupling_series (P : GMT20Parameters) (L : ℝ) (N : ℤ)
    (lam : ℝ) :
    P.partitionValue L N lam =
      ∑ r ∈ Finset.range ((Finset.univ : Finset (Finset (Fin (2 * P.dim L N)))).card + 1),
        ((Nat.factorial r : ℂ)⁻¹ * (lam : ℂ)^r) *
          P.wick L N ((P.scaledInteraction L N 1)^r) := by
  unfold GMT20Parameters.partitionValue
  rw [gmt20_boltzmann_coupling_series]
  simp only [map_sum, map_smul, smul_eq_mul]

end TiltedIsing.Impl.Reference
