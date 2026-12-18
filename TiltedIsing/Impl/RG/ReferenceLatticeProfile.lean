-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredShellInstanceNonvacuity
import Mathlib.Tactic

/-!
# The admissible radial profile of the reference model

The source (§5.4.1 [`sec:infrared-scales`]) fixes ONE cutoff, the radial bump of [GMT17, App. C, (C.3)] on its
central support, and identifies it with [GMT20, Eq. (6.6)] by labelling the zeros so that
`Δ = det A > 0`. The reference model is therefore parametrized by the
admissible radial profile `χ`, and every dimer family and its reference model are instantiated
with the SAME `χ`.

The profile is the source's `χ` of §5.4.1 [`sec:infrared-scales`]: "With `χ` a nonincreasing radial Gevrey-2 cutoff equal to one on the unit ball and zero outside the radius-two ball". A
`ReferenceLatticeProfile` records exactly the `χ`-fields of `InfraredShellData`, so that
`InfraredShellData.referenceLatticeProfile D` is the profile of the dimer family `D` (no field is
added or dropped), and `referenceLatticeHoneycombProfile` is the honeycomb instance
`χ = honeycombShellCutoff`, which is also the profile of `honeycombInfraredShellData`
(`honeycombInfraredShellData_referenceLatticeProfile`, by `rfl`). GMT20's scalar profile is then
`χ̄(r) = χ(√Δ r/s₀)` (§5.4.1 [`sec:infrared-scales`]; `referenceLatticeGMT20Profile`), whose transition radii are
`c₀/2, c₀` (`referenceLatticeGMT20Profile_eq_one`, `_eq_zero`).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff

/-- An admissible radial profile (source §5.4.1 [`sec:infrared-scales`]; GMT20 §6.1, Eq. (6.6)): an even, radial,
radially nonincreasing Gevrey-2 function, equal to one on the unit ball and zero outside the
radius-two ball. The fields are exactly the `χ`-fields of `InfraredShellData`. -/
structure ReferenceLatticeProfile where
  /-- The profile `χ`. -/
  chi : (ℝ × ℝ) → ℝ
  chi_gevreyTwo : IsGevreyTwo chi
  chi_even : ∀ q, chi (-q) = chi q
  chi_radial : ∀ q r, momentumNorm q = momentumNorm r → chi q = chi r
  chi_antitone : ∀ q r, momentumNorm q ≤ momentumNorm r → chi r ≤ chi q
  chi_one : ∀ q, momentumNorm q ≤ 1 → chi q = 1
  chi_zero : ∀ q, 2 ≤ momentumNorm q → chi q = 0

/-- The admissible profile of a dimer family: the `χ` of its infrared shell datum. -/
def InfraredShellData.referenceLatticeProfile (D : InfraredShellData) :
    ReferenceLatticeProfile where
  chi := D.chi
  chi_gevreyTwo := D.chi_gevreyTwo
  chi_even := D.chi_even
  chi_radial := D.chi_radial
  chi_antitone := D.chi_antitone
  chi_one := D.chi_one
  chi_zero := D.chi_zero

theorem InfraredShellData.referenceLatticeProfile_chi (D : InfraredShellData) :
    D.referenceLatticeProfile.chi = D.chi := rfl

/-- The honeycomb profile `χ = honeycombShellCutoff`, the radial profile of the square model of
`ReferenceDensityTorusSetup.lean`. -/
noncomputable def referenceLatticeHoneycombProfile : ReferenceLatticeProfile where
  chi := honeycombShellCutoff
  chi_gevreyTwo := honeycombShellCutoff_gevreyTwo
  chi_even := honeycombShellCutoff_even
  chi_radial := honeycombShellCutoff_radial
  chi_antitone := honeycombShellCutoff_antitone
  chi_one := honeycombShellCutoff_one
  chi_zero := honeycombShellCutoff_zero

theorem referenceLatticeHoneycombProfile_chi :
    referenceLatticeHoneycombProfile.chi = honeycombShellCutoff := rfl

/-- The honeycomb dimer family and the honeycomb reference model carry the same profile. -/
theorem honeycombInfraredShellData_referenceLatticeProfile :
    honeycombInfraredShellData.referenceLatticeProfile = referenceLatticeHoneycombProfile := rfl

namespace ReferenceLatticeProfile

variable (χ : ReferenceLatticeProfile)

theorem chi_contDiff : ContDiff ℝ ∞ χ.chi := χ.chi_gevreyTwo.1

theorem chi_le_one (q : ℝ × ℝ) : χ.chi q ≤ 1 := by
  have h0 : momentumNorm (0 : ℝ × ℝ) ≤ 1 := by simp [momentumNorm]
  have hn : momentumNorm (0 : ℝ × ℝ) ≤ momentumNorm q := by
    rw [show momentumNorm (0 : ℝ × ℝ) = 0 by simp [momentumNorm]]
    exact momentumNorm_nonneg q
  rw [← χ.chi_one 0 h0]
  exact χ.chi_antitone 0 q hn

theorem chi_nonneg (q : ℝ × ℝ) : 0 ≤ χ.chi q := by
  set r : ℝ × ℝ := (max (momentumNorm q) 2, 0) with hr
  have hnorm : momentumNorm r = max (momentumNorm q) 2 := by
    rw [hr]
    simp only [momentumNorm]
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (le_trans (by norm_num) (le_max_right _ _))]
  have hzero : χ.chi r = 0 := χ.chi_zero r (by rw [hnorm]; exact le_max_right _ _)
  rw [← hzero]
  exact χ.chi_antitone q r (by rw [hnorm]; exact le_max_left _ _)

theorem chi_mem_unitInterval (q : ℝ × ℝ) : 0 ≤ χ.chi q ∧ χ.chi q ≤ 1 :=
  ⟨χ.chi_nonneg q, χ.chi_le_one q⟩

/-- A nonzero profile value confines the argument to the open radius-two ball. -/
theorem momentumNorm_lt_two_of_chi_ne_zero {q : ℝ × ℝ} (h : χ.chi q ≠ 0) :
    momentumNorm q < 2 := by
  by_contra h'
  exact h (χ.chi_zero q (le_of_not_gt h'))

end ReferenceLatticeProfile

end TiltedIsing.Impl.RG
