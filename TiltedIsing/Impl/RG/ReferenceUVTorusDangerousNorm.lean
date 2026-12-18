-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusDegreeSeries
import Mathlib.Tactic

/-! # Exact decomposition of the normalized UV norm -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The full positive-fermion norm is the irrelevant norm plus
exactly the three exceptional degrees. -/
theorem referenceUV_uvJointMass_eq_irrelevant_add_dangerous
    (γ ζ : ℝ≥0∞) (m : ℕ → ℕ → ℕ → ℝ≥0∞) :
    referenceUV_uvJointMass γ ζ m =
      referenceUV_uvIrrelevantJointMass γ ζ m +
      ((∑' r, γ^r*m r 0 2) + (∑' r, γ^r*m r 0 4) + ∑' r, γ^r*ζ*m r 1 2) := by
  let a (r q f : ℕ) := if referenceUV_uvIrrelevantPair q f then m r q f else 0
  let b (r q f : ℕ) := if q = 0 ∧ f = 2 then m r q f else 0
  let c (r q f : ℕ) := if q = 0 ∧ f = 4 then m r q f else 0
  let d (r q f : ℕ) := if q = 1 ∧ f = 2 then m r q f else 0
  have h : m = fun r q f => a r q f + (b r q f+c r q f+d r q f) := by
    funext r q f
    unfold a b c d referenceUV_uvIrrelevantPair
    by_cases hq : q = 0
    · subst q
      by_cases hf : f = 2
      · subst f; simp
      · by_cases hf' : f = 4
        · subst f; simp
        · simp [hf,hf']
    · by_cases hq' : q = 1
      · subst q
        by_cases hf : f = 2
        · subst f; simp
        · simp [hf]
      · simp [hq,hq']
  have hs (q₀ f₀ : ℕ) :
      referenceUV_uvJointMass γ ζ (fun r q f => if q = q₀ ∧ f = f₀ then m r q f else 0) =
        ∑' r, γ^r*ζ^q₀*m r q₀ f₀ := by
    unfold referenceUV_uvJointMass
    apply tsum_congr
    intro r
    rw [tsum_eq_single q₀]
    · rw [tsum_eq_single f₀]
      · simp
      · intro f hf
        simp [hf]
    · intro q hq
      simp [hq]
  change referenceUV_uvJointMass γ ζ m = referenceUV_uvJointMass γ ζ a + _
  nth_rw 1 [h]
  have he (u v : ℕ → ℕ → ℕ → ℝ≥0∞) :
      referenceUV_uvJointMass γ ζ (fun r q f => u r q f + v r q f) =
        referenceUV_uvJointMass γ ζ u + referenceUV_uvJointMass γ ζ v := by
    unfold referenceUV_uvJointMass
    simp only [mul_add, ENNReal.tsum_add]
  rw [he, he, he]
  have hb := hs 0 2
  have hc := hs 0 4
  have hd := hs 1 2
  simp only [pow_zero, pow_one, mul_one] at hb hc hd
  rw [← hb, ← hc, ← hd]

end TiltedIsing.Impl.RG
