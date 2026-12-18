-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Two Fourier profiles for a punctured Ward test -/

public section

open Set Metric
open scoped ContDiff

namespace TiltedIsing.Impl.Reference

/-- A smooth compactly supported test on a punctured momentum region has
the two separate Fourier profiles of the proof of Proposition 5.50 [`thm:sharp-source-flow`]. The second profile
is identically one on an open neighbourhood of the support of the test. -/
theorem packet7C3WardFourierProfiles_of_puncturedTest
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (φ : (ℝ × ℝ) → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hSupp : tsupport φ ⊆ U \ {0}) :
    ∃ J₁ J₂ : (ℝ × ℝ) → ℂ,
      ContDiff ℝ ∞ J₁ ∧ ContDiff ℝ ∞ J₂ ∧
      HasCompactSupport J₁ ∧ HasCompactSupport J₂ ∧
      tsupport J₂ ⊆ U \ {0} ∧
      (∃ O : Set (ℝ × ℝ), IsOpen O ∧ tsupport φ ⊆ O ∧ EqOn J₂ 1 O) ∧
      (∀ k, J₁ (-k) = φ k) ∧ (∀ k, J₁ (-k) * J₂ k = φ k) := by
  classical
  let K := tsupport φ
  have hOpen : IsOpen (U \ ({0} : Set (ℝ × ℝ))) := hU.sdiff isClosed_singleton
  obtain ⟨δ, hδ, hδU⟩ := hc.exists_cthickening_subset_open hOpen hSupp
  let O := thickening (δ/2) K
  have hO : IsOpen O := isOpen_thickening
  have hKO : K ⊆ O := self_subset_thickening (half_pos hδ) K
  have hOδ : closure O ⊆ thickening δ K :=
    (closure_thickening_subset_cthickening _ _).trans
      (cthickening_subset_thickening' hδ (half_lt_self hδ) K)
  obtain ⟨b, hb, _, hbSupp, hbOne⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) isOpen_thickening isClosed_closure hOδ
  let J₁ := φ ∘ Neg.neg
  let J₂ (k : ℝ × ℝ) := (b k : ℂ)
  have hJ₂ : tsupport J₂ = closure (thickening δ K) := by
    have h : Function.support J₂ = Function.support b := by
      ext k
      simp [J₂, Function.mem_support]
    unfold tsupport
    rw [h, hbSupp]
  have hJ₂K : HasCompactSupport J₂ := by
    change IsCompact (tsupport J₂)
    rw [hJ₂]
    exact hc.cthickening.of_isClosed_subset isClosed_closure
      (closure_thickening_subset_cthickening δ K)
  have hJ₂U : tsupport J₂ ⊆ U \ {0} := by
    rw [hJ₂]
    exact (closure_thickening_subset_cthickening δ K).trans hδU
  have hOne : EqOn J₂ 1 O := fun k hk => by
    change (b k : ℂ) = 1
    rw [(hbOne k).mp (subset_closure hk), Complex.ofReal_one]
  have hRead (k : ℝ × ℝ) : J₁ (-k) = φ k := by simp [J₁]
  refine ⟨J₁, J₂, hφ.comp contDiff_neg, Complex.ofRealCLM.contDiff.comp hb,
    hc.comp_homeomorph (Homeomorph.neg (ℝ × ℝ)), hJ₂K, hJ₂U, ⟨O,hO,hKO,hOne⟩, hRead, ?_⟩
  intro k
  rw [hRead]
  by_cases hk : k ∈ K
  · rw [hOne (hKO hk), Pi.one_apply, mul_one]
  · have hZero : φ k = 0 := by
      by_contra hne
      exact hk (subset_closure hne)
    rw [hZero, zero_mul]

end TiltedIsing.Impl.Reference
