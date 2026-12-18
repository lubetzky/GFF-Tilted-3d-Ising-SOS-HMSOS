-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsAnalytic
import Mathlib.Tactic

/-!
# Prescribed free zeros

The density and momentum conventions are the RG definitions. The determinant
calculation below is the real independence calculation at §5.5.3 [`sec:fixed-sector-limit`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG

instance : TopologicalSpace OpenDensitySimplex := by
  unfold OpenDensitySimplex
  infer_instance

/-- The two unit complex phases at the prescribed Fermi momentum (§5.5.3 [`sec:fixed-sector-limit`]). -/
noncomputable def freeFermiPhase (ρ : OpenDensitySimplex) (i : Fin 2) : ℂ :=
  Complex.exp (((if i = 0 then (freeFermiMomentum ρ).1 else
    (freeFermiMomentum ρ).2 : ℝ) : ℂ) * Complex.I)

/-- Each coordinate of a density in the open simplex lies strictly below one. -/
theorem openDensitySimplex_lt_one (ρ : OpenDensitySimplex) (i : Fin 3) : ρ.1 i < 1 := by
  have hs := ρ.2.2
  simp only [Fin.sum_univ_three] at hs
  fin_cases i
  · change ρ.1 0 < 1
    linarith [ρ.2.1 1, ρ.2.1 2]
  · change ρ.1 1 < 1
    linarith [ρ.2.1 0, ρ.2.1 2]
  · change ρ.1 2 < 1
    linarith [ρ.2.1 0, ρ.2.1 1]

/-- The oriented real determinant of the prescribed phases is `sin(πρ₁)`.
This is positive in the whole open simplex (§5.5.3 [`sec:fixed-sector-limit`]). -/
theorem freeFermiPhase_determinant (ρ : OpenDensitySimplex) :
    (freeFermiPhase ρ 0).re * (freeFermiPhase ρ 1).im -
      (freeFermiPhase ρ 0).im * (freeFermiPhase ρ 1).re =
        Real.sin (Real.pi * ρ.1 0) := by
  have hs := ρ.2.2
  simp only [Fin.sum_univ_three] at hs
  have hd : (freeFermiPhase ρ 0).re * (freeFermiPhase ρ 1).im -
      (freeFermiPhase ρ 0).im * (freeFermiPhase ρ 1).re =
        Real.sin ((freeFermiMomentum ρ).2 - (freeFermiMomentum ρ).1) := by
    norm_num [freeFermiPhase, Complex.exp_ofReal_mul_I, Real.sin_sub, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    <;> ring
  have harg : (freeFermiMomentum ρ).2 - (freeFermiMomentum ρ).1 =
      -(Real.pi * ρ.1 0 + Real.pi) := by
    dsimp [freeFermiMomentum]
    linear_combination Real.pi * hs
  rw [hd, harg, Real.sin_neg, Real.sin_add_pi, neg_neg]

/-- The determinant is strictly positive, so no two prescribed phases are real-parallel. -/
theorem freeFermiPhase_determinant_pos (ρ : OpenDensitySimplex) :
    0 < Real.sin (Real.pi * ρ.1 0) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (ρ.2.1 0))
    (by nlinarith [openDensitySimplex_lt_one ρ 0, Real.pi_pos])

/-- The two prescribed phases are linearly independent over the reals. -/
theorem freeFermiPhase_linearIndependent (ρ : OpenDensitySimplex) :
    LinearIndependent ℝ (freeFermiPhase ρ) := by
  rw [linearIndependent_fin2]
  constructor
  · exact Complex.exp_ne_zero _
  · intro a ha
    have hr := congrArg Complex.re ha
    have hi := congrArg Complex.im ha
    simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_add] at hr hi
    have hd := freeFermiPhase_determinant ρ
    have hp := freeFermiPhase_determinant_pos ρ
    simp only [add_zero] at hi
    rw [← hr, ← hi] at hd
    have hz : a * (freeFermiPhase ρ 1).re * (freeFermiPhase ρ 1).im -
        a * (freeFermiPhase ρ 1).im * (freeFermiPhase ρ 1).re = 0 := by ring
    linarith

/-- Uniform real independence on every compact density set, expressed by a common positive
lower bound for the determinant (§5.5.3 [`sec:fixed-sector-limit`]). -/
theorem freeFermiPhase_uniform_determinant (K : Set OpenDensitySimplex) (hK : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ ∈ K,
      c ≤ (freeFermiPhase ρ 0).re * (freeFermiPhase ρ 1).im -
        (freeFermiPhase ρ 0).im * (freeFermiPhase ρ 1).re := by
  by_cases he : K.Nonempty
  · have hc : Continuous (fun ρ : OpenDensitySimplex => Real.sin (Real.pi * ρ.1 0)) := by
      change Continuous (fun ρ : {ρ : Fin 3 → ℝ //
        (∀ i, 0 < ρ i) ∧ ∑ i : Fin 3, ρ i = 1} => Real.sin (Real.pi * ρ.1 0))
      exact Real.continuous_sin.comp
        (continuous_const.mul ((continuous_apply 0).comp continuous_subtype_val))
    obtain ⟨ρ, hρ, hmin⟩ := hK.exists_isMinOn he hc.continuousOn
    exact ⟨_, freeFermiPhase_determinant_pos ρ, fun η hη => by
      rw [freeFermiPhase_determinant]
      exact hmin hη⟩
  · exact ⟨1, zero_lt_one, fun ρ hρ => False.elim (he ⟨ρ, hρ⟩)⟩

/-- Real free weights give conjugate values at opposite momenta. -/
theorem freeDispersion_neg (w : Fin 3 → ℝ) (p : ℝ × ℝ) :
    freeDispersion w (-p) = star (freeDispersion w p) := by
  change _ = (starRingEnd ℂ) _
  simp [freeDispersion, map_add, map_mul, ← Complex.exp_conj]

/-- Both prescribed momenta are zeros, with no additional premise (§5.5.3 [`sec:fixed-sector-limit`]). -/
theorem freeDispersion_prescribed_zeros (ρ : OpenDensitySimplex) :
    freeDispersion (freeWeights ρ) (freeFermiMomentum ρ) = 0 ∧
      freeDispersion (freeWeights ρ) (-freeFermiMomentum ρ) = 0 := by
  exact ⟨freeDispersion_freeWeights_zero ρ, by
    rw [freeDispersion_neg, freeDispersion_freeWeights_zero, star_zero]⟩

end TiltedIsing.Impl.Transfer
