-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearFourier
import Mathlib.Tactic

/-! # Mode sums for the mixed reference bilinear

§5.7.1 [`sec:sharp-source-flow`]. The same retained momentum is used on both legs of a
zero-transfer insertion, with independent chiralities on the two legs.
-/

public section

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The retained Fourier pair with the given chiralities and momenta. -/
@[expose] noncomputable def referenceUV_retainedModePair (L : ℝ) (hL : 0 < L)
    (N : ℕ) (ω ω' : Bool) (a d : ReferenceDensityRetainedMode L hL N) :
    Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) :=
  pair (referenceDensityTorusFieldModeEquiv L hL N (ω,a))
    (referenceDensityTorusFieldModeEquiv L hL N (ω',d))

/-- The mixed mode coefficient is the sum over retained momenta with
the given difference, including the Fourier normalization. -/
theorem referenceUV_bilinearFourier_eq_retainedModeSum (L : ℝ) (hL : 0 < L)
    (N : ℕ) (ω ω' : Bool) (p : ℤ × ℤ) :
    referenceUV_bilinearFourier L hL N ω ω' p =
      ((L : ℂ)^4)⁻¹ • ∑ a : ReferenceDensityRetainedMode L hL N,
        ∑ d : ReferenceDensityRetainedMode L hL N,
          if a.val - d.val = p then referenceUV_retainedModePair L hL N ω ω' a d else 0 := by
  classical
  let e := referenceDensityTorusFieldModeEquiv L hL N
  let R := ReferenceDensityRetainedMode L hL N
  unfold referenceUV_bilinearFourier bilinearForm
  have h (a d : Bool × R) :
      referenceUV_bilinearFourierMatrix L hL N ω ω' p (e a) (e d) =
        if a.1 = ω ∧ d.1 = ω' ∧ a.2.val - d.2.val = p then ((L : ℂ)^4)⁻¹ else 0 := by
    simp [referenceUV_bilinearFourierMatrix, referenceDensityTorusDecode, e, Prod.sub_def]
  rw [← e.sum_comp]
  simp_rw [← e.sum_comp, h, ite_smul, zero_smul]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [Finset.smul_sum]
  have ha (c c' : Bool) (a d : R) :
      (if c = ω ∧ c' = ω' ∧ a.val - d.val = p then
        ((L : ℂ)^4)⁻¹ • pair (e (c,a)) (e (c',d)) else 0) =
        if c = ω then if c' = ω' then
          ((L : ℂ)^4)⁻¹ • (if a.val - d.val = p then
            referenceUV_retainedModePair L hL N ω ω' a d else 0)
          else 0 else 0 := by
    by_cases hc : c = ω <;> by_cases hc' : c' = ω' <;> simp [hc, hc', referenceUV_retainedModePair]
    split <;> first | rfl | simp only [smul_zero]
  simp_rw [ha]
  rw [Finset.sum_eq_single_of_mem ω (Finset.mem_univ _)]
  · simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single_of_mem ω' (Finset.mem_univ _)]
    · simp only [↓reduceIte]
    · intro c _ hc
      simp [hc]
  · intro c _ hc
    simp [hc]

/-- At zero transfer the two retained momenta coincide. -/
theorem referenceUV_bilinearFourier_zero_eq_retainedModeSum (L : ℝ) (hL : 0 < L)
    (N : ℕ) (ω ω' : Bool) :
    referenceUV_bilinearFourier L hL N ω ω' 0 =
      ((L : ℂ)^4)⁻¹ • ∑ a : ReferenceDensityRetainedMode L hL N,
        referenceUV_retainedModePair L hL N ω ω' a a := by
  rw [referenceUV_bilinearFourier_eq_retainedModeSum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [sub_self, if_pos rfl]
  · intro d _ hd
    exact if_neg (fun h => hd (Subtype.ext (sub_eq_zero.mp h).symm))

end TiltedIsing.Impl.RG
