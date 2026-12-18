-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgShellControlGeneric

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic

/-! # A constant-norm Gram realization for plain marked rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped InnerProductSpace

private theorem one_le_latticeDisplacement {x y : ℤ × ℤ} (hxy : x ≠ y) :
    1 ≤ ‖jetShellSite x - jetShellSite y‖ := by
  have hz (a b : ℤ) (h : a ≠ b) : (1 : ℝ) ≤ |(a : ℝ) - b| := by
    have hn : (1 : ℤ) ≤ |a - b| := by
      have := abs_pos.mpr (sub_ne_zero.mpr h)
      omega
    exact_mod_cast hn
  by_cases h : x.1 = y.1
  · have h' : x.2 ≠ y.2 := fun he => hxy (Prod.ext h he)
    refine (hz _ _ h').trans ?_
    simpa only [Complex.sub_im, jetShellSite] using Complex.abs_im_le_norm (jetShellSite x - jetShellSite y)
  · refine (hz _ _ h).trans ?_
    simpa only [Complex.sub_re, jetShellSite] using Complex.abs_re_le_norm (jetShellSite x - jetShellSite y)

private theorem norm_filledGramVector {H : Type} [NormedAddCommGroup H]
    (v : H) (b : ℝ) (hb : ‖v‖ ≤ b) (left : Bool) :
    ‖WithLp.toLp 2 (v, WithLp.toLp 2
      (if left then ((Real.sqrt (b ^ 2 - ‖v‖ ^ 2) : ℂ), 0)
       else (0, (Real.sqrt (b ^ 2 - ‖v‖ ^ 2) : ℂ))))‖ = b := by
  have hb₀ : 0 ≤ b := (norm_nonneg v).trans hb
  have hsq : 0 ≤ b ^ 2 - ‖v‖ ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hb _)
  apply (sq_eq_sq₀ (norm_nonneg _) hb₀).mp
  cases left <;>
    simp [WithLp.prod_norm_sq_eq_of_L2, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hsq]

private theorem filledGram_inner {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : H) (a b : ℂ) :
    ⟪WithLp.toLp 2 (u, WithLp.toLp 2 (a, (0 : ℂ))),
      WithLp.toLp 2 (v, WithLp.toLp 2 ((0 : ℂ), b))⟫_ℂ = ⟪u, v⟫_ℂ := by
  simp only [WithLp.prod_inner_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    inner_zero_right, inner_zero_left, add_zero]

/-- Any primitive shell control can realize the same pairing with both
vector norms equal to their prescribed bounds. Orthogonal extra
coordinates fill the two squared norms independently. On the lattice
this gives a displacement radius of two for plain rows. -/
theorem plainGram_exists_with_displacement {p : Fin 2 → ℝ × ℝ}
    {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) :
    ∃ T : JetKernelTreeShellControl g κ s c₁ cΓ, T.HasDisplacementBound 2 := by
  letI shellNormedGroup := S.normedGroup
  letI shellInnerSpace := S.innerSpace
  let H := WithLp 2 (S.gramSpace × WithLp 2 (ℂ × ℂ))
  let B (l : JetLeg) := Real.sqrt (cΓ * s) * s ^ l.2.order
  let A (l : JetLeg × (ℤ × ℤ)) : H := WithLp.toLp 2
    (S.left l, WithLp.toLp 2 ((Real.sqrt (B l.1 ^ 2 - ‖S.left l‖ ^ 2) : ℂ), 0))
  let A' (l : JetLeg × (ℤ × ℤ)) : H := WithLp.toLp 2
    (S.right l, WithLp.toLp 2 (0, (Real.sqrt (B l.1 ^ 2 - ‖S.right l‖ ^ 2) : ℂ)))
  have hn l : ‖A l‖ = B l.1 := norm_filledGramVector _ _ (S.left_bound l) true
  have hn' l : ‖A' l‖ = B l.1 := norm_filledGramVector _ _ (S.right_bound l) false
  let T : JetKernelTreeShellControl g κ s c₁ cΓ :=
    { gramSpace := H
      left := A
      right := A'
      kappa_nonneg := S.kappa_nonneg
      scale_pos := S.scale_pos
      line_pos := S.line_pos
      gram_pos := S.gram_pos
      gram := fun l m => (S.gram l m).trans (filledGram_inner _ _ _ _).symm
      left_bound := fun l => (hn l).le
      right_bound := fun l => (hn' l).le
      line_summable := S.line_summable
      line_bound := S.line_bound }
  have hmove (F : JetLeg × (ℤ × ℤ) → H) (hF : ∀ l, ‖F l‖ = B l.1)
      (l : JetLeg) (x y : ℤ × ℤ) :
      ‖F (l, x) - F (l, y)‖ ≤ 2 * ‖jetShellSite x - jetShellSite y‖ * ‖F (l, y)‖ := by
    by_cases hxy : x = y
    · simp [hxy]
    calc
      _ ≤ ‖F (l, x)‖ + ‖F (l, y)‖ := norm_sub_le _ _
      _ = 2 * ‖F (l, y)‖ := by rw [hF (l, x), hF (l, y), two_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by norm_num) (one_le_latticeDisplacement hxy)) (norm_nonneg _)
  exact ⟨T, hmove A hn, hmove A' hn'⟩

end TiltedIsing.Impl.RG.Packet3
