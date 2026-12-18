-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralLocalSobolevBox
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-! # The box energy bound for complex multiplication fields -/

public section

open MeasureTheory Set

namespace TiltedIsing.Impl.RG

/-- The scalar box estimate extends to the complex fields in the chiral
determinant by adding the estimates for the two real coordinate functions. -/
theorem referenceLatticeChiralLocalSobolevBox_norm_sq_le
    (f fx fy fxy : ℝ × ℝ → ℂ)
    (hf : Continuous f) (hfx : Continuous fx) (hfy : Continuous fy) (hfxy : Continuous fxy)
    (h₁ : ∀ x y, HasDerivAt (fun s => f (s, y)) (fx (x, y)) x)
    (h₂ : ∀ x y, HasDerivAt (fun s => f (x, s)) (fy (x, y)) y)
    (h₁₂ : ∀ x y, HasDerivAt (fun s => fx (x, s)) (fxy (x, y)) y)
    (a b c d x y : ℝ) (hab : 1 / 2 ≤ b - a) (hcd : 1 / 2 ≤ d - c)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc c d) :
    ‖f (x, y)‖ ^ 2 ≤ 9 * ∫ z in (Icc a b ×ˢ Icc c d),
      (‖f z‖ ^ 2 + ‖fy z‖ ^ 2 + (‖fx z‖ ^ 2 + ‖fxy z‖ ^ 2)) := by
  let D := Icc a b ×ˢ Icc c d
  let E := fun (L : ℂ →L[ℝ] ℝ) z =>
    L (f z) ^ 2 + L (fy z) ^ 2 + (L (fx z) ^ 2 + L (fxy z) ^ 2)
  have hE (L : ℂ →L[ℝ] ℝ) : Continuous (E L) :=
    ((L.continuous.comp hf).pow 2 |>.add ((L.continuous.comp hfy).pow 2)).add
      (((L.continuous.comp hfx).pow 2).add ((L.continuous.comp hfxy).pow 2))
  have hs (L : ℂ →L[ℝ] ℝ) :
      L (f (x, y)) ^ 2 ≤ 9 * ∫ z in D, E L z :=
    referenceLatticeChiralLocalSobolevBox_sq_le (L ∘ f) (L ∘ fx) (L ∘ fy) (L ∘ fxy)
      (L.continuous.comp hf) (L.continuous.comp hfx) (L.continuous.comp hfy)
      (L.continuous.comp hfxy)
      (fun u v => L.hasFDerivAt.comp_hasDerivAt u (h₁ u v))
      (fun u v => L.hasFDerivAt.comp_hasDerivAt v (h₂ u v))
      (fun u v => L.hasFDerivAt.comp_hasDerivAt v (h₁₂ u v))
      a b c d x y hab hcd hx hy
  have hI (L : ℂ →L[ℝ] ℝ) : IntegrableOn (E L) D :=
    (hE L).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h := add_le_add (hs Complex.reCLM) (hs Complex.imCLM)
  change (f (x, y)).re ^ 2 + (f (x, y)).im ^ 2 ≤ _ at h
  rw [← mul_add, ← integral_add (hI Complex.reCLM) (hI Complex.imCLM)] at h
  simp only [Complex.sq_norm, Complex.normSq_apply, ← pow_two] at ⊢
  refine h.trans_eq ?_
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  change E Complex.reCLM z + E Complex.imCLM z = _
  simp only [Complex.sq_norm, Complex.normSq_apply, E, Complex.reCLM_apply, Complex.imCLM_apply]
  ring

end TiltedIsing.Impl.RG
