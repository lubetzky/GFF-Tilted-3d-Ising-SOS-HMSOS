-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralLocalSobolevLine
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # The rectangular local Sobolev estimate -/

public section

open MeasureTheory Set

namespace TiltedIsing.Impl.RG

/-- Applying the interval estimate along both axes bounds a point on a
rectangle by the squared Hilbert energy of the field, its first derivatives,
and its mixed derivative. Only the two side lengths enter the bound. -/
theorem referenceLatticeChiralLocalSobolevBox_sq_le
    (f fx fy fxy : ℝ × ℝ → ℝ)
    (hf : Continuous f) (hfx : Continuous fx) (hfy : Continuous fy) (hfxy : Continuous fxy)
    (h₁ : ∀ x y, HasDerivAt (fun s => f (s, y)) (fx (x, y)) x)
    (h₂ : ∀ x y, HasDerivAt (fun s => f (x, s)) (fy (x, y)) y)
    (h₁₂ : ∀ x y, HasDerivAt (fun s => fx (x, s)) (fxy (x, y)) y)
    (a b c d x y : ℝ) (hab : 1 / 2 ≤ b - a) (hcd : 1 / 2 ≤ d - c)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc c d) :
    f (x, y) ^ 2 ≤ 9 * ∫ z in (Icc a b ×ˢ Icc c d),
      (f z ^ 2 + fy z ^ 2 + (fx z ^ 2 + fxy z ^ 2)) := by
  let X := Icc a b
  let Y := Icc c d
  let μ := (volume : Measure ℝ).restrict X
  let ν := (volume : Measure ℝ).restrict Y
  let G := fun z => f z ^ 2 + fy z ^ 2
  let H := fun z => fx z ^ 2 + fxy z ^ 2
  let W := fun z => G z + H z
  have hG : Continuous G := (hf.pow 2).add (hfy.pow 2)
  have hH : Continuous H := (hfx.pow 2).add (hfxy.pow 2)
  have hW : Continuous W := hG.add hH
  have hcomp : IsCompact (X ×ˢ Y) := isCompact_Icc.prod isCompact_Icc
  have hμν : μ.prod ν = (volume : Measure (ℝ × ℝ)).restrict (X ×ˢ Y) := by
    change ((volume : Measure ℝ).restrict X).prod ((volume : Measure ℝ).restrict Y) = _
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  have hWI : Integrable W (μ.prod ν) := by
    rw [hμν]
    exact hW.continuousOn.integrableOn_compact hcomp
  have hI (s : ℝ) : Integrable (fun v => G (s, v)) ν :=
    (hG.comp (by fun_prop : Continuous fun v => (s, v))).continuousOn.integrableOn_compact isCompact_Icc
  have hJ (s : ℝ) : Integrable (fun v => H (s, v)) ν :=
    (hH.comp (by fun_prop : Continuous fun v => (s, v))).continuousOn.integrableOn_compact isCompact_Icc
  have hpoint (s : ℝ) : f (s, y) ^ 2 + fx (s, y) ^ 2 ≤ 3 * ∫ v, W (s, v) ∂ν := by
    have h := referenceLatticeChiralLocalSobolevLine_sq_le (fun v => f (s, v)) (fun v => fy (s, v))
      (h₂ s) (hfy.comp (by fun_prop)) c d y hcd hy
    have h' := referenceLatticeChiralLocalSobolevLine_sq_le (fun v => fx (s, v)) (fun v => fxy (s, v))
      (h₁₂ s) (hfxy.comp (by fun_prop)) c d y hcd hy
    change _ ≤ 3 * ∫ v, G (s, v) ∂ν at h
    change _ ≤ 3 * ∫ v, H (s, v) ∂ν at h'
    change _ ≤ 3 * ∫ v, G (s, v) + H (s, v) ∂ν
    rw [integral_add (hI s) (hJ s)]
    linarith
  have hslice : Integrable (fun s => f (s, y) ^ 2 + fx (s, y) ^ 2) μ :=
    (((hf.pow 2).add (hfx.pow 2)).comp
      (by fun_prop : Continuous fun s => (s, y))).continuousOn.integrableOn_compact isCompact_Icc
  have hmono := integral_mono hslice (hWI.integral_prod_left.const_mul 3) hpoint
  rw [integral_const_mul, ← integral_prod W hWI, hμν] at hmono
  have hl := referenceLatticeChiralLocalSobolevLine_sq_le (fun s => f (s, y)) (fun s => fx (s, y))
    (fun s => h₁ s y) (hfx.comp (by fun_prop)) a b x hab hx
  exact hl.trans (by linarith)

end TiltedIsing.Impl.RG
