-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRatioLimit
import Mathlib.Tactic

/-! # Planar limits of reference jet determinants -/

public section

open scoped InnerProductSpace
open Filter Topology

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

/-- Entrywise convergence of a finite matrix implies convergence of its determinant. -/
theorem tendsto_taylorDet_of_entries {n : ℕ} {F : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {A : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ i j, Tendsto (fun L => F L i j) atTop (𝓝 (A i j))) :
    Tendsto (fun L => (F L).det) atTop (𝓝 A.det) := by
  simp only [Matrix.det_apply']
  apply tendsto_finsetSum
  intro σ _
  apply Tendsto.const_mul
  exact tendsto_finsetProd _ fun i _ => h _ _

/-- A complete jet determinant has its planar limit if each lift position
and the scalar ratio converge. Both determinant matrices use the same
chirality and derivative labels. -/
theorem tendsto_taylorLift_det_of_ratio_tendsto (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0)
    {n : ℕ} (w w' : Fin n → ℤˣ) (o o' : Fin n → TaylorJetOrder)
    {x y : ℝ → Fin n → ℝ × ℝ} {x₀ y₀ : Fin n → ℝ × ℝ}
    (hx : ∀ i, Tendsto (fun L => x L i) atTop (𝓝 (x₀ i)))
    (hy : ∀ j, Tendsto (fun L => y L j) atTop (𝓝 (y₀ j)))
    {z : ℝ → ℂ} {z₀ : ℂ} (hz : Tendsto z atTop (𝓝 z₀))
    (hzdisc : ∀ᶠ L in atTop, ‖z L‖ ≤ 1/2) (hz₀ : ‖z₀‖ ≤ 1/2) :
    Tendsto (fun L => (Matrix.of fun i j : Fin n => if w i = w' j then
      torusProbeKernel c0 L (P.taylorShellSymbol c0 (z L) (w i) (o i) (o' j)) (y L j - x L i)
      else 0).det) atTop
      (𝓝 (Matrix.of fun i j : Fin n => if w i = w' j then
        shellInverseFourierInterpolation (P.taylorShellSymbol c0 z₀ (w i) (o i) (o' j)) (y₀ j - x₀ i)
        else 0).det) := by
  classical
  apply tendsto_taylorDet_of_entries
  intro i j
  by_cases hw : w i = w' j
  · simpa only [Matrix.of_apply, hw, ite_true] using
      P.tendsto_torusTaylorShell_of_ratio_tendsto c0 hc hz hzdisc hz₀ (w i) (o i) (o' j)
        ((hy j).sub (hx i))
  · simp [hw]

end TiltedIsing.Impl.Reference.GMT20Parameters
