-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeWickAnchors
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorShortLiftBound
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDeterminantLimit

/-! # Pointwise limit of a complete lifted BBF product

At fixed tree and interpolation parameter, converging positions and
normalization ratios give convergence of every propagator and every
interpolated matrix entry. The full tree product keeps the interpolation
matrix and all its derivative labels. This is the pointwise limit needed
before rooted summation, GMT20 Appendix B.
-/

public section

open Filter Topology

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

/-- The complete short-lift product converges along any sequence of
positions and ratios in the common small disc. -/
theorem tendsto_taylorTreeDet_of_ratio_tendsto (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0)
    {ι : Type*} [Fintype ι] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℂ) (x₀ y₀ : Fin n → TaylorLiftSite)
    {x y : ℝ → Fin n → ℝ × ℝ}
    (hx : ∀ i, Tendsto (fun L => x L i) atTop (𝓝 (x₀ i).position))
    (hy : ∀ j, Tendsto (fun L => y L j) atTop (𝓝 (y₀ j).position))
    {z : ℝ → ℂ} {z₀ : ℂ} (hz : Tendsto z atTop (𝓝 z₀))
    (hzdisc : ∀ᶠ L in atTop, ‖z L‖ ≤ 1/2) (hz₀ : ‖z₀‖ ≤ 1/2)
    (w : ι → ℤˣ) (o o' : ι → TaylorJetOrder)
    {d : ℝ → ι → ℝ × ℝ} {d₀ : ι → ℝ × ℝ}
    (hd : ∀ i, Tendsto (fun L => d L i) atTop (𝓝 (d₀ i))) :
    Tendsto (fun L =>
      (taylorLiftMatrix P c0 (z L) B (fun i => { x₀ i with position := x L i })
        (fun j => { y₀ j with position := y L j }) (torusProbeKernel c0 L)).det *
          ∏ i, torusProbeKernel c0 L (P.taylorShellSymbol c0 (z L) (w i) (o i) (o' i)) (d L i))
      atTop (𝓝 ((taylorLiftMatrix P c0 z₀ B x₀ y₀ shellInverseFourierInterpolation).det *
        ∏ i, shellInverseFourierInterpolation (P.taylorShellSymbol c0 z₀ (w i) (o i) (o' i)) (d₀ i))) := by
  apply Tendsto.mul
  · apply tendsto_taylorDet_of_entries
    intro i j
    by_cases h : (x₀ i).chirality = (y₀ j).chirality
    · have ht := P.tendsto_torusTaylorShell_of_ratio_tendsto c0 hc hz hzdisc hz₀
        (x₀ i).chirality (x₀ i).order (y₀ j).order ((hy j).sub (hx i))
      simpa only [taylorLiftMatrix, Matrix.of_apply, h, ite_true] using
        ht.const_mul (((((taylorLiftGramBound P c0)^2)⁻¹ : ℝ) : ℂ) * B i j)
    · simp only [taylorLiftMatrix, Matrix.of_apply, h, ite_false, mul_zero]
      exact tendsto_const_nhds
  · exact tendsto_finsetProd _ (fun i _ =>
      P.tendsto_torusTaylorShell_of_ratio_tendsto c0 hc hz hzdisc hz₀ (w i) (o i) (o' i) (hd i))

end TiltedIsing.Impl.Reference.GMT20Parameters
