-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeGraphReadout
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeBoundary
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderReadoutLimit

/-! # Boundary-pinned tests of the actual signed mode graphs

In the local readout of a fixed shell shape, the retained exterior
word depends on its boundary modes. Summing over the fibres of these
modes separates the readout from the signed shell convolution.
See GMT20 Appendix B (arXiv:1904.07526).
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

private theorem modeLabel_genBlack_genSite {d : ℕ} (g : Fin (2*d)) :
    modeLabel (genBlack g) (genSite g) = g := by
  have hg := g.isLt
  apply Fin.ext
  by_cases h : g.val < d
  · simp [modeLabel, genBlack, genSite, h]
  · simp [modeLabel, genBlack, genSite, h]
    omega

/-- For any ordered signed expansion on the reference modes, group
each local test by the retained label before applying the test. -/
theorem finiteLocalValues_modeExpansion_eq_boundaryReadout
    (c0 L : ℝ) (G : OrderedModeExpansion (irDim c0)) (i : LocalValuesComponent) :
    i.get (finiteLocalValues c0 L (embedSplitModes (irDim c0 L) (G.eval L))) =
      ∑ a : G.Shape, ∑ p : Fin (G.valence a) → Fin (irDim c0 L),
        G.boundaryWeight L a p *
          i.get (finiteLocalValues c0 L (embedSplitModes (irDim c0 L)
            (ExteriorAlgebra.ιMulti ℂ (G.valence a)
              (fun j => Pi.single (modeLabel (G.colour a j) (p j)) 1)))) := by
  classical
  simp only [← finiteComponentLinear_apply, OrderedModeExpansion.eval, map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  let p (m : G.Assignment L a) (j : Fin (G.valence a)) := genSite (G.label L a m j)
  let B (q : Fin (G.valence a) → Fin (irDim c0 L)) :=
    i.get (finiteLocalValues c0 L (embedSplitModes (irDim c0 L)
      (ExteriorAlgebra.ιMulti ℂ (G.valence a)
        (fun j => Pi.single (modeLabel (G.colour a j) (q j)) 1))))
  let e : G.Assignment L a ≃
      Σ q : Fin (G.valence a) → Fin (irDim c0 L),
        {m : G.Assignment L a // ∀ j, p m j = q j} :=
    (Equiv.sigmaFiberEquiv p).symm.trans (Equiv.sigmaCongrRight (fun q =>
      { toFun := fun m => ⟨m.val, congrFun m.property⟩
        invFun := fun m => ⟨m.val, funext m.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }))
  have hv (m : G.Assignment L a) (j : Fin (G.valence a)) :
      modeLabel (G.colour a j) (p m j) = G.label L a m j := by
    rw [← G.label_colour L a m j]
    exact modeLabel_genBlack_genSite _
  conv_rhs => simp only [OrderedModeExpansion.boundaryWeight, Finset.sum_mul, ← Fintype.sum_sigma']
  apply Fintype.sum_equiv e
  intro m
  simp only [finiteComponentLinear_apply]
  change _ = G.weight L a m * B (p m)
  congr 1
  simp only [B, hv]

/-- Apply the actual four-corner readout to the boundary modes of
each signed graph. For a fixed boundary the scalar weight is the
one to which the diagonal shell convolution applies. -/
theorem finiteLocalValues_taylorUnaveragedModeShellOrder_eq_boundaryReadout
    (P : GMT20Parameters) (c0 t : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    (z : ℝ → ℕ → ℂ) (r : ℝ → ℕ → ℕ → LocalValues) (k n : ℕ)
    (i : LocalValuesComponent) (hsize : (2*Real.pi/c0)*(2 : ℝ)^k ≤ L) :
    let G := P.taylorModeShellExpansion c0 t z r k n
    i.get (finiteLocalValues c0 L (P.taylorUnaveragedModeShellOrder c0 t L (z L) (r L) k n)) =
      ∑ a : G.Shape, ∑ p : Fin (G.valence a) → Fin (irDim c0 L),
        G.boundaryWeight L a p *
          i.get (finiteLocalValues c0 L (embedSplitModes (irDim c0 L)
            (ExteriorAlgebra.ιMulti ℂ (G.valence a)
              (fun j => Pi.single (modeLabel (G.colour a j) (p j)) 1)))) := by
  intro G
  rw [P.finiteLocalValues_taylorUnaveragedModeShellOrder_eq_unprojected c0 t hc hL (z L) (r L) k n hsize]
  simp_rw [← P.eval_taylorModeInputExpansion c0 t L z r k]
  rw [← OrderedModeExpansion.eval_shell (P.taylorModeInputExpansion c0 t z r k)
    (fun L => P.shellCovariance c0 L k (z L k)) (n+1) L]
  exact finiteLocalValues_modeExpansion_eq_boundaryReadout c0 L G i

end TiltedIsing.Impl.Reference.GMT20Parameters
