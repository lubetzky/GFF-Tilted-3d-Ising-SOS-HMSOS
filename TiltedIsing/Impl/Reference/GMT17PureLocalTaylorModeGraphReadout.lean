-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeGraphHistory
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeProjection
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderReadoutLimit
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase

/-! # Exact local and vacuum tests on the signed shell shapes

The four-corner linear functionals are applied to each retained word
of the fixed-order expansion. The scalar part selects only the
zero-valence shapes. The local identity uses the unprojected
representation of the same mode shell on the dyadic window.
See GMT20 Appendix B (arXiv:1904.07526).
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- The signed total-order graph family for the unprojected shell. -/
@[expose] noncomputable def taylorModeShellExpansion (P : GMT20Parameters)
    (c0 t : ℝ) (z : ℝ → ℕ → ℂ) (r : ℝ → ℕ → ℕ → LocalValues) (k n : ℕ) :
    OrderedModeExpansion (irDim c0) :=
  OrderedModeExpansion.shell (P.taylorModeInputExpansion c0 t z r k)
    (fun L => P.shellCovariance c0 L k (z L k)) (n+1)

/-- The actual unaveraged shell tests are the finite sum of the
corresponding signed graph readouts. Each graph shape is fixed
before the finite-volume momentum labels are summed. -/
theorem finiteLocalValues_taylorUnaveragedModeShellOrder_eq_modeShapeReadout
    (P : GMT20Parameters) (c0 t : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    (z : ℝ → ℕ → ℂ) (r : ℝ → ℕ → ℕ → LocalValues) (k n : ℕ)
    (i : LocalValuesComponent) (hsize : (2*Real.pi/c0)*(2 : ℝ)^k ≤ L) :
    let G := P.taylorModeShellExpansion c0 t z r k n
    i.get (finiteLocalValues c0 L (P.taylorUnaveragedModeShellOrder c0 t L (z L) (r L) k n)) =
      ∑ a : G.Shape, ∑ m : G.Assignment L a,
        G.weight L a m * i.get (finiteLocalValues c0 L (embedSplitModes (irDim c0 L)
          (ExteriorAlgebra.ιMulti ℂ (G.valence a) (fun j => Pi.single (G.label L a m j) 1)))) := by
  intro G
  rw [P.finiteLocalValues_taylorUnaveragedModeShellOrder_eq_unprojected c0 t hc hL (z L) (r L) k n hsize]
  simp_rw [← P.eval_taylorModeInputExpansion c0 t L z r k]
  rw [← OrderedModeExpansion.eval_shell (P.taylorModeInputExpansion c0 t z r k)
    (fun L => P.shellCovariance c0 L k (z L k)) (n+1) L]
  change i.get (finiteLocalValues c0 L (embedSplitModes (irDim c0 L) (G.eval L))) = _
  simp only [← finiteComponentLinear_apply, OrderedModeExpansion.eval, map_sum, map_smul, smul_eq_mul]

/-- In the unprojected shell expansion, only graph shapes with no
retained slots contribute to the vacuum coefficient. -/
theorem scalarPart_embedModeShellExpansion_eq_sum_vacuum
    (P : GMT20Parameters) (c0 t L : ℝ)
    (z : ℝ → ℕ → ℂ) (r : ℝ → ℕ → ℕ → LocalValues) (k n : ℕ) :
    let G := P.taylorModeShellExpansion c0 t z r k n
    scalarPart (embedSplitModes (irDim c0 L) (G.eval L)) =
      ∑ a : G.Shape, if G.valence a = 0 then ∑ m : G.Assignment L a, G.weight L a m else 0 := by
  classical
  intro G
  simp only [OrderedModeExpansion.eval, map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  let d := G.valence a
  have hscalar {vlen : ℕ} (v : Fin vlen → GeneratorSpace (irDim c0 L)) :
      scalarPart (embedSplitModes (irDim c0 L) (ExteriorAlgebra.ιMulti ℂ vlen v)) =
        if vlen = 0 then 1 else 0 := by
    by_cases hd : vlen = 0
    · rw [ite_eq_left hd]
      subst vlen
      rw [ExteriorAlgebra.ιMulti_zero_apply, map_one, scalarPart_one]
    · rw [ite_eq_right hd]
      simp only [embedSplitModes, AlgHom.comp_apply, scalarPart_phiEmbed,
        ExteriorAlgebra.map_apply_ιMulti, algebraMapInv_eq_coord_empty]
      exact coord_ιMulti_eq_zero_of_card_ne _ (U := ∅) (by simpa using Ne.symm hd)
  change (∑ m, G.weight L a m * scalarPart (embedSplitModes (irDim c0 L)
    (ExteriorAlgebra.ιMulti ℂ d (fun j => Pi.single (G.label L a m j) 1)))) = _
  simp only [hscalar]
  change (∑ m, G.weight L a m * (if d = 0 then 1 else 0)) =
    if d = 0 then ∑ m, G.weight L a m else 0
  split_ifs <;> simp only [mul_one, mul_zero, Finset.sum_const_zero]

end TiltedIsing.Impl.Reference.GMT20Parameters
