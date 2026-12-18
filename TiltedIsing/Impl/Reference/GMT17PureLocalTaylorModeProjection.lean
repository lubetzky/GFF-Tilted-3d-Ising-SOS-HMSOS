-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeLoopConstruction
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderModeTransport
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRestart
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRetainedReadout

/-! # Removing intermediate mode masks from the shell tests

The shell covariance already vanishes off its mode mask. Tests on
retained external momenta therefore do not see earlier projections.
The unprojected recurrence leaves only the smooth shell multipliers
in the eventual momentum graph integrands.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

private theorem projectPureLocalModes_embedSplitModes
    {m : ℕ} (S : Finset (Fin m)) (X : Algebra m) :
    projectPureLocalModes S (embedSplitModes m X) = embedSplitModes m (restrictSiteModes S X) := by
  have h : ExteriorAlgebra.map (splitModeGen m) (embedSplitModes m X) = X := by
    simp only [embedSplitModes, phiEmbed, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
      splitModeGen_embedSplitModes, ExteriorAlgebra.map_id, AlgHom.id_apply]
  simp only [projectPureLocalModes, AlgHom.comp_apply, h]

private theorem projectModeLogTotalOrder_congr
    {m : ℕ} (S : Finset (Fin m)) (g : Fin m → ℂ) (hg : ∀ a ∉ S, g a = 0)
    (V W : ℕ → Alg m) (n : ℕ) (h : ∀ q, projectPureLocalModes S (V q) = projectPureLocalModes S (W q)) :
    let F R := embedSplitModes m (siteLogTotalOrder (Matrix.diagonal g)
      (fun q => ExteriorAlgebra.map (splitModeGen m) (R q)) n)
    projectPureLocalModes S (F V) = projectPureLocalModes S (F W) := by
  intro F
  have hh q : restrictSiteModes S (ExteriorAlgebra.map (splitModeGen m) (V q)) =
      restrictSiteModes S (ExteriorAlgebra.map (splitModeGen m) (W q)) :=
    embedSplitModes_injective m (h q)
  simp only [F,projectPureLocalModes_embedSplitModes]
  exact congrArg (embedSplitModes m) (restrictSiteModes_siteLogTotalOrder_congr S g hg hh n)

/-- The fixed-order mode history with the same local subtractions and
no intermediate hard external-momentum masks. -/
@[expose] noncomputable def taylorUnprojectedModeHistory (P : GMT20Parameters)
    (c0 t L : ℝ) (z : ℕ → ℂ) (r : ℕ → ℕ → LocalValues) : ℕ → ℕ → Alg (irDim c0 L)
  | 0 => fun _ => 0
  | k+1 => fun n =>
    let V q := rescaleEven (1+z k)⁻¹ (P.taylorUnprojectedModeHistory c0 t L z r k q) +
      if q = 0 then (t : ℂ) • localQuartic c0 L else 0
    let X := embedSplitModes (irDim c0 L) (siteLogTotalOrder (Matrix.diagonal (P.shellCovariance c0 L k (z k)))
      (fun q => ExteriorAlgebra.map (splitModeGen (irDim c0 L)) (V q)) (n+1))
    X - algebraMap ℂ _ (scalarPart X) - localValuesPolynomial c0 L (r k n)

private theorem projectModeShell_of_history (P : GMT20Parameters)
    (c0 t L : ℝ) (hc : 0 < c0) (z : ℕ → ℂ) (k n : ℕ)
    (H K : ℕ → Alg (irDim c0 L)) (h : ∀ q, H q = projectPureLocalModes (lowShellModes c0 L k) (K q)) :
    let S := lowShellModes c0 L k
    let M (U : ℕ → Alg (irDim c0 L)) := embedSplitModes (irDim c0 L)
      (siteLogTotalOrder (Matrix.diagonal (P.shellCovariance c0 L k (z k))) (fun q =>
        ExteriorAlgebra.map (splitModeGen (irDim c0 L))
          (rescaleEven (1+z k)⁻¹ (U q) + if q = 0 then (t : ℂ) • localQuartic c0 L else 0)) (n+1))
    projectPureLocalModes S (M H) = projectPureLocalModes S (M K) := by
  intro S M
  apply projectModeLogTotalOrder_congr S _
    (P.shellCovariance_eq_zero_off_lowShellModes c0 hc L k (z k))
  intro q
  simp only [map_add,projectPureLocalModes_rescaleEven,h]
  rw [projectPureLocalModes_projectPureLocalModes_of_subset Set.Subset.rfl]

/-- Restoring the last external-mode projection recovers every signed
order of the retained mode recurrence. -/
theorem taylorModeHistoryOrder_eq_projectUnprojected
    (P : GMT20Parameters) (c0 t L : ℝ) (hc : 0 < c0) {N : ℕ} (hN : 0 < N)
    (z : ℕ → ℂ) (r : ℕ → ℕ → LocalValues) (k n : ℕ) :
    P.taylorModeHistoryOrder c0 t L N z r k n =
      projectPureLocalModes (lowShellModes c0 L k) (P.taylorUnprojectedModeHistory c0 t L z r k n) := by
  induction k generalizing n with
  | zero =>
    simp only [taylorModeHistoryOrder,taylorUnprojectedModeHistory,map_zero]
  | succ k ih =>
    let S := lowShellModes c0 L k
    let T := lowShellModes c0 L (k+1)
    let M (U : ℕ → Alg (irDim c0 L)) := embedSplitModes (irDim c0 L)
      (siteLogTotalOrder (Matrix.diagonal (P.shellCovariance c0 L k (z k))) (fun q =>
        ExteriorAlgebra.map (splitModeGen (irDim c0 L))
          (rescaleEven (1+z k)⁻¹ (U q) + if q = 0 then (t : ℂ) • localQuartic c0 L else 0)) (n+1))
    let Y := M (P.taylorModeHistoryOrder c0 t L N z r k)
    let Z := M (P.taylorUnprojectedModeHistory c0 t L z r k)
    have hS : projectPureLocalModes S Y = projectPureLocalModes S Z :=
      P.projectModeShell_of_history c0 t L hc z k n _ _ ih
    have hs := congrArg scalarPart hS
    simp only [scalarPart_projectPureLocalModes] at hs
    have hT := congrArg (projectPureLocalModes T) hS
    simp only [T,S,projectPureLocalModes_projectPureLocalModes_of_subset
      (lowShellModes_succ_subset c0 hc L k)] at hT
    rw [P.taylorModeHistoryOrder_succ_unaveraged c0 t L hN z r k n]
    change projectPureLocalModes T (Y - algebraMap ℂ _ (scalarPart Y) - localValuesPolynomial c0 L (r k n)) =
      projectPureLocalModes T (Z - algebraMap ℂ _ (scalarPart Z) - localValuesPolynomial c0 L (r k n))
    simp only [map_sub,hs,hT,T]

/-- The four-corner readouts agree with the mode operation applied to
the fully unprojected history. Each hard mask is thereby eliminated
from the shell graph whose limit must be taken. -/
theorem finiteLocalValues_taylorUnaveragedModeShellOrder_eq_unprojected
    (P : GMT20Parameters) (c0 t : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    (z : ℕ → ℂ) (r : ℕ → ℕ → LocalValues) (k n : ℕ)
    (hsize : (2*Real.pi/c0)*(2 : ℝ)^k ≤ L) :
    let W q := ExteriorAlgebra.map (splitModeGen (irDim c0 L))
      (rescaleEven (1+z k)⁻¹ (P.taylorUnprojectedModeHistory c0 t L z r k q) +
        if q = 0 then (t : ℂ) • localQuartic c0 L else 0)
    finiteLocalValues c0 L (P.taylorUnaveragedModeShellOrder c0 t L z r k n) =
      finiteLocalValues c0 L (embedSplitModes (irDim c0 L)
        (siteLogTotalOrder (Matrix.diagonal (P.shellCovariance c0 L k (z k))) W (n+1))) := by
  intro W
  have h := P.projectModeShell_of_history c0 t L hc z k n _ _
    (P.taylorModeHistoryOrder_eq_projectUnprojected c0 t L hc Nat.one_pos z r k)
  have he := congrArg (finiteLocalValues c0 L) h
  simp only [finiteLocalValues_projectPureLocalModes c0 _ _
    (minimalModes_mem_lowShellModes_of_dyadic_size c0 hc hL k hsize)] at he
  exact he

end TiltedIsing.Impl.Reference.GMT20Parameters
