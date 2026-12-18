-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedColorTransport
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedQuadraticTransport
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedReceiveTransport
import all TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingPretrim
import Mathlib.Tactic

/-! # Terminal readouts of transported Taylor symbols -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG Filter
open scoped Topology BigOperators

/-- The ordinary conserving symbol comparison gives the required
quadratic germ on the common sampling plateau. -/
theorem FoldedTaylorChildTransport.quadratic_germ
    {D : AdaptedInfraredCutoffData} {E : InfraredShellData} {j : ℕ}
    {K : JetKernel chartCellFermi} {U : JetKernel D.shell.p}
    (h : FoldedTaylorChildTransport D E j K U) (w : Fin 2) :
    ∀ᶠ q in 𝓝 (0 : Momentum),
      K.symbol 1 (jetQuadraticLabels w) (fun _ => q) =
        foldedTaylorSymbolFactor D (jetQuadraticLabels w) (fun _ => q) *
          U.symbol 1 (jetQuadraticLabels w) (fun _ => foldedCellToPhysicalMomentum D q) := by
  have hc : Continuous momentumNorm := by fun_prop [momentumNorm]
  have hg := hc.continuousAt.eventually_lt
    (g := fun _ : Momentum => chartCellSamplingRadius E j) continuousAt_const
    (by simpa [momentumNorm] using chartCellSamplingRadius_pos E j : momentumNorm 0 < _)
  filter_upwards [hg] with q hq
  exact h 1 _ _ (jetPhysicalCarrier_quadratic w q hq.le)
    (x110Quadratic_balance chartCellFermi w q) (x110Quadratic_charge w)

/-- The terminal scalar and quartic are those of the same transported
raw output. The quartic is expressed per site by dividing by two in
cell coordinates and by the determinant on the physical side. -/
theorem FoldedTaylorChildTransport.rawReadouts_of_diracGerm
    {D : AdaptedInfraredCutoffData} {E : InfraredShellData} {j : ℕ}
    {K : JetKernel chartCellFermi} {U : JetKernel D.shell.p}
    (h : FoldedTaylorChildTransport D E j K U) (s t : ℝ) (c : ℂ)
    (hzero : U.symbol 1 (jetQuadraticLabels 0) 0 = 0)
    (hDirac : HasFDerivAt (fun q : Momentum => U.symbol 1 (jetQuadraticLabels 0) (fun _ => q))
      (c • D.shell.differential 0) 0) :
    let Δ := |D.A.toLinearEquiv.toLinearMap.det|
    ((K.localReadout s).slope 0 0 + (K.localReadout s).slope 0 1) / (2 * Complex.I) =
        (U.localReadout t).slope 0 0 / linearDispersion D.shell 0 (jetMomentumBasis 0) ∧
      (K.localReadout s).quartic / 2 = (U.localReadout t).quartic / (Δ : ℂ) := by
  intro Δ
  refine ⟨foldedTaylorScalarReadout_eq_of_diracGerm D K U s t c hzero hDirac (h.quadratic_germ 0), ?_⟩
  have hzero₄ : ∑ i, infraredPhysicalMomenta chartCellFermi id (0 : Fin 4 → Momentum) i = 0 := by
    rw [jetPhysicalMomentum_sum]
    change jetWordMomentum chartCellFermi jetQuarticWord + jetQuasiMomentum id 0 = 0
    rw [jetQuarticWord_momentum]
    simp [jetQuasiMomentum]
  have hcharge : ∑ i : Fin 4, referenceFlavorCharge (id i) = 0 := by
    ext f
    fin_cases f <;> decide
  have horigin := h 3 id 0
    (jetPhysicalCarrier_quartic_zero chartCellFermi _ (chartCellSamplingRadius_pos E j).le) hzero₄ hcharge
  have hq := foldedTaylorQuartic_readout_eq_of_origin D K U s t
    (by simpa only [foldedTaylorSymbolFactor, Function.comp_def, Pi.zero_def, map_zero, id_eq] using horigin)
  rw [hq, mul_comm 2, mul_div_cancel_right₀ _ (by norm_num : (2 : ℂ) ≠ 0)]

end TiltedIsing.Impl.Reference.GMT17Printed
