-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBranchSum
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingOutputFibre
import TiltedIsing.Impl.Reference.GMT17NativeChartInnerSupport
import TiltedIsing.Impl.Reference.GMT17NativeChartShellMultiplier
import TiltedIsing.Impl.RG.JetKernelOneStepWickCanonicalDatum
import Mathlib.Tactic

/-! # Substitution of prepared child classes at a native branching shell -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal ContDiff

private theorem positiveShell_datum_lowForm_congr {j k : ℕ}
    (D : InfraredShellData) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1)
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair h) Q.κ Q.s c₁ cΓ)
    (a : JetKernelOneStepColorDatum (k + 1)) (K L : Fin (k + 1) → JetKernel chartCellFermi)
    (hK : ∀ i, (K i).FiniteAt Q.κ Q.ρ Q.s) (hL : ∀ i, (L i).FiniteAt Q.κ Q.ρ Q.s)
    (hKL : ∀ i, (K i).LowEquivalent (chartCellSamplingRadius D (j + 1)) (L i))
    (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    let g := (chartTwoStartUnitCandidate D).pair h
    (JetKernel.oneStepColorContraction g (k + 1) a K).lowForm (2 * d)
      (preparedParentCellProbe D q) =
    (JetKernel.oneStepColorContraction g (k + 1) a L).lowForm (2 * d)
      (preparedParentCellProbe D q) := by
  intro g
  let z := KernelChart.z h
  let F := chartCellMultiplier (j + 1) z
  let R := chartCellSamplingRadius D (j + 1)
  have hz' : 1 + z ≠ 0 := by
    intro he
    have hn : z = -1 := by linear_combination he
    change ‖z‖ < 1 at hz
    simp [hn] at hz
  have hF (v : Fin 2) : ContDiff ℝ ∞ (F v) := by
    have he : F v = fun q => chartOldUnitMultiplier (j + 1) z v q * (1 + z) := by
      funext q
      simp [F, chartOldUnitMultiplier, hz']
    rw [he]
    exact (chartOldUnitMultiplier_contDiff (j + 1) hz v).mul contDiff_const
  have hsupp (v : Fin 2) (p : ℂ) (hp : F v (p.re, p.im) ≠ 0) : ‖p‖ ≤ R := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    change momentumNorm (p.re, p.im) ≤ chartCellSamplingRadius D (j + 1)
    exact chartCellMultiplier_inner_on_plateau D (Nat.succ_pos j) z v hp
  have hR : R < Real.pi :=
    (chartCellSamplingRadius_lt D (j + 1)).trans (by linarith [Real.pi_pos])
  have hc := jetWickCanonicalDatum_lowEquivalent (r := k) hR F hF hsupp Q.rho_pos
    S a K L hK hL hKL
  exact (hc.mono (receivingSamplingRadius_succ_le D (j + 1) (Nat.succ_pos j)))
    (2 * d) (preparedParentCellProbe D q) (preparedParentCellProbe_summableFirst D (by omega) q)

private theorem positiveBranch_datum_lowForm_congr {j k : ℕ}
    (D : InfraredShellData) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1)
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair h) Q.κ Q.s c₁ cΓ)
    (a : JetKernelOneStepColorDatum (k + 2)) (K L : Fin (k + 2) → JetKernel chartCellFermi)
    (hK : ∀ i, (K i).FiniteAt Q.κ Q.ρ Q.s) (hL : ∀ i, (L i).FiniteAt Q.κ Q.ρ Q.s)
    (hKL : ∀ i, (K i).LowEquivalent (chartCellSamplingRadius D (j + 1)) (L i))
    (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    let g := (chartTwoStartUnitCandidate D).pair h
    let w := ((k + 2).factorial : ℂ)⁻¹
    ((JetKernel.oneStepColorContraction g (k + 2) a K).smul w).lowForm (2 * d)
      (preparedParentCellProbe D q) =
    ((JetKernel.oneStepColorContraction g (k + 2) a L).smul w).lowForm (2 * d)
      (preparedParentCellProbe D q) := by
  intro g w
  simp only [JetKernel.lowForm_smul]
  exact congrArg (w * ·) (positiveShell_datum_lowForm_congr (k := k + 1) D h hz Q S
    a K L hK hL hKL d q)

/-- At an actual positive-shell branching tag, each assembled child may
be replaced by a finite-norm representative with the same incoming low
forms. The chart's smooth fast multiplier and the later slow packets
use the common incoming plateau, so the signed colour data remain
unchanged through the replacement. -/
theorem printedPreparedOutputBranch_hasSum_of_preparedClasses {j k : ℕ}
    (D : InfraredShellData) (s : ShellHistory (j + 1))
    (hz : ‖KernelChart.z (preparedParentCellFiniteHistory s)‖ < 1)
    (R : KernelRoots chartCellFermi)
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair
      (preparedParentCellFiniteHistory s)) Q.κ Q.s c₁ cΓ)
    (hκ : 0 ≤ Q.κ)
    (hreserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    (x : ℝ) (hx : 0 ≤ x) (hsmall : (c₁ / cΓ) * x ≤ 1)
    (child : R.Ix → ShellTree j) (trees : Fin (k + 2) → Unit ⊕ ShellTree j)
    (L : Fin (k + 2) → JetKernel chartCellFermi)
    (hL : ∀ i, (L i).FiniteAt Q.κ Q.ρ Q.s)
    (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    let fresh := preparedParentPrintedQuarticKernel D (j + 1) (s (Fin.last (j + 1))).1
    let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
    let U := R.insert fresh
    let O := U.contract g
    let C (i : Fin (k + 2)) := JetKernel.tsum (fun v : {v : U.Ix // v.map id child = trees i} =>
      U.term v.val)
    (∑' v, (U.term v).normAt Q.κ Q.ρ Q.s) ≤ ENNReal.ofReal x →
    (∀ i, (C i).LowEquivalent (chartCellSamplingRadius D (j + 1)) (L i)) →
    HasSum (fun v : {v : O.Ix // printedPreparedOutputTree child v = .inr (.inr ⟨k, trees⟩)} =>
      (O.term v.val).lowForm (2 * d) (preparedParentCellProbe D q))
      (∑' a : JetKernelOneStepColorDatum (k + 2),
        ((JetKernel.oneStepColorContraction g (k + 2) a L).smul
          (((k + 2).factorial : ℂ)⁻¹)).lowForm (2 * d) (preparedParentCellProbe D q)) := by
  intro fresh g U O C hMass hCL
  have hC (i : Fin (k + 2)) : (C i).FiniteAt Q.κ Q.ρ Q.s :=
    (JetKernel.tsum_normAt_le _ _ _ _).trans_lt
      ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans_lt
        (hMass.trans_lt ENNReal.ofReal_lt_top))
  have H := printedPreparedOutputBranch_hasSum_of_childMass R fresh g Q S hκ
    hreserve x hx hsmall hMass child trees (2 * d) (preparedParentCellProbe D q)
    (preparedParentCellProbe_summableFirst D (by omega) q)
  have he := tsum_congr (L := SummationFilter.unconditional (JetKernelOneStepColorDatum (k + 2)))
    (fun a => positiveBranch_datum_lowForm_congr D _ hz Q S a C L hC hL hCL d q)
  exact he ▸ H

end TiltedIsing.Impl.Reference.GMT17Printed
