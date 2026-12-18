-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartGroupedTransport
public import TiltedIsing.Impl.Reference.GMT17NativeChartKineticTransport
import TiltedIsing.Impl.RG.JetKernelLocalSymbols
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! # Native onsite quartic in the cell Fourier convention

In (6.26) and (6.58) the four Majorana fields are evaluated at the same
physical point. Evaluating that word on the cell waves uses the inverse
charge matrix and retains the offsets of the white fields. On the
conserving support the vertex is independent of its physical start.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG
open scoped BigOperators

/-- The signed physical slow momentum of a charge wave, in the
convention of the ordered cell kernel symbol. -/
noncomputable def chartSignedPhysicalMomentum (q : Fin 4 → ℝ × ℝ) (α : Fin 4) :
    ℝ × ℝ := jetLabelSign α • chartCellMomentum (q α)

/-- The coefficient of the cell charge wave in a native slow Majorana
at a physical position. The white offset is the same as in the folded line. -/
noncomputable def chartNativeSlowWave (q : Fin 4 → ℝ × ℝ) (x : Position)
    (γ α : Fin 4) : ℂ :=
  chartMajoranaInverseEntry γ α * positionCharacter (chartSignedPhysicalMomentum q α)
    (x - chartCellSite α 0)

/-- Evaluate the actual grouped endpoint packet on four ordered cell
waves. The determinant keeps the Majorana order and all exterior signs. -/
noncomputable def chartNativeOnsiteQuarticPacketSymbol (K : PlaneKernel) (x : Position)
    (q : Fin 4 → ℝ × ℝ) : ℂ :=
  ((planeGroupedLocalEndpoint K x rfl : PlaneGroupedPacket 1).map fun V =>
    V.weight * (Matrix.of fun i α : Fin 4 =>
      Finsupp.linearCombination ℂ
        (fun w : Leg => chartNativeSlowWave q w.1 w.2 α) (V.field i)).det).sum

private theorem chartMajoranaInverseEntry_det :
    (Matrix.of fun γ α : Fin 4 => chartMajoranaInverseEntry γ α).det = 1 / 4 := by
  let A := Matrix.of fun α γ : Fin 4 => chartMajoranaEntry α γ
  let B := Matrix.of fun γ α : Fin 4 => chartMajoranaInverseEntry γ α
  have h : A * B = 1 := chartMajoranaInverseEntry_mul.1
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one, show A.det = 4 from chartMajoranaEntry_det] at hd
  change B.det = _
  linear_combination hd / 4

private theorem chartNativeSlowWave_phase (q : Fin 4 → ℝ × ℝ) (x : Position)
    (hq : ∑ α, chartSignedPhysicalMomentum q α = 0) :
    (∏ α, positionCharacter (chartSignedPhysicalMomentum q α) (x - chartCellSite α 0)) =
      Complex.exp ((((chartCellMomentum (q 1)).1 + (chartCellMomentum (q 3)).1 : ℝ) : ℂ) *
        Complex.I) := by
  have h₁ := congrArg Prod.fst hq
  have h₂ := congrArg Prod.snd hq
  simp only [Fin.sum_univ_four, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    chartSignedPhysicalMomentum, jetLabelSign, Prod.smul_def, smul_eq_mul] at h₁ h₂
  norm_num at h₁ h₂
  rw [Fin.prod_univ_four]
  simp only [positionCharacter, chartSignedPhysicalMomentum, jetLabelSign, Prod.smul_def,
    smul_eq_mul, chartCellSite, chartCellDisplacement]
  norm_num
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have h₁' : ((chartCellMomentum (q 0)).1 : ℂ) - (chartCellMomentum (q 1)).1 +
      (chartCellMomentum (q 2)).1 - (chartCellMomentum (q 3)).1 = 0 := by
    exact_mod_cast (show (chartCellMomentum (q 0)).1 - (chartCellMomentum (q 1)).1 +
      (chartCellMomentum (q 2)).1 - (chartCellMomentum (q 3)).1 = 0 by linarith only [h₁])
  have h₂' : ((chartCellMomentum (q 0)).2 : ℂ) - (chartCellMomentum (q 1)).2 +
      (chartCellMomentum (q 2)).2 - (chartCellMomentum (q 3)).2 = 0 := by
    exact_mod_cast (show (chartCellMomentum (q 0)).2 - (chartCellMomentum (q 1)).2 +
      (chartCellMomentum (q 2)).2 - (chartCellMomentum (q 3)).2 = 0 by linarith only [h₂])
  linear_combination (x.1 : ℂ) * Complex.I * h₁' + (x.2 : ℂ) * Complex.I * h₂'

/-- One physical start of the actual native quartic reinsertion, evaluated
on conserving cell waves after removing the Fermi characters. -/
theorem chartNativeOnsiteQuarticPacketSymbol_eq (K : PlaneKernel) (x : Position)
    (q : Fin 4 → ℝ × ℝ) (hq : ∑ α, chartSignedPhysicalMomentum q α = 0) :
    chartNativeOnsiteQuarticPacketSymbol K x q =
      (planeNormalizedQuartic K / 4) *
        Complex.exp ((((chartCellMomentum (q 1)).1 + (chartCellMomentum (q 3)).1 : ℝ) : ℂ) *
          Complex.I) := by
  unfold chartNativeOnsiteQuarticPacketSymbol
  simp only [planeGroupedLocalEndpoint, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, planeFieldAt, Finsupp.linearCombination_single, one_smul]
  let A := Matrix.of fun γ α : Fin 4 => chartMajoranaInverseEntry γ α
  let v (α : Fin 4) := positionCharacter (chartSignedPhysicalMomentum q α) (x - chartCellSite α 0)
  have hmat : (Matrix.of fun γ α => chartNativeSlowWave q x γ α) =
      A * Matrix.diagonal v := by
    ext γ α
    rw [Matrix.mul_diagonal]
    rfl
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, show A.det = 1 / 4 from chartMajoranaInverseEntry_det,
    show (∏ α, v α) = _ from chartNativeSlowWave_phase q x hq]
  ring

/-- Exact signed reinsertion difference per cell on the common conserving
support. The native two-start vertex carries the sublattice offset phase. -/
theorem chartNativeOnsiteQuartic_sub_chart (K : PlaneKernel) (q : Fin 4 → ℝ × ℝ)
    (hq : ∑ α, chartSignedPhysicalMomentum q α = 0) :
    chartNativeOnsiteQuarticPacketSymbol K 0 q + chartNativeOnsiteQuarticPacketSymbol K e₁ q -
      (jetLocalQuartic chartCellFermi (planeNormalizedQuartic K / 2)).symbol 3 id q =
        (planeNormalizedQuartic K / 2) *
          (Complex.exp ((((chartCellMomentum (q 1)).1 + (chartCellMomentum (q 3)).1 : ℝ) : ℂ) *
            Complex.I) - 1) := by
  rw [chartNativeOnsiteQuarticPacketSymbol_eq K 0 q hq,
    chartNativeOnsiteQuarticPacketSymbol_eq K e₁ q hq, jetLocalQuartic_symbol]
  ring

/-- The native and centered quartic reinsertions agree at the origin
and their signed difference is small on the conserving support. -/
theorem chartNativeOnsiteQuartic_sub_chart_norm_le (K : PlaneKernel) (q : Fin 4 → ℝ × ℝ)
    (hq : ∑ α, chartSignedPhysicalMomentum q α = 0) :
    ‖chartNativeOnsiteQuarticPacketSymbol K 0 q + chartNativeOnsiteQuarticPacketSymbol K e₁ q -
      (jetLocalQuartic chartCellFermi (planeNormalizedQuartic K / 2)).symbol 3 id q‖ ≤
        ‖planeNormalizedQuartic K / 2‖ *
          (|(chartCellMomentum (q 1)).1| + |(chartCellMomentum (q 3)).1|) := by
  rw [chartNativeOnsiteQuartic_sub_chart K q hq, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [mul_comm _ Complex.I]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (abs_add_le _ _)

end TiltedIsing.Impl.Reference.GMT17Native
