-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FinitePrefix

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FinitePrefix
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder
import Mathlib.Tactic

/-! # Exhausting the singleton source sampler on a fixed input -/

public section

open Filter Topology
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_taylorFibre_hasSum [S : JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ) (valid : S.Valid D k)
    (K : Kernel) (s : ℝ) (hs : 0 < s) (hts : infraredScale D k ≤ s)
    (hK : (∑' u, inputMass K 0 s u) < ⊤) (o : Output) :
    HasSum (fun i : TaylorRow => if taylorOutput i = o then taylorCoefficient D k K i else 0)
      (∑' i : taylorOutput ⁻¹' {o}, taylorCoefficient D k K i) := by
  classical
  obtain ⟨C, c, hC, hc, hRow⟩ := @sourceBilinearRow_mass_le S
  have hm := taylor_mass_le D k K hC hs (hRow D k valid 0 le_rfl hc.le s hs hts)
  have hmTop := hm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK)
  let wt := outputWeight 0 (infraredScale D k)
  have ht : 0 < infraredScale D k := div_pos D.dStar.property (by positivity)
  have hw (x : Output) : 0 < wt x := mul_pos (pow_pos ht _) (Real.exp_pos _)
  let test (x : Output) : ℂ := if x = o then 1 else 0
  have htest (x : Output) : ‖test x‖ ≤ (wt o)⁻¹ * wt x := by
    by_cases hx : x = o
    · subst x
      simp [test, (hw o).ne']
    · simp only [test, hx, ite_false, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr (hw o).le) (hw x).le
  have hSummable := (eval_absSummable taylorOutput (taylorCoefficient D k K) wt test
    (inv_nonneg.mpr (hw o).le) htest hmTop).of_norm
  have hEq (i : TaylorRow) : taylorCoefficient D k K i * test (taylorOutput i) =
      if taylorOutput i = o then taylorCoefficient D k K i else 0 := by
    by_cases hi : taylorOutput i = o <;> simp [test, hi]
  simp_rw [hEq] at hSummable
  convert hSummable.hasSum using 1
  rw [tsum_subtype]
  apply tsum_congr
  intro i
  simp [Set.indicator_apply]

/-- The finite sampler rows exhaust the signed spatial remainder at each
coefficient. The input is fixed here and has a first moment at scale `s`.
The full recursive exhaustion must also control the moving input. -/
theorem item5_finiteBilinearTrim_tendsto [S : JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ) (valid : S.Valid D k)
    (K : (Fin 2 → JetMultiIndex) → (Fin 2 → Pt) → ℂ)
    (s : ℝ) (hs : 0 < s) (hts : infraredScale D k ≤ s)
    (hK : (∑' u : (Fin 2 → JetMultiIndex) × (Fin 2 → Pt), ENNReal.ofReal
      (‖K u.1 u.2‖ * s ^ (∑ i, (u.1 i).order) *
        (1 + s * ∑ i, momentumNorm (rgIntegerDisplacement (u.2 i))))) < ⊤)
    (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt) :
    Tendsto (fun Z : Item5SamplingWindow => item5FiniteBilinearTrim D k Z K m x) atTop
      (𝓝 (sourceBilinearSpatialRemainder D k K m x)) := by
  classical
  have hM : (∑' u, inputMass K 0 s u) < ⊤ := by
    simpa only [inputMass, outputWeight, spaceWeight, wordOrder, sourceMoment,
      jetPositionWeight, zero_mul, Real.exp_zero, mul_one, mul_assoc] using hK
  let o : Output := (m, x)
  let v := taylorCoefficient D k K
  let cut (i : TaylorRow) := if taylorOutput i = o then v i else 0
  have hTaylor := item5_taylorFibre_hasSum D k valid K s hs hts hM o
  have hCarry : HasSum (fun i : Output => if i = o then carried K i else 0)
      (carried K o) := by
    simpa only [ite_true] using
      (hasSum_single (f := fun i : Output => if i = o then carried K i else 0) o
        (fun i hi => ite_eq_right hi))
  have hEq : sourceBilinearSpatialRemainder D k K m x =
      carried K o + ∑' i : taylorOutput ⁻¹' {o}, v i := by
    unfold sourceBilinearSpatialRemainder
    rw [tsum_subtype]
    have hL (i : Output) : Set.indicator (remainderOutput ⁻¹' {o})
        (remainderCoefficient D k K) (.inl i) = if i = o then carried K i else 0 := by
      simp [Set.indicator_apply, remainderOutput, remainderCoefficient]
    have hR (i : TaylorRow) : Set.indicator (remainderOutput ⁻¹' {o})
        (remainderCoefficient D k K) (.inr i) = cut i := by
      simp [Set.indicator_apply, remainderOutput, remainderCoefficient, cut, v]
    let v₀ (i : Output) := if i = o then carried K i else 0
    calc
      _ = ∑' i : Output ⊕ TaylorRow, Sum.elim v₀ cut i := by
        apply tsum_congr
        intro i
        cases i with
        | inl i => exact hL i
        | inr i => exact hR i
      _ = _ := by
        rw [Summable.tsum_sum (f := Sum.elim v₀ cut) hCarry.summable hTaylor.summable]
        change (∑' i, v₀ i) + (∑' i, cut i) = _
        simp only [v₀, cut, v, hCarry.tsum_eq, hTaylor.tsum_eq]
  rw [hEq]
  rw [HasSum, SummationFilter.unconditional_filter] at hTaylor
  simpa only [item5FiniteBilinearTrim, o, v] using
    tendsto_const_nhds.add hTaylor

end TiltedIsing.Impl.RG.Packet3
