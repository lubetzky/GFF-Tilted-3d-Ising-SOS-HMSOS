-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CutoffCofinal
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SamplerExhaustion

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SamplerExhaustion
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder
import Mathlib.Analysis.Normed.Group.Tannery

/-! # The source sampler on moving coefficients -/

public section

open Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

/-- A common finite first moment for the coefficient errors passes
pointwise convergence through the actual finite source sampler.
The dominating kernel is only used on the zero-jet input of the
Taylor stencil. The carried jets need only pointwise convergence. -/
theorem item5_finiteBilinearTrim_tendsto_of_dominated [S : JetSamplingKernel]
    (D : InfraredShellData) (j : ℕ) (valid : S.Valid D (j + 1))
    (KF : Item5Cutoff → (Fin 2 → JetMultiIndex) → (Fin 2 → Pt) → ℂ)
    (K B : (Fin 2 → JetMultiIndex) → (Fin 2 → Pt) → ℂ)
    (s : ℝ) (hs : 0 < s) (hts : infraredScale D (j + 1) ≤ s)
    (hK : (∑' u : (Fin 2 → JetMultiIndex) × (Fin 2 → Pt), ENNReal.ofReal
      (‖K u.1 u.2‖ * s ^ (∑ i, (u.1 i).order) *
        (1 + s * ∑ i, momentumNorm (rgIntegerDisplacement (u.2 i))))) < ⊤)
    (hB : (∑' u : (Fin 2 → JetMultiIndex) × (Fin 2 → Pt), ENNReal.ofReal
      (‖B u.1 u.2‖ * s ^ (∑ i, (u.1 i).order) *
        (1 + s * ∑ i, momentumNorm (rgIntegerDisplacement (u.2 i))))) < ⊤)
    (hconv : ∀ m x, Tendsto (fun F => KF F m x) Item5Cutoff.exhaustion (𝓝 (K m x)))
    (hdom : ∀ᶠ F in Item5Cutoff.exhaustion,
      ∀ x, ‖KF F (fun _ => JetMultiIndex.zero) x - K (fun _ => JetMultiIndex.zero) x‖ ≤
        ‖B (fun _ => JetMultiIndex.zero) x‖)
    (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt) :
    Tendsto (fun F : Item5Cutoff => item5FiniteBilinearTrim D (j + 1) (F.1.sourceTrim j) (KF F) m x)
      Item5Cutoff.exhaustion (𝓝 (sourceBilinearSpatialRemainder D (j + 1) K m x)) := by
  classical
  let Z (F : Item5Cutoff) := F.1.sourceTrim j
  let Δ (F : Item5Cutoff) (a : Fin 2 → JetMultiIndex) (y : Fin 2 → Pt) := KF F a y - K a y
  let o : Output := (m, x)
  let row (A : Kernel) (i : TaylorRow) :=
    if taylorOutput i = o then taylorCoefficient D (j + 1) A i else 0
  have hΔ (a : Fin 2 → JetMultiIndex) (y : Fin 2 → Pt) :
      Tendsto (fun F => Δ F a y) Item5Cutoff.exhaustion (𝓝 0) := by
    simpa only [Δ, sub_self] using (hconv a y).sub (tendsto_const_nhds (x := K a y))
  have hBM : (∑' u, inputMass B 0 s u) < ⊤ := by
    simpa only [inputMass, outputWeight, spaceWeight, wordOrder, sourceMoment,
      jetPositionWeight, zero_mul, Real.exp_zero, mul_one, mul_assoc] using hB
  have hbound : Summable (fun i => ‖row B i‖) :=
    (item5_taylorFibre_hasSum D (j + 1) valid B s hs hts hBM o).summable.norm
  have hrow (i : TaylorRow) : Tendsto (fun F => row (Δ F) i) Item5Cutoff.exhaustion (𝓝 0) := by
    by_cases hi : taylorOutput i = o
    · simpa only [row, hi, ite_true, taylorCoefficient, zero_mul] using
        (hΔ zeroWord i.1).mul
          (tendsto_const_nhds (x := sourceBilinearRow D (j + 1) i.1 i.2.1 i.2.2.1 i.2.2.2))
    · simpa only [row, hi, ite_false] using
        (tendsto_const_nhds : Tendsto (fun _ : Item5Cutoff => (0 : ℂ)) _ (𝓝 0))
  have hmasked (i : TaylorRow) :
      Tendsto (fun F => if i ∈ Z F then row (Δ F) i else 0) Item5Cutoff.exhaustion (𝓝 0) := by
    refine (hrow i).congr' ?_
    have hmem := (tendsto_atTop.mp (Item5Cutoff.tendsto_sourceTrim j)) {i}
    filter_upwards [hmem] with F hF
    have hi : i ∈ Z F := hF (Finset.mem_singleton_self i)
    rw [ite_eq_left hi]
  have hdom' : ∀ᶠ F in Item5Cutoff.exhaustion,
      ∀ i, ‖(if i ∈ Z F then row (Δ F) i else 0)‖ ≤ ‖row B i‖ := by
    filter_upwards [hdom] with F hF i
    by_cases hi : i ∈ Z F
    · rw [ite_eq_left hi]
      by_cases ho : taylorOutput i = o
      · simp only [row, ho, ite_true, taylorCoefficient, norm_mul]
        exact mul_le_mul_of_nonneg_right (hF i.1) (norm_nonneg _)
      · simp [row, ho]
    · simp only [ite_eq_right hi, norm_zero, norm_nonneg]
  have hsum := tendsto_tsum_of_dominated_convergence hbound hmasked hdom'
  have hfinite : Tendsto (fun F => ∑ i ∈ Z F, row (Δ F) i)
      Item5Cutoff.exhaustion (𝓝 0) := by
    rw [tsum_zero] at hsum
    refine hsum.congr fun F => ?_
    rw [sum_eq_tsum_indicator]
    apply tsum_congr
    intro i
    by_cases hi : i ∈ Z F <;> simp [hi]
  have hcarry : Tendsto (fun F => carried (Δ F) o) Item5Cutoff.exhaustion (𝓝 0) := by
    by_cases hm : m = zeroWord
    · simp only [carried, o, hm, ite_true]
      exact tendsto_const_nhds
    · simpa only [carried, o, hm, ite_false] using hΔ m x
  have herr : Tendsto (fun F => item5FiniteBilinearTrim D (j + 1) (Z F) (Δ F) m x)
      Item5Cutoff.exhaustion (𝓝 0) := by
    simpa only [item5FiniteBilinearTrim, row, o, add_zero] using hcarry.add hfinite
  have hFixed := (item5_finiteBilinearTrim_tendsto D (j + 1) valid K s hs hts hK m x).comp
    (Item5Cutoff.tendsto_sourceTrim j)
  have hSum := herr.add hFixed
  rw [zero_add] at hSum
  refine hSum.congr fun F => ?_
  rw [Function.comp_apply]
  change item5FiniteBilinearTrim D (j + 1) (Z F) (fun a y => KF F a y - K a y) m x + _ = _
  rw [item5_finiteBilinearTrim_sub, sub_add_cancel]

end TiltedIsing.Impl.RG.Packet3
