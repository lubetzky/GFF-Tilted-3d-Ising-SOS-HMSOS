-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartStencilNorm
public import TiltedIsing.Impl.Reference.GMT17NativeChartSamplerTransport
public import TiltedIsing.Impl.Reference.GMT17NativeChartPhysicalEndpoint
import TiltedIsing.Impl.RG.JetKernelReadoutBound
import Mathlib.Tactic

/-! # The actual sine remainder at the cell sampling scale

The fixed-scale seed uses the common sine embedding and the cell
sampling kernel in the trim. The two terms are estimated in the
stronger incoming spatial norm before applying the cell row bound. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal BigOperators

/-- A fixed-scale bound for the centered local insertion, including
both slope directions and the degree-four term. -/
theorem chartCellEmbed_normAt_le_at_scale (D : InfraredShellData) (j : ℕ) (κ b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : JetLocalCoefficients,
      ((chartCellCandidate D).embed j l).normAt κ b (infraredScale D j) ≤
        ENNReal.ofReal (C * (l.magnitude : ℝ)) := by
  let p := (chartCellCandidate D).p
  let s := infraredScale D j
  let a (wa : Fin 2 × Fin 2) := ((sineSlope p wa.1 wa.2).normAt κ b s).toReal
  let C := 6 * b ^ 2 + b ^ 4 + ∑ wa, a wa
  have hC : 0 ≤ C := by dsimp only [C, a]; positivity
  refine ⟨1 + C, by positivity, ?_⟩
  intro l
  let M := (l.magnitude : ℝ)
  have hM : 0 ≤ M := NNReal.coe_nonneg _
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hν (w : Fin 2) : ‖l.nu w‖ ≤ M := by
    exact_mod_cast (Finset.le_sup (f := fun w : Fin 2 => ‖l.nu w‖₊)
      (Finset.mem_univ w)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hv (wa : Fin 2 × Fin 2) : ‖l.slope wa.1 wa.2‖ ≤ M := by
    exact_mod_cast (Finset.le_sup (f := fun wa : Fin 2 × Fin 2 => ‖l.slope wa.1 wa.2‖₊)
      (Finset.mem_univ wa)).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hq : ‖l.quartic‖ ≤ M := by
    change ‖l.quartic‖ ≤ ((max _ ‖l.quartic‖₊ : NNReal) : ℝ)
    exact_mod_cast le_max_right _ ‖l.quartic‖₊
  let L := JetKernel.localize p s ⟨l.nu, fun _ _ => 0, l.quartic⟩
  let T (wa : Fin 2 × Fin 2) := (sineSlope p wa.1 wa.2).smul (l.slope wa.1 wa.2)
  change (L.add (JetKernel.finSum T)).normAt κ b s ≤ _
  have hn : L.normAt κ b s ≤ ENNReal.ofReal ((6 * b ^ 2 + b ^ 4) * M) :=
    JetKernel.localize_normAt_le_of_coefficients_le p κ b s hs _ M hM hν
      (fun _ _ => by simpa only [norm_zero] using hM) hq
  have ha (wa : Fin 2 × Fin 2) : 0 ≤ a wa := ENNReal.toReal_nonneg
  have hT (wa : Fin 2 × Fin 2) : (T wa).normAt κ b s ≤ ENNReal.ofReal (a wa * M) := by
    dsimp only [T]
    rw [JetKernel.smul_normAt, show (sineSlope p wa.1 wa.2).normAt κ b s =
      ENNReal.ofReal (a wa) from (ENNReal.ofReal_toReal
        (chartSineSlope_finiteAt p wa.1 wa.2 κ b s).ne).symm]
    refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hv wa)) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hM, mul_comm M]
  have ht := (JetKernel.finSum_normAt_le T κ b s hs.le).trans
    (Finset.sum_le_sum (fun wa _ => hT wa))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun wa _ => mul_nonneg (ha wa) hM),
    ← Finset.sum_mul] at ht
  refine (JetKernel.add_normAt_le _ _ κ b s hs.le).trans ((add_le_add hn ht).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [C]
  nlinarith

/-- Cell-sampler version of the fixed-scale estimate used to seed
item 3 at the first outgoing scale. The bound is on the actual
remainder with its sine subtraction and the cell sampling kernel. -/
theorem chartCellSineRem_first_normAt_le (D : InfraredShellData) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ b : ℝ, 1 ≤ b → ∃ C : ℝ, 0 < C ∧
        ∀ K : JetKernel (chartCellCandidate D).p,
          let θ := Real.sqrt 2 * κ
          let s := infraredScale D 1
          K.FiniteAt θ b s →
            ((chartCellCandidate D).rem 1 K).normAt κ b s ≤
              ENNReal.ofReal C * K.normAt θ b s := by
  obtain ⟨κ₀, hκ₀, ht⟩ := chartCellSampler_trim_normAt_le
  refine ⟨κ₀, hκ₀, fun κ hκ hk b hb => ?_⟩
  obtain ⟨T, hT, htrim⟩ := ht κ hκ hk
  let θ := Real.sqrt 2 * κ
  let s := infraredScale D 1
  let p := (chartCellCandidate D).p
  have hθ : 0 < θ := mul_pos (Real.sqrt_pos.2 (by norm_num)) hκ
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  obtain ⟨M, hM, hEmbed⟩ := chartCellEmbed_normAt_le_at_scale D 1 θ b
  obtain ⟨L₀, hL₀, hRead⟩ := jetLocalReadout_norm_bound θ hθ
  let L := M * (L₀ * b⁻¹ ^ 2)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨T * (1 + L), by positivity, ?_⟩
  intro K θ' s' hK
  let U := ((chartCellCandidate D).embed 1 (K.localReadout s)).smul (-1)
  have hU : U.normAt θ b s ≤ ENNReal.ofReal L * K.normAt θ b s := by
    have hl := hEmbed (K.localReadout s)
    rw [ENNReal.ofReal_mul hM.le] at hl
    have hr := hRead p K b s hb hs hK
    dsimp only [U]
    rw [JetKernel.smul_normAt, norm_neg, norm_one, ENNReal.ofReal_one, one_mul]
    refine (hl.trans (mul_le_mul_right hr _)).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hM.le]
  have hsum : (K.add U).normAt θ b s ≤ ENNReal.ofReal (1 + L) * K.normAt θ b s := by
    refine ((K.add_normAt_le U θ b s hs.le).trans (add_le_add le_rfl hU)).trans_eq ?_
    rw [ENNReal.ofReal_add zero_le_one hL, add_mul, ENNReal.ofReal_one, one_mul]
  change (@JetKernel.trim chartCellSampler _ (K.add U) D 1).normAt κ b s ≤ _
  refine (htrim D 0 b p (K.add U)).trans ((mul_le_mul_right hsum _).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hT.le]

/-- Distinct cell Fermi points are separated by at least π on the torus. -/
theorem chartCellFermi_torusDistance_ge_pi (ω ω' : Fin 2) (h : ω ≠ ω') :
    Real.pi ≤ momentumTorusDistance (chartCellFermi ω) (chartCellFermi ω') := by
  unfold momentumTorusDistance
  apply le_csInf
  · exact ⟨_, ⟨0, 0, rfl⟩⟩
  · rintro _ ⟨m, n, rfl⟩
    refine le_trans ?_ (coord_le_momentumNorm _).1
    have hp (c : ℤ) (hc : c ≠ 0) : Real.pi ≤ |Real.pi * (c : ℝ)| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      have hu : (1 : ℤ) ≤ |c| := by
        rcases le_total 0 c with hc₀ | hc₀ <;>
          simp [abs_of_nonneg, abs_of_nonpos, hc₀] <;> omega
      have huv : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast hu
      simpa only [mul_one] using mul_le_mul_of_nonneg_left huv Real.pi_pos.le
    fin_cases ω <;> fin_cases ω' <;> try contradiction
    · have hc : (-1 : ℤ) - 2 * m ≠ 0 := by omega
      convert hp _ hc using 2
      simp [chartCellFermi]
      ring
    · have hc : (1 : ℤ) - 2 * m ≠ 0 := by omega
      convert hp _ hc using 2
      simp [chartCellFermi]
      ring

/-- Use the full cell sampler plateau as the low-function radius. Its
diameter is strictly below the separation of the two cell Fermi points.
The lattice endpoint and Fermi phases are those of the physical contour
endpoint. -/
@[expose] noncomputable def chartCellPhysicalWindow (D : InfraredShellData) (k : ℕ) (a : ℝ) :
    RenormalizedQuasiparticleInteraction :=
  { chartPhysicalBare a with
    radius := chartCellSamplingRadius D k
    radius_pos := chartCellSamplingRadius_pos D k
    separated := fun ω ω' h =>
      (by linarith [chartCellSamplingRadius_lt D k] :
        2 * chartCellSamplingRadius D k < Real.pi).trans_le
          (chartCellFermi_torusDistance_ge_pi ω ω' h) }

/-- The physical low-form subtraction holds all the way to the cell
plateau, which covers the folded inner slow support. This is the
Taylor subtraction used inside the fixed sine remainder. -/
theorem chartCellTrim_subtraction_lowEquivalent_of_finiteAt (D : InfraredShellData)
    (k : ℕ) {K : JetKernel chartCellFermi} {κ b s : ℝ}
    (hK : K.FiniteAt κ b s) (hκ : 0 < κ) (hb : 0 < b) (hs : 0 < s) :
    (@JetKernel.trim chartCellSampler _ K D k).LowEquivalent (chartCellSamplingRadius D k)
      (K.add ((JetKernel.localize chartCellFermi (infraredScale D k)
        (K.localReadout (infraredScale D k))).smul (-1))) := by
  exact @JetKernel.FiniteAt.trim_subtraction_lowEquivalent chartCellSampler
    (chartCellPhysicalWindow D k 0) K κ b s hK hκ hb hs D k (chartCellSampler_valid D k)
      le_rfl ((chartCellSamplingRadius_lt D k).trans (by linarith [Real.pi_pos]))

end TiltedIsing.Impl.Reference.GMT17Native
