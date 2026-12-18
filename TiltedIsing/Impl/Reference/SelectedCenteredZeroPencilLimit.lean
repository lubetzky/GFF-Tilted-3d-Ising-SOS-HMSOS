-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredZeroArityLimit
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroArityLimit
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroPencil
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.SelectedCenteredConnected
import TiltedIsing.Impl.Reference.SelectedCenteredZeroLog
import TiltedIsing.Impl.Reference.SelectedCenteredZeroPairOne
import TiltedIsing.Impl.Reference.SelectedCenteredZeroVacuum
import Mathlib.Tactic

/-! # The signed limit of the normalized centered pencil at shell zero -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters TwoBlock

/-- The actual normalized shell-zero pencil has a signed plane limit
throughout one displacement-scaled disc. The arity sum uses the
uniform connected bounds, including the linear term and the signed
kinetic subtraction. -/
theorem selectedCenteredZeroPencil_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d κ : ℝ, 0 < d ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ), ‖g‖ < d →
      ∀ (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ),
      ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ 1 x).toReal) ≤ 1 →
      let D := packet7C3SelectedChart P i
      ∃ v : ℂ, Tendsto (fun L : ℝ => nativeCenteredOrdinaryReadout D g w L 0 x τ) atTop (𝓝 v) := by
  obtain ⟨da, κa, hda, hκa, Ha⟩ := selectedCenteredZeroLog_arity_limit P
  obtain ⟨dv, Cv, κv, hdv, hCv, hκv, Hv⟩ := selectedCenteredZeroLog_vacuum_summable P
  obtain ⟨d₁, C₁, κ₁, hd₁, hC₁, hκ₁, H₁⟩ := selectedCenteredZeroLog_one_bound P
  obtain ⟨d₂, C₂, κ₂, hd₂, hC₂, hκ₂, H₂⟩ := selectedCenteredZeroLog_nonlinear_bound P
  obtain ⟨du, Cu, ku, hdu, hCu, hku, U, Uplane, hPlane, Hu⟩ :=
    selectedCenteredZeroInput_signedBudget P 1 zero_lt_one
  let d := min (min da du) (min (min d₁ d₂) dv)
  let κ := κa + κv + κ₁ + κ₂
  refine ⟨d, κ, lt_min (lt_min hda hdu) (lt_min (lt_min hd₁ hd₂) hdv), by positivity, ?_⟩
  intro i g w hg x τ hτ D
  simp only [d, lt_min_iff] at hg
  obtain ⟨⟨hga,hgu⟩,⟨⟨hg₁,hg₂⟩,hgv⟩⟩ := hg
  have hτ' (k : ℝ) (hk : k ≤ κ) :
      ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight k 1 x).toReal) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (centeredScaleOneWeight_mono hk x)
      (by positivity)) (norm_nonneg _)).trans hτ
  have hτa := hτ' κa (by dsimp [κ]; linarith)
  have hτv := hτ' κv (by dsimp [κ]; linarith)
  have hτ₁ := hτ' κ₁ (by dsimp [κ]; linarith)
  have hτ₂ := hτ' κ₂ (by dsimp [κ]; linarith)
  by_cases hdiv : nativeDivisor D g 1 = 0
  · refine ⟨0,tendsto_const_nhds.congr fun L => ?_⟩
    simp [nativeCenteredOrdinaryReadout, nativeOutgoingProbe, hdiv]
  let Q := packet7C3Parameters D
  let t := packet7InitialRadius D/2
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ t*L := (tendsto_id.const_mul_atTop ht).eventually_ge_atTop 1
  let q (L : ℝ) (n : ℕ) := nativeOutgoingProbe D g w L 1
    (nativeCenteredLogCoefficient D g w L 0 x τ n)
  let E := ‖nativeCarry D 0 g‖ * (t*Q.sqrtDisc)
  let B (n : ℕ) : ℝ≥0∞ := match n with
    | 0 => 0
    | 1 => ENNReal.ofReal (E * (C₁ * ‖g‖))
    | j+2 => ENNReal.ofReal (C₂ * E * ‖g‖^2) * (2 : ℝ≥0∞)⁻¹ ^ j
  have hB : (∑' n, B n) ≠ ⊤ := by
    rw [tsum_eq_zero_add' ENNReal.summable, tsum_eq_zero_add' ENNReal.summable]
    simp only [B, Nat.zero_add, Nat.reduceAdd, zero_add]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)⟩
  have hSeries : ∀ᶠ L : ℝ in atTop,
      (∀ n, ‖q L n‖ₑ ≤ B n) ∧
      nativeCenteredOrdinaryReadout D g w L 0 x τ = ∑' n, q L n := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D, hSide] with L hL hn hSide
    have hp : ‖adaptedMode L (0,0)‖ ≤ packet7InitialRadius D :=
      (norm_le_planeNorm _).trans ((Finset.mem_filter.mp hn).2.le)
    have hb (n : ℕ) : ‖q L n‖ₑ ≤ B n := by
      rcases n with _ | _ | n
      · simp [q, B, nativeCenteredLogCoefficient, stepLogCoefficient, firstSourceOrdinaryLogCoefficient]
      · exact H₁ i g w hg₁ hL x τ hSide hn hτ₁
      · simpa only [q, B, E, ← mul_assoc] using H₂ i g w hg₂ hL x τ hSide hp hτ₂ hn n
    have hsum : Summable (fun n => ‖q L n‖) := tsum_enorm_ne_top_iff_summable_norm.mp
      (((ENNReal.tsum_le_tsum hb).trans_lt (lt_top_iff_ne_top.mpr hB)).ne)
    have hUV := ((Hu i g hgu).2 L hL hSide).2.1
    have hVac := (Hv i g w hgv hL x τ hSide hn hτv).2.1
    refine ⟨hb, ?_⟩
    exact (nativeCenteredOrdinaryReadout_of_connected_summable D g w hL 0 hn hdiv hUV
      (by simp) x τ hVac hsum).2
  obtain ⟨v,hv⟩ := tendsto_tsum_of_enorm_bound q B hB
    (hSeries.mono fun _ hL => hL.1) (Ha i g w hga x τ hτa)
  exact ⟨v, hv.congr' (hSeries.mono fun _ hL => hL.2.symm)⟩

end TiltedIsing.Impl.Reference.Packet7R1
