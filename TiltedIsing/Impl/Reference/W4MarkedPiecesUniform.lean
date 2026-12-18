-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedSeedExactSupport
public import TiltedIsing.Impl.Reference.W4MarkedPlaneMassUniform
public import TiltedIsing.Impl.Reference.W4UniformChartBounds
import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
import Mathlib.Tactic

/-! # Chart-uniform exact momentum support of the raw marked seed

`markedUVRaw_pieces_normAt_lt_top` and `markedUVRaw_exactMomentumSupport` of
`W4MarkedSeedExactSupport` give a coupling disc that depends on the chart and on the
marked colour, while the producer fixes the coupling radius before the chart. Here the pieces
of the raw marked seed (the bare contact read and the sum of the order reads) are shown to have
a finite norm at the shell-zero scale for one disc common to all selected charts of one packet
four member and to both colours. The proof follows the piecewise content of the private
`markedUVRaw_normAt_bound_uniform_combine`: a common
Steiner row bound, the uniform joint plane mass over the compact width interval, and the
chart-uniform position bound; the bare piece does not depend on the coupling. -/

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
  {s : {v : ℝ // 0 < v}}

/-- The Steiner row estimate at `κ = 0` with constants depending only on the circular
sampling constants and on the shell scale (the proof of
`markedUV_f54Sampler_steinerRow_uniform` of `W1MarkedRawSeedNormUniform`, stated under a
distinct name because that lemma is private). -/
private theorem markedUVPieces_f54Sampler_steinerRow
    (G : AdaptedInfraredCutoffData) (CS cS : ℝ) (hcS : 0 < cS)
    (hCirc : ∀ (s d : ℝ), 0 ≤ s → s ≤ d → 0 < d → d ≤ Real.pi / 2 →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ cS → ∀ z : ℝ × ℝ,
        (∑' y : ℤ × ℤ,
          ‖shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
            (z - rgIntegerDisplacement y)‖ₑ *
            ENNReal.ofReal (Real.exp (κ * Real.sqrt
              (s * ‖z - rgIntegerDisplacement y‖)))) ≤ ENNReal.ofReal CS) :
    ∀ x : ℝ × ℝ,
      (∑' z : ℤ × ℤ, ENNReal.ofReal
        (referenceUV_steinerEdgeWeight 0 x (rgIntegerDisplacement z)) *
        ‖(jetF54SamplingKernel G).kernel G.shell 0
          (x - rgIntegerDisplacement z)‖ₑ) ≤
      ENNReal.ofReal ((2 + 48 /
        (cS * Real.sqrt (infraredScale G.shell 0) / 2) ^ 4) * CS) := by
  intro x
  let s₀ := infraredScale G.shell 0
  let d := jetEnlargedSamplingRadius G 0
  have hs₀ : 0 < s₀ := div_pos G.shell.dStar.property (by positivity)
  obtain ⟨hd, hvalid⟩ := jetEnlargedSamplingRadius_valid_of_adaptedCutoff G 0
  have hsd : s₀ ≤ d := by
    dsimp [d, jetEnlargedSamplingRadius]
    have h := mul_le_mul_of_nonneg_right
      (le_max_left (1 : ℝ) ‖jetAdaptedMomentumInverse G‖)
      (show 0 ≤ 2 * s₀ by positivity)
    dsimp [s₀] at h ⊢
    linarith
  have hdpi : d ≤ Real.pi / 2 := by linarith
  let β := cS * Real.sqrt s₀ / 2
  let A := 2 + 48 / β ^ 4
  have hβ : 0 < β := by positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hweight (z : ℤ × ℤ) :
      ENNReal.ofReal (referenceUV_steinerEdgeWeight 0 x (rgIntegerDisplacement z)) ≤
        ENNReal.ofReal A * ENNReal.ofReal
          (Real.exp (cS * Real.sqrt (s₀ * ‖x - rgIntegerDisplacement z‖))) := by
    rw [← ENNReal.ofReal_mul hA]
    apply ENNReal.ofReal_le_ofReal
    let r := ‖x - rgIntegerDisplacement z‖
    let u := Real.sqrt r
    have hr : 0 ≤ r := norm_nonneg _
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    have hur : u ^ 2 = r := Real.sq_sqrt hr
    have hscale : Real.sqrt (s₀ * r) = Real.sqrt s₀ * u := by
      rw [Real.sqrt_mul hs₀.le]
    unfold referenceUV_steinerEdgeWeight
    rw [dist_eq_norm]
    change (1 + r) ^ 2 * Real.exp (2 * 0 * Real.sqrt r) ≤
      A * Real.exp (cS * Real.sqrt (s₀ * r))
    rw [← hur, Real.sqrt_sq_eq_abs, abs_of_nonneg hu]
    have hsquare : Real.sqrt (s₀ * u ^ 2) = Real.sqrt s₀ * u := by
      rw [Real.sqrt_mul hs₀.le, Real.sqrt_sq_eq_abs, abs_of_nonneg hu]
    rw [hsquare]
    change (1 + u ^ 2) ^ 2 * Real.exp (2 * 0 * u) ≤
      A * Real.exp (cS * (Real.sqrt s₀ * u))
    calc
      _ ≤ (A * Real.exp (β * u)) * Real.exp (β * u) := by
        exact mul_le_mul (referenceTorus_sq_one_add_sq_le_exp β hβ u hu)
          (Real.exp_le_exp.mpr (by rw [mul_zero, zero_mul]; exact mul_nonneg hβ.le hu))
          (by positivity) (by positivity)
      _ = A * Real.exp (cS * (Real.sqrt s₀ * u)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp [β]
        ring
  have hrow := hCirc s₀ d hs₀.le hsd hd hdpi cS (le_of_lt hcS) le_rfl x
  have hkernel (z : ℤ × ℤ) :
      (jetF54SamplingKernel G).kernel G.shell 0 (x - rgIntegerDisplacement z) =
        shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
          (x - rgIntegerDisplacement z) := rfl
  calc
    _ ≤ ∑' z : ℤ × ℤ, ENNReal.ofReal A *
        (‖(jetF54SamplingKernel G).kernel G.shell 0
          (x - rgIntegerDisplacement z)‖ₑ *
          ENNReal.ofReal (Real.exp (cS * Real.sqrt
            (s₀ * ‖x - rgIntegerDisplacement z‖)))) := by
      apply ENNReal.tsum_le_tsum
      intro z
      rw [hkernel z]
      calc
        _ ≤ (ENNReal.ofReal A * ENNReal.ofReal
            (Real.exp (cS * Real.sqrt (s₀ * ‖x - rgIntegerDisplacement z‖)))) *
            ‖shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
              (x - rgIntegerDisplacement z)‖ₑ :=
          mul_le_mul' (hweight z) le_rfl
        _ = _ := by ac_rfl
    _ = ENNReal.ofReal A * ∑' z : ℤ × ℤ,
        ‖(jetF54SamplingKernel G).kernel G.shell 0
          (x - rgIntegerDisplacement z)‖ₑ *
          ENNReal.ofReal (Real.exp (cS * Real.sqrt
            (s₀ * ‖x - rgIntegerDisplacement z‖))) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal CS := by
      apply mul_le_mul' le_rfl
      change (∑' z : ℤ × ℤ,
        ‖shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
          (x - rgIntegerDisplacement z)‖ₑ *
          ENNReal.ofReal (Real.exp (cS * Real.sqrt
            (s₀ * ‖x - rgIntegerDisplacement z‖)))) ≤ ENNReal.ofReal CS
      exact hrow
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity)]

/-- The inverse position chart of a selected chart has operator norm at most `L` once
`L ≥ 4 support / σ` (the proof of `markedUVRaw_selectedEquiv_norm_le` of
`W1MarkedRawSeedNormUniform`, which is private). -/
private theorem markedUVPieces_selectedEquiv_norm_le
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (σ : ℝ) (hσ : 0 < σ)
    (hSigma : σ = s.val / 2) (L : ℝ) (hL : 1 ≤ L)
    (hLratio : 4 * support / σ ≤ L) :
    ‖((nativeUVC3PositionEquiv (packet7C3Parameters (packet7C3SelectedChart P i))
      (packet7InitialRadius (packet7C3SelectedChart P i) / 2)
      (packet7C3PositionScale_pos (packet7C3SelectedChart P i))).symm).toContinuousLinearMap‖ ≤
        L := by
  let G := packet7C3SelectedChart P i
  let s₀ := packet7InitialRadius G / 2
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G) s₀
    (packet7C3PositionScale_pos G)).symm
  have hscale : infraredScale G.shell 0 = σ := by
    rw [packet7W4_selectedChart_infraredScale_zero P i]
    exact hSigma.symm
  apply ContinuousLinearMap.opNorm_le_bound _ (le_trans zero_le_one hL)
  intro x
  have hscaled : packet7C3ScaledPhysicalPosition G x = infraredScale G.shell 0 • e x := rfl
  have hpos := packet7W4_selectedChart_position_norm_le P i
  have hx : ‖packet7C3ScaledPhysicalPosition G x‖ ≤ (4 * support) * ‖x‖ :=
    (packet7C3ScaledPhysicalPosition G).toContinuousLinearMap.le_opNorm x |>.trans
      (mul_le_mul_of_nonneg_right hpos (norm_nonneg _))
  have hsx : ‖σ • e x‖ = σ * ‖e x‖ := by rw [norm_smul, Real.norm_of_nonneg hσ.le]
  rw [hscaled, hscale, hsx] at hx
  have hquot : ‖e x‖ ≤ (4 * support / σ) * ‖x‖ := by
    calc
      ‖e x‖ ≤ ((4 * support) * ‖x‖) / σ :=
        (le_div_iff₀ hσ).2 (by simpa [mul_comm] using hx)
      _ = (4 * support / σ) * ‖x‖ := by field_simp [hσ.ne']
  exact hquot.trans (mul_le_mul_of_nonneg_right hLratio (norm_nonneg _))

/-- The pieces of the raw marked seed of one colour have a finite shell-zero norm on a disc
common to all selected charts. -/
private theorem markedUVPieces_normAt_lt_top_colour
    (P : VacuumPacketOneMember W support s b) (w : ℤˣ) :
    ∃ d : ℝ, 0 < d ∧ ∀ (i : W.weights × DressedSourceParameter s.val b),
      ∀ g ∈ ball (0 : ℂ) d,
      (markedUVRead (packet7C3SelectedChart P i)
        (markedUVBare (packet7C3SelectedChart P i) w)).normAt 0 1
          (infraredScale (packet7C3SelectedChart P i).shell 0) < ⊤ ∧
      (∑' r : ℕ, (markedUVRead (packet7C3SelectedChart P i)
        (markedUVOrderMeasures (packet7C3SelectedChart P i) w
          (g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant : ℂ)) r)).normAt 0 1
          (infraredScale (packet7C3SelectedChart P i).shell 0)) < ⊤ := by
  classical
  let σ : ℝ := s.val / 2
  have hσ : 0 < σ := by dsimp [σ]; exact half_pos s.property
  let lo : ℝ := s.val / (4 * (1 + b * s.val))
  have hlo : 0 < lo := div_pos s.property
    (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg P.hb.le s.property.le)))
  let Kwidth : Set ℝ := Icc lo (1 / 2)
  have hKwidth : IsCompact Kwidth := isCompact_Icc
  have hKpos : Kwidth ⊆ Ioi 0 := fun _ hx => hlo.trans_le hx.1
  obtain ⟨CS, cS, hCS, hcS, hCirc⟩ := jetCircularSampling_row_bound
  let B0 : ℝ := (2 + 48 / (cS * Real.sqrt σ / 2) ^ 4) * CS
  have hB0 : 0 ≤ B0 := by positivity
  let L : ℝ := max 1 (4 * support / σ)
  have hL : 1 ≤ L := le_max_left _ _
  let a : ℝ := max 1 (σ * B0 / lo)
  have ha1 : 1 ≤ a := le_max_left _ _
  obtain ⟨κm, d, Cm, hκm, hd, hCm, hMass⟩ :=
    markedUVOrders_jointPlaneMass_degreePriced_uniform Kwidth hKwidth hKpos w a ha1
  refine ⟨d * s.val ^ 2, mul_pos hd (pow_pos s.property 2), ?_⟩
  intro i g hg
  let G := packet7C3SelectedChart P i
  have hscale : infraredScale G.shell 0 = σ := packet7W4_selectedChart_infraredScale_zero P i
  refine ⟨?_, ?_⟩
  · obtain ⟨d₀, hd₀, h₀⟩ := markedUVRaw_pieces_normAt_lt_top G w
    exact (h₀ 0 (mem_ball_self hd₀)).1
  · have hs0 : packet7InitialRadius G / 2 ∈ Icc lo (1 / 2) :=
      (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
    have hdisc := packet7W4_selectedChart_discriminant_ge P i
    have hdiscPos : 0 < (packet7C3Parameters G).discriminant :=
      (pow_pos s.property 2).trans_le hdisc
    have hu : ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖ ≤ d := by
      have hgn : ‖g‖ < d * s.val ^ 2 := mem_ball_zero_iff.mp hg
      rw [norm_div, Complex.norm_of_nonneg hdiscPos.le, div_le_iff₀ hdiscPos]
      exact hgn.le.trans (mul_le_mul_of_nonneg_left hdisc hd.le)
    have hLchart := markedUVPieces_selectedEquiv_norm_le P i σ hσ rfl L hL (le_max_right _ _)
    have hrow : ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ,
        ENNReal.ofReal (referenceUV_steinerEdgeWeight 0 x (rgIntegerDisplacement z)) *
          ‖(jetF54SamplingKernel G).kernel G.shell 0
            (x - rgIntegerDisplacement z)‖ₑ) ≤ ENNReal.ofReal B0 := by
      have h := markedUVPieces_f54Sampler_steinerRow G CS cS hcS hCirc
      simpa only [B0, hscale] using h
    have hExp : Real.sqrt L * 0 ≤ κm / 2 := by
      rw [mul_zero]; exact (half_pos hκm).le
    have hJet : (0 : ℝ) * Real.sqrt (infraredScale G.shell 0) ≤ 2 * 0 := by simp
    have ha : 1 * infraredScale G.shell 0 * B0 / (packet7InitialRadius G / 2) ≤ a := by
      rw [hscale, one_mul]
      have hnum : 0 ≤ σ * B0 := by positivity
      exact ((div_le_div_of_nonneg_left hnum hlo hs0.1).trans (le_max_right _ _))
    have hMassG := hMass G hs0 (g / ((packet7C3Parameters G).discriminant : ℂ)) hu
    have hord := markedUVOrders_normAt_tsum_le G w (g / ((packet7C3Parameters G).discriminant : ℂ))
      0 (κm / 2) 0 1 L B0 a Cm le_rfl le_rfl hL hLchart hExp hJet hB0 zero_le_one hrow ha hMassG
    refine hord.trans_lt ?_
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ENNReal.ofReal_lt_top) enorm_lt_top) ENNReal.ofReal_lt_top

/-- **Chart-uniform finiteness of the pieces of the raw marked seed.**  There is one coupling
radius `d`, depending only on the member `P`, such that for every selected chart, both marked
colours and every coupling in the disc of radius `d`, the bare contact read and the sum of the
order reads of the raw marked seed have a finite norm at the shell-zero scale with `κ = 0`, `ρ = 1`
(the chart-uniform form of `markedUVRaw_pieces_normAt_lt_top`). -/
theorem markedUVRaw_pieces_normAt_lt_top_uniform (P : VacuumPacketOneMember W support s b) :
    ∃ d : ℝ, 0 < d ∧ ∀ (w : ℤˣ) (i : W.weights × DressedSourceParameter s.val b),
      ∀ g ∈ ball (0 : ℂ) d,
      (markedUVRead (packet7C3SelectedChart P i)
        (markedUVBare (packet7C3SelectedChart P i) w)).normAt 0 1
          (infraredScale (packet7C3SelectedChart P i).shell 0) < ⊤ ∧
      (∑' r : ℕ, (markedUVRead (packet7C3SelectedChart P i)
        (markedUVOrderMeasures (packet7C3SelectedChart P i) w
          (g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant : ℂ)) r)).normAt 0 1
          (infraredScale (packet7C3SelectedChart P i).shell 0)) < ⊤ := by
  obtain ⟨d₁, hd₁, h₁⟩ := markedUVPieces_normAt_lt_top_colour P 1
  obtain ⟨d₂, hd₂, h₂⟩ := markedUVPieces_normAt_lt_top_colour P (-1)
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun w i g hg => ?_⟩
  rcases Int.units_eq_one_or w with rfl | rfl
  · exact h₁ i g (ball_subset_ball (min_le_left _ _) hg)
  · exact h₂ i g (ball_subset_ball (min_le_right _ _) hg)

/-- Exact momentum support of the raw marked seed from the finiteness of its two pieces (the
proof of `markedUVRaw_exactMomentumSupport`, with the finiteness as a hypothesis). -/
theorem markedUVRaw_exactMomentumSupport_of_pieces
    (G : AdaptedInfraredCutoffData) (w : ℤˣ) (g : ℂ)
    (hbare : (markedUVRead G (markedUVBare G w)).normAt 0 1 (infraredScale G.shell 0) < ⊤)
    (hord : (∑' r : ℕ, (markedUVRead G (markedUVOrderMeasures G w
      (g / ((packet7C3Parameters G).discriminant : ℂ)) r)).normAt 0 1
        (infraredScale G.shell 0)) < ⊤) :
    (markedUVRaw G g w).ExactMomentumSupport (jetEnlargedSamplingRadius G 0) := by
  have hσ : 0 < infraredScale G.shell 0 := div_pos G.shell.dStar.property (by positivity)
  rw [markedUVRaw_eq_bare_add]
  refine JetKernel.ExactMomentumSupport.add
    (markedUVRead_exactMomentumSupport G _ (fun f β => (markedUVBare_pinned G w f β).1)
      (fun f β => (markedUVBare_pinned G w f β).2) (markedUVBare_referenceFlavorNeutral G w))
    (JetKernel.ExactMomentumSupport.tsum_of_sum_normAt_lt_top _ le_rfl zero_lt_one hσ
      (fun r => markedUVRead_exactMomentumSupport G _
        (fun f β => (markedUVOrderMeasures_pinned G w _ r f β).1)
        (fun f β => (markedUVOrderMeasures_pinned G w _ r f β).2)
        (markedUVOrderMeasures_referenceFlavorNeutral G w _ r)) hord)
    hbare ((JetKernel.tsum_normAt_le _ 0 1 _).trans_lt hord) le_rfl zero_lt_one hσ

/-- **Chart-uniform exact momentum support of the raw marked seed.**  One coupling radius `d`
(depending only on the member) gives exact momentum support on the carrier of shell zero for the
raw marked seed of every selected chart and both colours (the chart-uniform form of
`markedUVRaw_exactMomentumSupport`). -/
theorem markedUVRaw_exactMomentumSupport_uniform (P : VacuumPacketOneMember W support s b) :
    ∃ d : ℝ, 0 < d ∧ ∀ (w : ℤˣ) (i : W.weights × DressedSourceParameter s.val b),
      ∀ g ∈ ball (0 : ℂ) d,
      (markedUVRaw (packet7C3SelectedChart P i) g w).ExactMomentumSupport
        (jetEnlargedSamplingRadius (packet7C3SelectedChart P i) 0) := by
  obtain ⟨d, hd, h⟩ := markedUVRaw_pieces_normAt_lt_top_uniform P
  exact ⟨d, hd, fun w i g hg =>
    markedUVRaw_exactMomentumSupport_of_pieces _ w g (h w i g hg).1 (h w i g hg).2⟩

/-- Chart-uniform exact momentum support of the normalized selected marked endpoint (the
chart-uniform form of `packet7C3SelectedMarkedUVEndpoint_exactMomentumSupport`). -/
theorem packet7C3SelectedMarkedUVEndpoint_exactMomentumSupport_uniform
    (P : VacuumPacketOneMember W support s b) :
    ∃ d : ℝ, 0 < d ∧ ∀ (w : ℤˣ) (i : W.weights × DressedSourceParameter s.val b),
      ∀ g ∈ ball (0 : ℂ) d,
      (packet7C3SelectedMarkedUVEndpoint (packet7C3SelectedChart P i) g w).ExactMomentumSupport
        (jetEnlargedSamplingRadius (packet7C3SelectedChart P i) 0) := by
  obtain ⟨d, hd, h⟩ := markedUVRaw_exactMomentumSupport_uniform P
  exact ⟨d, hd, fun w i g hg => (h w i g hg).smul _⟩

end TiltedIsing.Impl.Reference.Packet7R1
