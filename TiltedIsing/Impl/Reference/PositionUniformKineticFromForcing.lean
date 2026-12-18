-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionForcingConvolution
public import TiltedIsing.Impl.Reference.PositionUniformReceivingBounds
public import TiltedIsing.Impl.Reference.PositionPlaneTrack
import TiltedIsing.Impl.Reference.PositionOrdinaryUniformMaskedRows
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import Mathlib.Tactic

/-! # Uniform kinetic bounds from the geometric receiving budget -/

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The geometric comparison on a compact coupling disc gives the
masked receiving rows on its interior, and hence the positive-depth
kinetic bounds and vacuum guards on that same open disc. -/
theorem selectedPositionKinetic_bounds_and_vacua_of_threeQuarter_forcing
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ d : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < d ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (κ ρ r : ℝ), 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ → 0 < r → r ≤ d →
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      ∀ (u : ℂ → ℝ → NativePositionWords base.2) (v : ℂ → NativePositionWords base.2)
        (B : ℝ≥0∞) (a : ℝ), 0 < a → B + ENNReal.ofReal a ≤ ENNReal.ofReal (1/(2*θ)) →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
      let labels (j : ℕ) := (nativePositionTrackLabels base j).2
      let U g := nativePositionTorusTrack base D g 0 (u g)
      let Y g := nativePositionPlaneTrack base D g 1 0 (v g)
      let K := closedBall (0 : ℂ) r
      let Δ j L (g : K) := nativeJetFamilyMassAt ((labels j).degree 0) (T L) κ ρ (R j) (R j)
        ((labels j).directions 0) (U g.val j L 0 - Y g.val j 0)
      ∀ G : ℕ → ℝ → K → ℝ≥0∞,
      (∀ g ∈ K, ∀ j, ‖nativeStepRatio D g j‖ ≤ 1/2) →
      (∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) r, ∀ (hT : 0 < T L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
        let mask := nativeReceivingLowModeProjection c L 0
        (∀ X, read (mask X) = read X) →
        HasSum (fun l => read (nativePositionTorusTrackRow base D 0 L hT 0 (U g 0 L) l))
          (read (mask (nativePositionTorusTrackTarget D g 1 0 0 L 0)))) →
      (∀ g ∈ K, ∀ j, nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ (R j) (R j)
        ((labels j).directions 0) (Y g j 0) ≤ B) →
      (∀ j ε, 0 < ε → ∀ᶠ L in atTop, ∀ g, Δ j L g ≤ ε) →
      (∀ j ε, 0 < ε → ∀ᶠ L in atTop, ∀ g, G j L g ≤ ε) →
      (∀ j, ∀ᶠ L in atTop, ∀ g, Δ (j+1) L g ≤ ENNReal.ofReal (decay (3/4)) * Δ j L g + G j L g) →
      ∀ j, ∃ M ≥ 0, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) r,
        nativeReceivingVacuum D g L j ≠ 0 ∧
        ‖nativeKineticTestTwo c L
          (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g (j+1) L)‖ ≤ M := by
  obtain ⟨θR, ΓR, κR, dR, hθR, hΓR, hκR, hdR, hRows⟩ :=
    selectedPositionOrdinaryTrack_uniformRows_of_uniformMass P
  obtain ⟨θK, ΓK, κK, dK, hθK, hΓK, hκK, hdK, hKinetic⟩ :=
    selectedPositionKinetic_bounds_and_vacua_of_uniformReceivingRows P
  let θ := max θR θK
  let Γ := max ΓR ΓK
  have hθ : 0 < θ := hθR.trans_le (le_max_left ..)
  refine ⟨θ, Γ, min κR κK, min dR dK, hθ, hΓR.trans (le_max_left ..), lt_min hκR hκK,
    lt_min hdR hdK, ?_⟩
  intro i base κ ρ r hκ hCap hρ hr hDisc hBase u v B a ha hAct
    D c T R labels U Y K Δ G hRatio hSeed hPlane hUniform hForcing hStep j
  have hDegree' (G : ℝ) (hG : G ≤ Γ) : 20 * Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρ
  have hRatio' g (hg : g ∈ ball (0 : ℂ) r) k := hRatio g (ball_subset_closedBall hg) k
  have hMass k : ∀ᶠ L in atTop, ∀ g ∈ ball (0 : ℂ) r,
      ENNReal.ofReal θ * nativeJetFamilyMassAt ((labels k).degree 0) (T L) κ ρ (R k) (R k)
        ((labels k).directions 0) (U g k L 0) ≤ (2 : ℝ≥0∞)⁻¹ := by
    obtain ⟨L₀, hL₀⟩ := eventually_torus_mass_le_of_threeQuarter_comparison
      (G := K) (fun j => (labels j).degree 0) (fun j l => ⟨.inl ⟨0, (labels j).positive 0 l⟩⟩)
      (fun j => (labels j).directions 0) T κ ρ hκ.le R
      (fun j L g => U g.val j L 0) (fun j g => Y g.val j 0) B (fun g j => hPlane g.val g.property j)
      G hUniform hForcing hStep a ha k
    filter_upwards [eventually_ge_atTop L₀] with L hL g hg
    calc
      _ ≤ ENNReal.ofReal θ * (B + ENNReal.ofReal a) :=
        mul_le_mul' le_rfl (hL₀ L hL ⟨g, ball_subset_closedBall hg⟩ k le_rfl)
      _ ≤ ENNReal.ofReal θ * ENNReal.ofReal (1/(2*θ)) := mul_le_mul' le_rfl hAct
      _ = ENNReal.ofReal (1/2 : ℝ) := by
        rw [← ENNReal.ofReal_mul hθ.le]
        congr 1
        field_simp
      _ = _ := by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hMass' (θ' : ℝ) (hθ' : θ' ≤ θ) k :
      ∀ᶠ L in atTop, ∀ g ∈ ball (0 : ℂ) r,
      ENNReal.ofReal θ' * nativeJetFamilyMassAt ((labels k).degree 0) (T L) κ ρ (R k) (R k)
        ((labels k).directions 0) (U g k L 0) ≤ (2 : ℝ≥0∞)⁻¹ :=
    (hMass k).mono fun _ h g hg => (mul_le_mul' (ENNReal.ofReal_le_ofReal hθ') le_rfl).trans (h g hg)
  have hPrepared := hRows i base u r κ ρ (hDisc.trans (min_le_left ..)) hκ
    (hCap.trans (min_le_left ..)) (hDegree' ΓR (le_max_left ..)) hBase
    (fun k g hg => hRatio' g hg k) hSeed (hMass' θR (le_max_left ..))
  have hInput := hKinetic r hr (hDisc.trans (min_le_right ..)) κ ρ hκ (hCap.trans (min_le_right ..))
    (hDegree' ΓK (le_max_right ..)) i (fun k g hg => hRatio' g hg k)
  obtain ⟨M, hM, hOut⟩ := hInput (fun k => by
    filter_upwards [hPrepared k, hMass' θK (le_max_right ..) k] with L hL hM g hg hT
    refine ⟨nativePositionTrackLabels base k, U g k L,
      nativePositionTrackLabels_directions_length_le_two base hBase k, (hL g hg).1 hT, ?_⟩
    have hPos : 0 < R k*T L := mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) hT
    have h := hM g hg
    simp only [nativeJetFamilyMassAt, dite_eq_left hPos] at h
    exact h) j
  exact ⟨M, hM, hOut.mono fun _ h g hg => ⟨(h g hg).2 j le_rfl, (h g hg).1⟩⟩

end TiltedIsing.Impl.Reference.Packet7R1
