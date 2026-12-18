-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryTrackForcingStep
public import TiltedIsing.Impl.Reference.PositionUniformKineticFromForcing
import Mathlib.Tactic

/-! # Kinetic and vacuum bounds on the matched tracks -/

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The shared contact identification and frozen-input forcing yield
the uniform positive-depth bounds with the original matched seed. -/
theorem selectedPositionKinetic_bounds_and_vacua_of_matched_forcing
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ d : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < d ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (κ ρ r a : ℝ), 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ → 0 < r → r ≤ d → 0 < a →
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      ENNReal.ofReal (512*Γ/ρ^2*nativePositionTorusTrimCost κ) ≤ 1/25 →
      ENNReal.ofReal (a+a+a) ≤ ENNReal.ofReal (1/(2*θ)) →
      320 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * ENNReal.ofReal θ *
        ENNReal.ofReal (a+a+a) ≤ 1/25 →
      ∀ (u : ℂ → ℝ → NativePositionWords base.2) (v : ℂ → NativePositionWords base.2),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
      let labels (j : ℕ) := (nativePositionTrackLabels base j).2
      let U g := nativePositionTorusTrack base D g 0 (u g)
      let Y g := nativePositionPlaneTrack base D g 1 0 (v g)
      let K := closedBall (0 : ℂ) r
      let signed j g m l :=
        nativePositionShellTaylorContacts (labels j) (nativePositionShellGeometryP D g j)
          nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) (Y g j) m l -
        nativePositionKineticContacts D g (j+1) m l
      let forcing j L g (h : 0 < T L) :=
        haveI : Fact (0 < T L) := ⟨h⟩
        haveI : Fact (0 < R j*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) h⟩
        let out := nativePositionShellWordLabels (labels j) nativePositionLocalWordLabels
        nativeJetFamilyMassAt (out.degree 0) (T L) κ ρ (R j/2) (R j/2) (out.directions 0)
          (nativePositionShellRowsT_withContacts (labels j) D g j L (Y g j) 0 -
            nativePositionShellRowsP (labels j) nativePositionLocalWordLabels D g j (Y g j) (signed j g) 0)
      (∀ g ∈ K, ∀ j, ‖nativeStepRatio D g j‖ ≤ 1/201) →
      (∀ g ∈ K, ∀ j l, signed j g 0 l = nativePositionPrescribedContacts D g 1 (j+1) 0 l) →
      (∀ g ∈ K, ∀ j, nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ (R j) (R j)
        ((labels j).directions 0) (Y g j 0) ≤ ENNReal.ofReal a) →
      (∀ ε > (0 : ℝ≥0∞), ∀ᶠ L in atTop, ∀ g ∈ K,
        nativeJetFamilyMassAt (base.2.degree 0) (T L) κ ρ 1 1 (base.2.directions 0)
          (u g L 0 - v g 0) ≤ ε) →
      (∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) r, ∀ (hT : 0 < T L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
        let mask := nativeReceivingLowModeProjection c L 0
        (∀ X, read (mask X) = read X) →
        HasSum (fun l => read (nativePositionTorusTrackRow base D 0 L hT 0 (U g 0 L) l))
          (read (mask (nativePositionTorusTrackTarget D g 1 0 0 L 0)))) →
      (∀ j ε, 0 < ε → ∀ᶠ L in atTop, ∀ g ∈ K, ∀ hT : 0 < T L, forcing j L g hT ≤ ε) →
      ∀ j, ∃ M ≥ 0, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) r,
        nativeReceivingVacuum D g L j ≠ 0 ∧
        ‖nativeKineticTestTwo c L
          (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g (j+1) L)‖ ≤ M := by
  obtain ⟨θC, ΓC, κC, hθC, hΓC, hκC, hCompare⟩ :=
    selectedPositionOrdinaryTracks_uniformComparison_of_forcing P
  obtain ⟨θK, ΓK, κK, d, hθK, hΓK, hκK, hd, hKinetic⟩ :=
    selectedPositionKinetic_bounds_and_vacua_of_threeQuarter_forcing P
  let θ := max θC θK
  let Γ := max ΓC ΓK
  refine ⟨θ, Γ, min κC κK, d, hθC.trans_le (le_max_left ..), hΓC.trans (le_max_left ..),
    lt_min hκC hκK, hd, ?_⟩
  intro i base κ ρ r a hκ hCap hρ hr hDisc ha hDirs hTrim hMass hConn u v
    D c T R labels U Y K signed forcing hRatio hContacts hPlane hSeed hRows hForce
  have hDegree (G : ℝ) (hG : G ≤ Γ) : 20 * Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρ
  have hMass' (θ' : ℝ) (hθ' : 0 < θ') (hθ'θ : θ' ≤ θ) :
      ENNReal.ofReal (a+a+a) ≤ ENNReal.ofReal (1/(2*θ')) :=
    hMass.trans (ENNReal.ofReal_le_ofReal
      (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hθ'θ (by norm_num))))
  have hSum : ENNReal.ofReal a + ENNReal.ofReal a + ENNReal.ofReal a = ENNReal.ofReal (a+a+a) := by
    rw [← ENNReal.ofReal_add ha.le ha.le, ← ENNReal.ofReal_add (by positivity) ha.le]
  have hComp := hCompare i base κ ρ hκ (hCap.trans (min_le_left ..)) (hDegree ΓC (le_max_left ..)) hDirs
    K (fun g => u g.val) (fun g => v g.val) (ENNReal.ofReal a) (ENNReal.ofReal a)
    (ENNReal.ofReal_pos.mpr ha) (hSum.trans_le (hMass' θC hθC (le_max_left ..)))
    (fun g => hRatio g.val g.property) (fun g => hContacts g.val g.property) (fun g => hPlane g.val g.property)
    (fun ε hε => (hSeed ε hε).mono fun L hL g => by
      simp only [nativePositionTrackLabels, pow_zero, inv_one, nativePositionTorusTrack, nativeJetRecursiveTrack,
        nativePositionPlaneTrack]
      exact hL g.val g.property)
    (fun j ε hε => (hForce j ε hε).mono fun L hL g => by
      dsimp only
      split
      · rename_i h
        exact hL g.val g.property h
      · exact zero_le)
  have hcT : 0 ≤ nativePositionTorusTrimCost κ := by unfold nativePositionTorusTrimCost; positivity
  have hTrim' : ENNReal.ofReal (512*ΓC/ρ^2*nativePositionTorusTrimCost κ) ≤ 1/25 := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hTrim
    gcongr
    exact le_max_left _ _
  have hConn' : 320 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * ENNReal.ofReal θC *
      (ENNReal.ofReal a + ENNReal.ofReal a + ENNReal.ofReal a) ≤ 1/25 := by
    rw [hSum]
    exact (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (le_max_left ..))) le_rfl).trans hConn
  obtain ⟨G, hG, hStep⟩ := hComp.2 hTrim' hConn'
  have hAct : ENNReal.ofReal a + ENNReal.ofReal a ≤ ENNReal.ofReal (1/(2*θK)) :=
    le_self_add.trans (hSum.trans_le (hMass' θK hθK (le_max_right ..)))
  exact hKinetic i base κ ρ r hκ (hCap.trans (min_le_right ..)) (hDegree ΓK (le_max_right ..)) hr hDisc hDirs
    u v (ENNReal.ofReal a) a ha hAct G (fun g hg j => (hRatio g hg j).trans (by norm_num)) hRows
    hPlane hComp.1 hG hStep

end TiltedIsing.Impl.Reference.Packet7R1
