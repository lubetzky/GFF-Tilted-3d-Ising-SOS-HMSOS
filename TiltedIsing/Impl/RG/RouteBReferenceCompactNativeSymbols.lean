-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCanonicalNativeTracks
public import TiltedIsing.Impl.RG.RouteBReferenceCompactOrdinarySymbol
import TiltedIsing.Impl.Reference.W4B1SlopeLocal
import TiltedIsing.Impl.Reference.W4FirstSuccessorNeutral
import TiltedIsing.Impl.Reference.W4SelectedUVFamilyTransfer

/-! # Native receiving tracks on the sampled compact ordinary bulk -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem compactNative_activity_of_mass {E : ℝ≥0∞} {θ B t : ℝ}
    (hθ : 0 < θ) (hB : 0 < B)
    (hm : E ≤ ENNReal.ofReal (B * t)) (hsmall : t ≤ (1/2 / θ) / B) :
    E < ⊤ ∧ ENNReal.ofReal θ * E ≤ 1/2 := by
  refine ⟨hm.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  calc
    ENNReal.ofReal θ * E ≤ ENNReal.ofReal θ * ENNReal.ofReal (B * t) := by gcongr
    _ ≤ 1/2 := ?_
  rw [← ENNReal.ofReal_mul hθ.le]
  have hb : B * t ≤ 1/2 / θ := by
    rw [mul_comm]
    exact (le_div_iff₀ hB).mp hsmall
  have hp : θ * (B * t) ≤ 1/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hθ).mp hb
  exact (ENNReal.ofReal_le_ofReal hp).trans (by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp)

private theorem compactNative_symbol_price {Γ a ρ : ℝ} (hΓ : 1 ≤ Γ) (ha : 0 < a)
    (hρ : 20 * Real.sqrt ((a + 4 * Real.sqrt Γ)^2) ≤ ρ) :
    a + 4 * Real.sqrt Γ ≤ ρ ∧ a + ρ/4 ≤ ρ ∧ Γ ≤ (ρ/4)^2 := by
  have ht : 0 ≤ a + 4 * Real.sqrt Γ := by positivity
  rw [Real.sqrt_sq ht] at hρ
  have hs := Real.sqrt_nonneg Γ
  refine ⟨by linarith, by linarith, ?_⟩
  have hle : Real.sqrt Γ ≤ ρ/4 := by linarith
  simpa only [Real.sq_sqrt (zero_le_one.trans hΓ)] using pow_le_pow_left₀ hs hle 2

/-- The two native incoming marked tracks share the ordinary plane
words whose tested symbols agree with the supplied sampled bulk. -/
theorem routeB_selectedCanonicalNativeTracks_of_compactBounds
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ G cap : ℝ, 0 < cap →
      ∃ δ κ ρ B : ℝ, 0 < δ ∧ 0 < κ ∧ κ ≤ cap ∧ 1 ≤ ρ ∧ 20 * Real.sqrt G ≤ ρ ∧ 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
      let D := packet7C3SelectedChart P i
      let z := nativeStepRatio D g
      let bulkAt := bulk D (selectedOrdinaryUVEndpoint P i) g
      let base := nativePositionOrdinaryTrackSeedLabels
      let V := selectedOrdinaryUVSeedWords P i g
      ∀ C : JetFlowConstants, 50 * Real.sqrt C.cΓ ≤ C.ρ →
        (∀ j, let σ := infraredScale D.shell j
          ‖z j‖ ≤ 1/201 ∧ nativeDivisor D g j ≠ 0 ∧ ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16 ∧
          SourceRGShellBounds D j C.κ C.c₁ C.cΓ (criticalComplexShells D z true j) ∧
          (bulkAt j).FiniteAt C.κ C.ρ σ ∧
          (C.c₁ / C.cΓ) * ((bulkAt j).normAt C.κ C.ρ σ).toReal ≤ 1/2) →
        ∃ U : ℝ → NativePositionWords base.2,
          (∀ j, routeB_nativeOrdinaryTrackAt D g κ ρ B U V j) ∧
          (∀ (w : ℤˣ) j, routeB_nativeRestoredTrackAt D g w κ ρ V j) ∧
          (∀ j l, PlaneFlavourNeutral D ((nativePositionTrackLabels base j).2.colors 0 l) ∨
            nativePositionPlaneTrack base D g 1 0 V j 0 l = 0) ∧
          ∀ j, let L := (nativePositionTrackLabels base j).2
            PlaneLeafSymbolInv D (L.degree 0) (L.colors 0) (L.directions 0)
              (nativePositionPlaneTrack base D g 1 0 V j 0) j
              (fun n => (packet7C3SeedPhysicalFactor D n : ℂ)) (bulkAt j) := by
  obtain ⟨S₀, hS₀, hTracks⟩ :=
    routeB_selectedCanonicalNativeTracks_of_proposition10 support hsupport hPrinted
  obtain ⟨S₁, hS₁, hBase⟩ := packet7W4_B1_small support 1 hsupport one_pos
  obtain ⟨S₂, hS₂, hSupport⟩ := selectedOrdinaryUVSeed_exactMomentumSupport support 1 hsupport one_pos
  refine ⟨min S₀ (min S₁ S₂), lt_min hS₀ (lt_min hS₁ hS₂), ?_⟩
  intro W b s P hs G cap hcap
  obtain ⟨θ, Γ, capS, a, hθ, hΓ, hcapS, ha, hSymbol⟩ :=
    routeB_selectedOrdinaryTrack_symbol_of_compactBounds P
  let M := (a + 4 * Real.sqrt Γ)^2
  obtain ⟨δ₀, κ, ρ, B, hd₀, hκ, hκcap, hρ, hGram, hB, hTrack⟩ :=
    hTracks P (hs.trans (min_le_left ..)) (max G M) (min cap capS) (lt_min hcap hcapS)
  obtain ⟨δ₁, hd₁, hSeed⟩ := hBase W s b P (hs.trans ((min_le_right S₀ _).trans (min_le_left ..)))
  obtain ⟨_, δ₂, _, _, hd₂, _, hSupp⟩ :=
    hSupport W s b P (hs.trans ((min_le_right S₀ _).trans (min_le_right ..)))
  have hPrice {H : ℝ} (h : H ≤ max G M) : 20 * Real.sqrt H ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num)).trans hGram
  obtain ⟨hA, hA4, hΓ4⟩ := compactNative_symbol_price hΓ ha (hPrice (le_max_right ..))
  refine ⟨min (min δ₀ (min δ₁ δ₂)) ((1/2 / θ) / B), κ, ρ, B,
    lt_min (lt_min hd₀ (lt_min hd₁ hd₂)) (by positivity), hκ,
    hκcap.trans (min_le_left ..), hρ, hPrice (le_max_left ..), hB, ?_⟩
  intro i g hg D z bulkAt base V C hGramC hBounds
  simp only [lt_min_iff] at hg
  obtain ⟨U, hOrd, hMarked, hNeutral⟩ := hTrack i g hg.1.1 (fun j => (hBounds j).1)
  have hExact := (hSupp i g hg.1.2.2.le).2.2.1
  rw [← nativeStepRatio_zero_eq] at hExact
  refine ⟨U, hOrd, hMarked, hNeutral, ?_⟩
  exact hSymbol i g κ ρ C hκ (hκcap.trans (min_le_right ..)) (zero_lt_one.trans_le hρ)
    hA hA4 hΓ4 hGramC hBounds hExact
    (fun j => compactNative_activity_of_mass hθ hB (hOrd j).2.1 hg.2.le)
    hNeutral (hSeed i g hg.1.2.1.le)

end TiltedIsing.Impl.Reference.Packet7R1
