-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRootedPositiveFibre
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedMixedPositive
import TiltedIsing.Impl.RG.RouteBReferenceSelectedPositiveSpatial
import TiltedIsing.Impl.RG.RouteBReferenceSelectedPositiveMarkedRows
import TiltedIsing.Impl.Reference.W4B1SlopeLocal
import TiltedIsing.Impl.Reference.W4FirstSuccessorNeutral
import TiltedIsing.Impl.Reference.W4FirstShellAnalyticData
import TiltedIsing.Impl.Reference.W4MarkedRowIdentity

/-! # The signed positive-order fibre on the selected shell-zero words -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem rootedPositiveFibre_of_sectorRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
    (g : ℂ) (r : ℕ) (hr : 0 < r) (t : Fin 2)
    {I : Fin 2 → Type} [∀ m, Countable (I m)] (L : NativePositionWordLabels I)
    (U : NativePositionWords L) (a : I 1 → ℂ) :
    let D := packet7C3SelectedChart P i
    let G := sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true 0)
    let α : Fin 2 → Fin 4 := ![jetBlackLabel t, jetWhiteLabel t]
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D t)
    let amp := routeBSelectedPositiveAmplitude D
    let Y (l : I 1) :=
      (a l * (nativeDivisor D g 0)⁻¹^(L.degree 1 l / 2)) •
        (U 1 l).map (fermionRestrict (L.degree 1 l) 1)
    ‖nativeStepRatio D g 0‖ ≤ 1/2 → nativeDivisor D g 1 ≠ 0 →
    ∀ {κ ρ σ c₁ cΓ : ℝ} (C : JetKernelTreeShellControl G κ σ c₁ cΓ)
      (J B : JetKernel D.shell.p), 0 < κ → 0 < ρ → J.FiniteAt κ ρ σ → B.FiniteAt κ ρ σ →
    J.ExactMomentumSupport (jetEnlargedSamplingRadius D 0) →
    B.ExactMomentumSupport (jetEnlargedSamplingRadius D 0) →
    J.ReferenceFlavorNeutral → B.ReferenceFlavorNeutral →
    PlaneLeafSymbolInv D (L.degree 1) (L.colors 1) (L.directions 1) Y 0
      (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) J →
    PlaneLeafSymbolInv D (L.degree 0) (L.colors 0) (L.directions 0) (U 0) 0
      (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) B →
    PlaneLabelSizeData D (L.degree 1) (L.directions 1) Y (2 * infraredScale D.shell 0) →
    PlaneLabelSizeData D (L.degree 0) (L.directions 0) (U 0) (2 * infraredScale D.shell 0) →
    (∀ l, PlaneFlavourNeutral D (L.colors 1 l) ∨ Y l = 0) →
    (∀ l, PlaneFlavourNeutral D (L.colors 0 l) ∨ U 0 l = 0) →
    (∀ m l k, (L.directions m l k).length ≤ 2) →
    ∀ η : ℝ, 0 < η → (∀ m l, (∫⁻ x, referencePlanar_steinerWeight η x ∂(U m l).variation) < ⊤) →
    Summable (fun p => routeBRootedPositiveTest L U D g w 0 r amp (fun z => ‖a p.1 * z‖) p) →
    HasSum (fun p => (-(nativeDivisor D g 1 * a p.1)) * routeBRootedPositiveTest L U D g w 0 r amp id p)
      ((r.factorial : ℂ)⁻¹ * wickFibreValue G (markedKernel J B) α 0 r) := by
  intro D G α w amp Y hz hd κ ρ σ c₁ cΓ C J B hκ hρ hJ hB hSuppJ hSuppB hNeuJ hNeuB
    hInvJ hInvB hSizeJ hSizeB hFlavorJ hFlavorB hDirs η hη hMass hAbs
  have hMap (l : I 0) : (U 0 l).map (fermionRestrict (L.degree 0 l) 0) = U 0 l :=
    VectorMeasure.map_fermionRestrict_zero (U 0 l)
  refine routeB_rootedPositiveFibre_hasSum_of_matchedRows P i g 0 r hr t L U a hz hd C J B
    hκ hρ (Fin.cases hJ fun _ => hB) (Fin.cases hSuppJ fun _ => hSuppB) (Fin.cases hNeuJ fun _ => hNeuB)
    ?_ ?_ ?_ hDirs η hη (by simpa only [pow_zero, inv_one, one_smul] using hMass) hAbs
  · intro v
    refine Fin.cases hInvJ (fun k => ?_) v
    change PlaneLeafSymbolInv D (L.degree 0) (L.colors 0) (L.directions 0)
      (fun l => ((1 : ℂ) * (1 : ℂ)^(L.degree 0 l / 2)) •
        (U 0 l).map (fermionRestrict (L.degree 0 l) 0))
      0 (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) B
    simpa only [one_pow, mul_one, one_smul, hMap] using hInvB
  · intro v
    refine Fin.cases hSizeJ (fun k => ?_) v
    change PlaneLabelSizeData D (L.degree 0) (L.directions 0)
      (fun l => ((1 : ℂ) * (1 : ℂ)^(L.degree 0 l / 2)) •
        (U 0 l).map (fermionRestrict (L.degree 0 l) 0)) (2 * infraredScale D.shell 0)
    simpa only [one_pow, mul_one, one_smul, hMap] using hSizeB
  · intro v
    refine Fin.cases hFlavorJ (fun k => ?_) v
    change ∀ l, PlaneFlavourNeutral D (L.colors 0 l) ∨
      ((1 : ℂ) * (1 : ℂ)^(L.degree 0 l / 2)) •
        (U 0 l).map (fermionRestrict (L.degree 0 l) 0) = 0
    simpa only [one_pow, mul_one, one_smul, hMap] using hFlavorB

/-- The signed rooted fibre on the actual UV words uses the matched
zero-transfer marked marginal and the selected prepared ordinary kernel. -/
theorem routeB_selectedUVPositiveFibre_hasSum_of_matchedMarginal
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
        ∀ (r : ℕ) (hr : 0 < r) (t : Fin 2) (weight : Bool → ℂ),
        let D := packet7C3SelectedChart P i
        let u (χ : Bool) : ℤˣ := if χ then 1 else -1
        let L := routeBMixedRootLabels (fun χ => routeBSelectedPositiveColumnLabels D (u χ))
        let U := routeBMixedRootWords (fun χ => routeBSelectedPositiveColumnWords P i g (u χ))
        let B := (bulk D (selectedOrdinaryUVEndpoint P i) g 0)
        let G := sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true 0)
        let α : Fin 2 → Fin 4 := ![jetBlackLabel t, jetWhiteLabel t]
        let w := packet7C3Chirality (referenceLatticeOrientedFlavor D t)
        let amp := routeBSelectedPositiveAmplitude D
        let Y (l : Bool × MarkedUVPositionIndex 1) :=
          (weight l.1 * (nativeDivisor D g 0)⁻¹^(L.degree 1 l / 2)) •
            (U 1 l).map (fermionRestrict (L.degree 1 l) 1)
        ‖nativeStepRatio D g 0‖ ≤ 1/201 → nativeDivisor D g 1 ≠ 0 →
        ∀ {κ ρ σ c₁ cΓ : ℝ} (C : JetKernelTreeShellControl G κ σ c₁ cΓ) (J : JetKernel D.shell.p),
        0 < κ → 0 < ρ → J.FiniteAt κ ρ σ → B.FiniteAt κ ρ σ →
        J.ExactMomentumSupport (jetEnlargedSamplingRadius D 0) →
        B.ExactMomentumSupport (jetEnlargedSamplingRadius D 0) →
        J.ReferenceFlavorNeutral → B.ReferenceFlavorNeutral →
        PlaneLeafSymbolInv D (L.degree 1) (L.colors 1) (L.directions 1) Y 0
          (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) J →
        Summable (fun p => routeBRootedPositiveTest L U D g w 0 r amp
          (fun z => ‖weight p.1.1 * z‖) p) →
        HasSum (fun p => (-(nativeDivisor D g 1 * weight p.1.1)) *
          routeBRootedPositiveTest L U D g w 0 r amp id p)
          ((r.factorial : ℂ)⁻¹ * wickFibreValue G (markedKernel J B) α 0 r) := by
  obtain ⟨S₀, hS₀, hInv⟩ := packet7W4_B1_small support 1 hsupport one_pos
  obtain ⟨S₁, hS₁, hSize⟩ := selectedSeedWords_sizeData_small support hsupport
  refine ⟨min S₀ S₁, lt_min hS₀ hS₁, ?_⟩
  intro W b s P hs
  obtain ⟨d₀, hd₀, hO⟩ := hInv W s b P (hs.trans (min_le_left ..))
  obtain ⟨d₁, hd₁, hSizeO⟩ := hSize W s b P (hs.trans (min_le_right ..))
  obtain ⟨d₂, hd₂, hSizeM⟩ := routeB_selectedUVPositiveMarkedRows_sizeData P
  obtain ⟨η, d₃, hη, hd₃, hWind⟩ := routeB_selectedUVPositiveWords_spatialMass_lt_top P
  refine ⟨min (min d₀ d₁) (min d₂ d₃), lt_min (lt_min hd₀ hd₁) (lt_min hd₂ hd₃), ?_⟩
  intro i g hg r hr t weight D u L U B G α w amp Y hz hdiv κ ρ σ c₁ cΓ C J
    hκ hρ hJ hB hSuppJ hSuppB hNeuJ hNeuB hInvJ hAbs
  have h0 := hO i g (hg.le.trans ((min_le_left ..).trans (min_le_left ..)))
  have h1 := (hSizeO i g (hg.le.trans ((min_le_left ..).trans (min_le_right ..)))).1
  obtain ⟨h2, hNeu2⟩ := hSizeM i g
    (hg.trans_le ((min_le_right ..).trans (min_le_left ..))) weight hz
  have h3 := hWind i g (hg.trans_le ((min_le_right ..).trans (min_le_right ..)))
  have hNeu0 := selectedOrdinaryUVSeedWords_planeRowsNeutral P i g 0
  let countableSectors : ∀ m : Fin 2, Countable
      (nativeColumnSectorIndex NativeCenteredZeroIndex (Bool × MarkedUVPositionIndex 1) m) :=
    Fin.cases (inferInstance : Countable NativeCenteredZeroIndex)
      (fun _ => inferInstance : ∀ _ : Fin 1, Countable (Bool × MarkedUVPositionIndex 1))
  have hOrdWords (l : NativeCenteredZeroIndex) : U 0 l = selectedOrdinaryUVSeedWords P i g 0 l :=
    routeBSelectedPositiveColumnWord_zero P i g (u false) l
  have hOrdEq : U 0 = selectedOrdinaryUVSeedWords P i g 0 := funext hOrdWords
  have hRoot (l : Bool × MarkedUVPositionIndex 1) : U 1 l = markedUVPositionSeed D g (u l.1) 1 l.2 := by
    rcases l with ⟨χ, l⟩
    rfl
  have hRootEq : U 1 = fun l : Bool × MarkedUVPositionIndex 1 =>
      markedUVPositionSeed D g (u l.1) 1 l.2 := funext hRoot
  simp only [← hOrdEq] at h0 h1 hNeu0
  refine rootedPositiveFibre_of_sectorRows P i g r hr t
    (I := nativeColumnSectorIndex NativeCenteredZeroIndex (Bool × MarkedUVPositionIndex 1)) L U
    (fun l => weight l.1) (hz.trans (by norm_num)) hdiv C J B hκ hρ hJ hB hSuppJ hSuppB
    hNeuJ hNeuB hInvJ h0 ?_ h1 ?_ ?_ ?_ η hη ?_ hAbs
  · change PlaneLabelSizeData D (L.degree 1) (L.directions 1) Y (2 * infraredScale D.shell 0)
    dsimp only [Y]
    rw [hRootEq]
    change PlaneLabelSizeData D
      (fun l : Bool × MarkedUVPositionIndex 1 => (markedUVPositionLabels D (u l.1)).degree 1 l.2)
      (fun l => (markedUVPositionLabels D (u l.1)).directions 1 l.2)
      (fun l => (weight l.1 * (nativeDivisor D g 0)⁻¹^((markedUVPositionLabels D (u l.1)).degree 1 l.2 / 2)) •
        (markedUVPositionSeed D g (u l.1) 1 l.2).map
          (fermionRestrict ((markedUVPositionLabels D (u l.1)).degree 1 l.2) 1))
      (2 * infraredScale D.shell 0)
    simpa only [VectorMeasure.map_smul] using h2
  · intro l
    change PlaneFlavourNeutral D (L.colors 1 l) ∨ Y l = 0
    dsimp only [Y]
    rw [hRoot l]
    change PlaneFlavourNeutral D ((markedUVPositionLabels D (u l.1)).colors 1 l.2) ∨
      (weight l.1 * (nativeDivisor D g 0)⁻¹^((markedUVPositionLabels D (u l.1)).degree 1 l.2 / 2)) •
        (markedUVPositionSeed D g (u l.1) 1 l.2).map
          (fermionRestrict ((markedUVPositionLabels D (u l.1)).degree 1 l.2) 1) = 0
    simpa only [VectorMeasure.map_smul] using hNeu2 l
  · exact hNeu0
  · intro m
    refine Fin.cases (fun _ _ => Nat.zero_le _) ?_ m
    intro j
    obtain rfl : j = 0 := Fin.eq_zero j
    exact fun _ _ => Nat.zero_le _
  · intro m
    refine Fin.cases ?_ ?_ m
    · intro l
      have hOrd : (∫⁻ x, referencePlanar_steinerWeight η x
          ∂(selectedOrdinaryUVSeedWords P i g 0 l).variation) < ⊤ := h3 1 0 l
      exact (hOrdWords l).symm ▸ hOrd
    · intro j
      obtain rfl : j = 0 := Fin.eq_zero j
      intro l
      have hMark : (∫⁻ x, referencePlanar_steinerWeight η x
          ∂(markedUVPositionSeed D g (u l.1) 1 l.2).variation) < ⊤ := h3 (u l.1) 1 l.2
      exact (hRoot l).symm ▸ hMark

end TiltedIsing.Impl.Reference.Packet7R1
