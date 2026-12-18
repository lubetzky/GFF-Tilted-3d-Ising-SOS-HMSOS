-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingUnaryFibre
public import TiltedIsing.Impl.RG.RouteBReferenceNativeTrackUnary

/-! # Comparing the proper unary terms on the two native receiving columns -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- The proper unary limit on the two native tracks is the signed
zero-order Wick read of the matched sampled marked marginal. -/
theorem routeB_receivingUnary_tendsto_of_matchedRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ cap : ℝ, 0 < cap ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (t : Fin 2)
      (B₀ κ ρ : ℝ) (x y : ℂ),
      0 < κ → κ ≤ cap → 0 < ρ → 20 * Real.sqrt Γ ≤ ρ →
    let D := packet7C3SelectedChart P i
    let d := nativeDivisor D g (j+1)
    let z := nativeStepRatio D g
    let G := sourceRGShellPairing D (criticalComplexShells D z true j)
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D t)
    let α : Fin 2 → Fin 4 := ![jetBlackLabel t, jetWhiteLabel t]
    ∀ (ordT : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
      (ordP : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2),
      routeB_nativeOrdinaryTrackAt D g κ ρ B₀ ordT ordP j →
      (∀ u : ℤˣ, routeB_nativeRestoredTrackAt D g u κ ρ ordP j) →
      (∀ u : ℤˣ, packet7C3ComplexOutgoingDensity D g 0 u ≠ 0) → d ≠ 0 →
    let M (u : ℤˣ) := routeB_nativeRestoredTrackLabels D u j
    let V (u : ℤˣ) := (packet7C3ComplexOutgoingDensity D g 0 u) • routeB_nativeRestoredPlaneTrack D g u ordP j
    let L := nativePositionSumWordLabels (M (-1)).2 (M 1).2
    let U := nativePositionSumWords (V (-1)) (V 1)
    let a (l : (M (-1)).1 1 ⊕ (M 1).1 1) : ℂ := l.elim (fun _ => x) (fun _ => y)
    let Y (l : (M (-1)).1 1 ⊕ (M 1).1 1) := (a l * (nativeDivisor D g j)⁻¹ ^ (L.degree 1 l / 2)) •
      (U 1 l).map (fermionRestrict (L.degree 1 l) 1)
    let c n := (packet7C3SeedPhysicalFactor D n : ℂ)
    let read (u : ℤˣ) (T : ℝ) := nativeOutgoingProbe D g w T (j+1)
      (nativeSelfContraction D g T j (nativePositionTorusTrackTarget D g u 0 j T 1))
    ∀ {κ' ρ' σ c₁ cΓ : ℝ}, JetKernelTreeShellControl G κ' σ c₁ cΓ →
    ∀ J B : JetKernel D.shell.p, 0 < κ' → 0 < ρ' → J.FiniteAt κ' ρ' σ →
      J.ExactMomentumSupport (jetEnlargedSamplingRadius D j) → J.ReferenceFlavorNeutral →
      PlaneLeafSymbolInv D (L.degree 1) (L.colors 1) (L.directions 1) Y j c J →
      PlaneLabelSizeData D (L.degree 1) (L.directions 1) Y (2 * infraredScale D.shell j) →
      (∀ l, PlaneFlavourNeutral D (L.colors 1 l) ∨ Y l = 0) →
      (∀ l, (∫⁻ u, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • u) ∂(U 1 l).variation) < ⊤) →
      Tendsto (fun T => (-(d*x)) * read (-1) T + (-(d*y)) * read 1 T) atTop
        (𝓝 (wickFibreValue G (markedKernel J B) α 0 0)) := by
  classical
  obtain ⟨Γ₁, cap₁, _, hc₁, hLimit⟩ := routeB_nativeTrackUnaryProbe_tendsto_of_comparedTracks P
  obtain ⟨Γ₂, cap₂, _, hc₂, hMass⟩ := routeB_receivingUnaryProbe_summable_of_mass P
  obtain ⟨cap₃, hc₃, hFibre⟩ := routeB_receivingUnaryFibre_hasSum_of_spatialMass P
  refine ⟨max Γ₁ Γ₂, min (min cap₁ cap₂) cap₃, lt_min (lt_min hc₁ hc₂) hc₃, ?_⟩
  intro i g j t B₀ κ ρ x y hκ hcap hρ hΓ D d z G w α ordT ordP hOrd hMark hq hd
    M V L U a Y c read κ' ρ' σ c₁ cΓ S J B hκ' hρ' hJ hSupp hNeutral hInv hSize hFlavor hWind
  simp only [le_min_iff] at hcap
  have hGram {Γ : ℝ} (h : Γ ≤ max Γ₁ Γ₂) : 20 * Real.sqrt Γ ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num)).trans hΓ
  let amp : ℂ := (Real.sqrt ((packet7InitialRadius D / 2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  have hDirs (u : ℤˣ) : ∀ l k, ((M u).2.directions 1 l k).length ≤ 2 := by
    obtain ⟨_, hDirs, _⟩ := hMark u
    exact hDirs
  have hAbs (u : ℤˣ) : Summable (fun l => ∑' K, ‖routeBReceivingUnaryTest (M u).2 (V u) D g w j amp l K‖) := by
    obtain ⟨_, _, _, hBudget, _, _⟩ := routeB_nativeTrackProbeInputs_of_comparedTracks
      D g u j κ ρ B₀ hκ hρ (hq u) ordT ordP hOrd (hMark u)
    exact hMass i g j w hOrd.1 κ ρ hκ.le hcap.1.2 hρ (hGram (le_max_right ..))
      (M u).2 (V u) (hDirs u) hBudget
  have hRead (u : ℤˣ) := hLimit i u w g j B₀ κ ρ hκ hcap.1.1 hρ (hGram (le_max_left ..))
    ordT ordP hOrd (hMark u) (hq u)
  letI instLeft : Countable ((M (-1)).1 1) := routeB_nativeRestoredTrackLabels_countable D (-1) j 1
  letI instRight : Countable ((M 1).1 1) := routeB_nativeRestoredTrackLabels_countable D 1 j 1
  refine routeB_joinedUnaryProbe_tendsto_of_signedFibre (M (-1)).2 (M 1).2 (V (-1)) (V 1)
    D g w j amp x y d (read (-1)) (read 1) _ (hAbs (-1)) (hAbs 1) (hRead (-1)) (hRead 1) ?_
  intro hMass'
  exact hFibre i g j t L U a (hOrd.1.trans (by norm_num)) hd S J B hκ' hρ' hJ hSupp hNeutral
    hInv hSize hFlavor (by
      rintro (l | l) k
      · exact hDirs (-1) l k
      · exact hDirs 1 l k)
    κ hκ.le hcap.2 hWind hMass'

end TiltedIsing.Impl.Reference.Packet7R1
