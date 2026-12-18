-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingPositiveFibre
public import TiltedIsing.Impl.RG.RouteBReferenceReceivingPositiveLimit
public import TiltedIsing.Impl.RG.RouteBReferenceNativeTrackPositive

/-! # Comparing the signed sampled and native positive orders at a receiving shell -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The actual finite-period positive probe at a receiving shell. -/
@[expose] noncomputable def routeBNativeReceivingPositiveRead
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (w u : ℤˣ) (T : ℝ) : ℂ :=
  let ordinary := nativePositionTorusTrackTarget D g u 0 j T 0
  let marked := nativePositionTorusTrackTarget D g u 0 j T 1
  ∑' n, nativeOutgoingProbe D g w T (j+1)
    (PowerSeries.coeff (n+1) (markedStepLogSeries (partialWick (nativeReceivingCovariance D g T j))
      (substitute ordinary) (substitute (rescaleEven (nativeDivisor D g j)⁻¹ marked))))

/-- Both native columns give the lattice positive-order sum on the
same ordinary track and marked marginal. -/
theorem routeB_receivingPositive_tendsto_of_matchedRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 0 < cap ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (t : Fin 2)
      (B₀ κ ρ : ℝ) (x y : ℂ),
      0 < κ → κ ≤ cap → 0 < ρ → 20 * Real.sqrt Γ ≤ ρ → θ * (B₀ * ‖g‖) ≤ 1/8 →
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
    let base := nativePositionOrdinaryTrackSeedLabels
    let O := (nativePositionTrackLabels base j).2
    let M (u : ℤˣ) := (routeB_nativeRestoredTrackLabels D u j).2
    let V₀ := nativePositionPlaneTrack base D g 1 0 ordP j 0
    let V (u : ℤˣ) := (packet7C3ComplexOutgoingDensity D g 0 u) • routeB_nativeRestoredPlaneTrack D g u ordP j
    let A := nativePositionSumWordLabels (M (-1)) (M 1)
    let L := nativeColumnLabels O A
    let U := nativeColumnWords O A V₀ (nativePositionSumWords (V (-1)) (V 1) 1)
    let a (l : (routeB_nativeRestoredTrackLabels D (-1) j).1 1 ⊕
        (routeB_nativeRestoredTrackLabels D 1 j).1 1) : ℂ := l.elim (fun _ => x) (fun _ => y)
    let Y (l : (routeB_nativeRestoredTrackLabels D (-1) j).1 1 ⊕
        (routeB_nativeRestoredTrackLabels D 1 j).1 1) := (a l * (nativeDivisor D g j)⁻¹ ^ (L.degree 1 l / 2)) •
      (U 1 l).map (fermionRestrict (L.degree 1 l) 1)
    let c n := (packet7C3SeedPhysicalFactor D n : ℂ)
    ∀ {κ' ρ' σ c₁ cΓ : ℝ}, JetKernelTreeShellControl G κ' σ c₁ cΓ →
    ∀ J B : JetKernel D.shell.p, 0 < κ' → 0 < ρ' → J.FiniteAt κ' ρ' σ → B.FiniteAt κ' ρ' σ →
      J.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
      B.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
      J.ReferenceFlavorNeutral → B.ReferenceFlavorNeutral →
      PlaneLeafSymbolInv D (L.degree 1) (L.colors 1) (L.directions 1) Y j c J →
      PlaneLeafSymbolInv D (L.degree 0) (L.colors 0) (L.directions 0) (U 0) j c B →
      PlaneLabelSizeData D (L.degree 1) (L.directions 1) Y (2 * infraredScale D.shell j) →
      PlaneLabelSizeData D (L.degree 0) (L.directions 0) (U 0) (2 * infraredScale D.shell j) →
      (∀ l, PlaneFlavourNeutral D (L.colors 1 l) ∨ Y l = 0) →
      (∀ l, PlaneFlavourNeutral D (L.colors 0 l) ∨ U 0 l = 0) →
      (∀ m l k, (L.directions m l k).length ≤ 2) →
      (∀ m l, (∫⁻ u, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • u) ∂(U m l).variation) < ⊤) →
      Tendsto (fun T => (-(d*x)) * routeBNativeReceivingPositiveRead D g j w (-1) T +
        (-(d*y)) * routeBNativeReceivingPositiveRead D g j w 1 T) atTop
        (𝓝 (∑' n : ℕ, ((n+1).factorial : ℂ)⁻¹ * wickFibreValue G (markedKernel J B) α 0 (n+1))) := by
  classical
  obtain ⟨θ, Γ, cap, hθ, hcap, hLimit⟩ := routeB_nativeTrackPositiveProbe_tendsto_of_comparedTracks P
  refine ⟨θ, Γ, cap, hθ, hcap, ?_⟩
  intro i g j t B₀ κ ρ x y hκ hcap' hρ hΓ hSmall D d z G w α ordT ordP hOrd hMark hq hd
    base O M V₀ V A L U a Y c κ' ρ' σ c₁ cΓ S J B hκ' hρ' hJ hB hJs hBs hJn hBn
    hInvJ hInvB hSizeJ hSizeB hNeuJ hNeuB hDirs hMass
  obtain ⟨hL, hLeft⟩ :=
    hLimit i (-1) w g j B₀ κ ρ hκ hcap' hρ hΓ hSmall ordT ordP hOrd (hMark (-1)) (hq (-1))
  obtain ⟨hR, hRight⟩ :=
    hLimit i 1 w g j B₀ κ ρ hκ hcap' hρ hΓ hSmall ordT ordP hOrd (hMark 1) (hq 1)
  let order (n : ℕ) := (n.factorial : ℂ)⁻¹ * wickFibreValue G (markedKernel J B) α 0 n
  refine routeB_joinedPositiveProbe_tendsto_of_signedFibres O (M (-1)) (M 1) V₀ (V (-1)) (V 1)
    D g w j ((Real.sqrt ((packet7InitialRadius D / 2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹) x y d (routeBNativeReceivingPositiveRead D g j w (-1))
    (routeBNativeReceivingPositiveRead D g j w 1) order hL hR hLeft hRight ?_
  intro n hAbs
  letI instLeft : Countable ((routeB_nativeRestoredTrackLabels D (-1) j).1 1) :=
    routeB_nativeRestoredTrackLabels_countable D (-1) j 1
  letI instRight : Countable ((routeB_nativeRestoredTrackLabels D 1 j).1 1) :=
    routeB_nativeRestoredTrackLabels_countable D 1 j 1
  letI instColumns (m : Fin 2) : Countable
      (nativeColumnSectorIndex ((nativePositionTrackLabels base j).1 0)
        ((routeB_nativeRestoredTrackLabels D (-1) j).1 1 ⊕
          (routeB_nativeRestoredTrackLabels D 1 j).1 1) m) := by
    fin_cases m
    · exact nativePositionOrdinaryTrackLabels_countable j 0
    · change Countable ((routeB_nativeRestoredTrackLabels D (-1) j).1 1 ⊕
        (routeB_nativeRestoredTrackLabels D 1 j).1 1)
      infer_instance
  refine routeB_receivingPositiveFibre_hasSum_of_sectorRows P i g j (n+1) (Nat.succ_pos n) t L U a
    (hOrd.1.trans (by norm_num)) hd S J B hκ' hρ' hJ hB hJs hBs hJn hBn
    hInvJ hInvB hSizeJ hSizeB hNeuJ hNeuB hDirs κ hκ hMass ?_
  refine hAbs.congr (fun p => ?_)
  rcases p with ⟨l | l, o⟩ <;> rfl

end TiltedIsing.Impl.Reference.Packet7R1
