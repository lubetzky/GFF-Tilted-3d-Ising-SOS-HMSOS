-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingTrackSuccessor

/-! # The signed unary and positive probes on the same marked marginal -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The ordinary and marked symbol invariants identify the two joined probes
on one shell of the native tracks and the sampled marginal. -/
theorem routeB_receivingProbeLimits_of_comparedTracks
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 0 < cap ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ) (t : Fin 2)
      (B₀ κ ρ : ℝ) (c : Fin 2 → ℂ),
      0 < κ → κ ≤ cap → 0 < ρ → 20 * Real.sqrt Γ ≤ ρ → θ * (B₀ * ‖(g : ℂ)‖) ≤ 1/8 →
    let D := packet7C3SelectedChart P i
    let d := nativeDivisor D g (j+1)
    let σ := infraredScale D.shell j
    let G := sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j)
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
    let Q (u : ℤˣ) := (packet7C3ComplexOutgoingDensity D g 0 u) •
      routeB_nativeRestoredPlaneTrack D g u ordP j
    let A := nativePositionSumWordLabels (M (-1)) (M 1)
    let L := nativeColumnLabels O A
    let U := nativeColumnWords O A (nativePositionPlaneTrack base D g 1 0 ordP j 0)
      (nativePositionSumWords (Q (-1)) (Q 1) 1)
    let x (u : ℤˣ) := -c (referenceLatticeOrientedFlavor D (if u = 1 then 0 else 1)) /
      packet9InitialDensity D g u
    let a (l : (routeB_nativeRestoredTrackLabels D (-1) j).1 1 ⊕
        (routeB_nativeRestoredTrackLabels D 1 j).1 1) : ℂ := l.elim (fun _ => x (-1)) (fun _ => x 1)
    let Y (l : _) := (a l * (nativeDivisor D g j)⁻¹ ^ (A.degree 1 l / 2)) •
      markedPush (A.degree 1) (U 1) l
    let f (n : ℕ) := (packet7C3SeedPhysicalFactor D n : ℂ)
    let self (u : ℤˣ) (T : ℝ) := nativeOutgoingProbe D g w T (j+1)
      (nativeSelfContraction D g T j (nativePositionTorusTrackTarget D g u 0 j T 1))
    ∀ {κ' ρ' c₁ cΓ : ℝ}, JetKernelTreeShellControl G κ' σ c₁ cΓ →
    ∀ J B : JetKernel D.shell.p, 0 < κ' → 0 < ρ' → J.FiniteAt κ' ρ' σ → B.FiniteAt κ' ρ' σ →
      J.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
      B.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
      J.ReferenceFlavorNeutral → B.ReferenceFlavorNeutral →
      RouteBRestoredMarkedTrackSymbol D g c ordP j J →
      PlaneLeafSymbolInv D (O.degree 0) (O.colors 0) (O.directions 0) (U 0) j f B →
      PlaneLabelSizeData D (A.degree 1) (A.directions 1) Y (2 * σ) →
      PlaneLabelSizeData D (O.degree 0) (O.directions 0) (U 0) (2 * σ) →
      (∀ l, PlaneFlavourNeutral D (A.colors 1 l) ∨ Y l = 0) →
      (∀ l, PlaneFlavourNeutral D (O.colors 0 l) ∨ U 0 l = 0) →
      (∀ m l k, (L.directions m l k).length ≤ 2) →
      (∀ m l, (∫⁻ u, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • u) ∂(U m l).variation) < ⊤) →
      Tendsto (fun T => (-(d*x (-1))) * self (-1) T + (-(d*x 1)) * self 1 T) atTop
        (𝓝 (wickFibreValue G (markedKernel J B) α 0 0)) ∧
      Tendsto (fun T => (-(d*x (-1))) * routeBNativeReceivingPositiveRead D g j w (-1) T +
        (-(d*x 1)) * routeBNativeReceivingPositiveRead D g j w 1 T) atTop
        (𝓝 (∑' n : ℕ, ((n+1).factorial : ℂ)⁻¹ * wickFibreValue G (markedKernel J B) α 0 (n+1))) := by
  obtain ⟨Γ₁, cap₁, hc₁, hUnary⟩ := routeB_receivingUnary_tendsto_of_matchedRows P
  obtain ⟨θ, Γ₂, cap₂, hθ, hc₂, hPositive⟩ := routeB_receivingPositive_tendsto_of_matchedRows P
  refine ⟨θ, max Γ₁ Γ₂, min cap₁ cap₂, hθ, lt_min hc₁ hc₂, ?_⟩
  intro i g j t B₀ κ ρ c hκ hc hρ hΓ hSmall D d σ G w α ordT ordP hOrd hMark hq hd
    base O M Q A L U x a Y f self κ' ρ' c₁ cΓ S J B hκ' hρ' hJ hB hJs hBs hJn hBn
    hMarkInv hOrdInv hSizeJ hSizeB hNeuJ hNeuB hDirs hWin
  have hGram {Γ : ℝ} (h : Γ ≤ max Γ₁ Γ₂) : 20 * Real.sqrt Γ ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num)).trans hΓ
  have hInv : PlaneLeafSymbolInv D (A.degree 1) (A.colors 1) (A.directions 1) Y j f J := by
    have he := routeB_receivingTrack_carry_eq_calibrated D g c j ordP hq
    dsimp only [RouteBRestoredMarkedTrackSymbol] at hMarkInv
    have hY : Y = _ := he
    rw [hY]
    exact hMarkInv
  refine ⟨?_, ?_⟩
  · exact hUnary i g j t B₀ κ ρ (x (-1)) (x 1) hκ (hc.trans (min_le_left ..)) hρ
      (hGram (le_max_left ..)) ordT ordP hOrd hMark hq hd S J B hκ' hρ' hJ hJs hJn hInv
      hSizeJ hNeuJ (hWin 1)
  · exact hPositive i g j t B₀ κ ρ (x (-1)) (x 1) hκ (hc.trans (min_le_right ..)) hρ
      (hGram (le_max_right ..)) hSmall ordT ordP hOrd hMark hq hd S J B hκ' hρ' hJ hB hJs hBs
      hJn hBn hInv hOrdInv hSizeJ hSizeB hNeuJ hNeuB hDirs hWin

end TiltedIsing.Impl.Reference.Packet7R1
