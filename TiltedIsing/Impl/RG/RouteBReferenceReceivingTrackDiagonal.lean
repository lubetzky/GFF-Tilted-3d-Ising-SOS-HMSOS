-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingMatchedProbes
import TiltedIsing.Impl.RG.RouteBReferenceOrientedPairing

/-! # The sampled diagonal on both incoming native tracks -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock Weak51 Weak51.FiniteWindow.TwoRun

/-- At a shell with a matched marked marginal and ordinary input, the two
native probe comparisons determine the actual sampled zero-transfer diagonal. -/
theorem routeBRestoredInitialOrdinaryQuartic_diagonal_at_of_comparedTracks
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 0 < cap ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g bWide : ℝ) (j : ℕ)
      (e : Fin 3) (t : Fin 2) (B₀ κ ρ : ℝ) (c : Fin 3 → Fin 2 → ℂ),
      0 < κ → κ ≤ cap → 0 < ρ → 20 * Real.sqrt Γ ≤ ρ →
      θ * (B₀ * ‖(g : ℂ)‖) ≤ 1/8 →
    let A := movingNativeChart (P.O i.1 i.2)
    let D := packet7C3SelectedChart P i
    let d := nativeDivisor D g (j+1)
    let σ := infraredScale D.shell j
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D t)
    ∀ (F : RouteBReferenceOrders) (hfin),
    let X := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A bWide g c F hfin)).toPrimitive
    (∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, F f m hf χ α r = 0) →
    (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) → X.sourceCarry 0 (0,e) t t = c e t →
    (∀ k, Tendsto (fun T => nativeFiniteDensity D g w T k) atTop (𝓝 (packet7C3ComplexDensity D g k w))) →
    (∀ k, Tendsto (fun T => nativeOutgoingProbe D g w T k
      (nativePositionTorusTrackTarget D g (-w) 0 k T 1)) atTop (𝓝 0)) →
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
    let H := nativePositionSumWordLabels (M (-1)) (M 1)
    let L := nativeColumnLabels O H
    let U := nativeColumnWords O H (nativePositionPlaneTrack base D g 1 0 ordP j 0)
      (nativePositionSumWords (Q (-1)) (Q 1) 1)
    let x (u : ℤˣ) := -c e (referenceLatticeOrientedFlavor D (if u = 1 then 0 else 1)) /
      packet9InitialDensity D g u
    let a (l : (routeB_nativeRestoredTrackLabels D (-1) j).1 1 ⊕
        (routeB_nativeRestoredTrackLabels D 1 j).1 1) : ℂ := l.elim (fun _ => x (-1)) (fun _ => x 1)
    let Y (l : _) := (a l * (nativeDivisor D g j)⁻¹ ^ (H.degree 1 l / 2)) •
      markedPush (H.degree 1) (U 1) l
    let f (n : ℕ) := (packet7C3SeedPhysicalFactor D n : ℂ)
    ∀ {κ' ρ' c₁ cΓ : ℝ}, JetKernelTreeShellControl (X.paired j) κ' σ c₁ cΓ →
      σ ≤ 1 → 0 < κ' → 0 < ρ' → Real.sqrt (1/2 : ℝ) + 4 * (Real.sqrt cΓ / ρ') ≤ 1 →
    ∀ J B : JetKernel D.shell.p, X.sourcePrepared j [] = B.value →
      J.FiniteAt κ' ρ' σ → B.FiniteAt κ' ρ' σ → (c₁ / cΓ) * (B.normAt κ' ρ' σ).toReal ≤ 1/2 →
      J.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
      B.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
      J.ReferenceFlavorNeutral → B.ReferenceFlavorNeutral →
      RouteBRestoredMarkedTrackSymbol D g (c e) ordP j J →
      PlaneLeafSymbolInv D (O.degree 0) (O.colors 0) (O.directions 0) (U 0) j f B →
      PlaneLabelSizeData D (H.degree 1) (H.directions 1) Y (2 * σ) →
      PlaneLabelSizeData D (O.degree 0) (O.directions 0) (U 0) (2 * σ) →
      (∀ l, PlaneFlavourNeutral D (H.colors 1 l) ∨ Y l = 0) →
      (∀ l, PlaneFlavourNeutral D (O.colors 0 l) ∨ U 0 l = 0) →
      (∀ m l k, (L.directions m l k).length ≤ 2) →
      (∀ m l, (∫⁻ u, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • u) ∂(U m l).variation) < ⊤) →
      (Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ' ρ' σ 0 z * ‖X.sourcePrepared j [(0,e)] z.1 z.2.1 z.2.2‖) →
      (∀ n β y, HasSum (fun u : Pt => X.sourcePrepared j [(selectedPatchFourierCoord u,e)] n β y)
        (J.value n β y)) →
      X.bilinearRead j (0,e) t t = c e t * (d * packet7C3Density D g (j+1) w) := by
  obtain ⟨θ, Γ, cap, hθ, hcap, hProbes⟩ := routeB_receivingProbeLimits_of_comparedTracks P
  refine ⟨θ, Γ, cap, hθ, hcap, ?_⟩
  intro i g bWide j e t B₀ κ ρ c hκ hc hρ hΓ hAct A D d σ w F hfin X hF hRatio hCarry hDen hOpp
    ordT ordP hOrd hMark hq hd base O M Q H L U x a Y f κ' ρ' c₁ cΓ S hs hκ' hρ' hReserve
    J B hOrdRead hJ hB hSmall hJS hBS hJN hBN hJInv hBInv hSizeJ hSizeB hNeuJ hNeuB hDirs hWin hDisc hJRead
  have hPair : X.paired j =
      sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j) :=
    (routeBOrientedTaylorRun_paired_eq_nativeShell
      A bWide g c F hfin j (hRatio j)).1
  obtain ⟨hUnary, hPositive⟩ := hProbes i g j t B₀ κ ρ (c e) hκ hc hρ hΓ hAct ordT ordP hOrd hMark hq hd
    (hPair ▸ S) J B hκ' hρ' hJ hB hJS hBS hJN hBN hJInv hBInv hSizeJ hSizeB hNeuJ hNeuB hDirs hWin
  rw [← hPair] at hUnary hPositive
  have hChart : physicalNativeShellChart A = D := rfl
  refine routeBRestoredInitialOrdinaryQuartic_diagonal_at_of_joinedProbeLimits
    A bWide g c F hfin j e t hRatio (hq w) hd hCarry (hDen j) ?_ (hDen (j+1)) ?_ ?_
    (routeBRestoredInitialOrdinaryQuartic_prepared_covariant_of_orderSupport A bWide g c F hfin hF hRatio j)
    (routeBRestoredInitialOrdinaryQuartic_sourcePrepared_singleton_law A bWide g c F hfin j)
    S hs hρ' hReserve J B hOrdRead hB hSmall hDisc hJRead ?_ hPositive
  · rw [hChart]
    simpa only [nativePositionTorusTrackTarget, show (1 : Fin 2) ≠ 0 by decide, ite_false, Nat.zero_add]
      using hOpp j
  · rw [hChart]
    simpa only [nativePositionTorusTrackTarget, show (1 : Fin 2) ≠ 0 by decide, ite_false, Nat.zero_add]
      using hOpp (j+1)
  · rw [hChart]
    filter_upwards [hOrd.2.2.2.1] with T hT
    refine ⟨hT.1, fun k hk => hT.2.2 k (hk.trans (Nat.lt_succ_self j)), ?_⟩
    simpa only [nativePositionTorusTrackTarget, ite_true, Nat.zero_add] using hT.2.1
  · rw [hChart]
    simp only [nativePositionTorusTrackTarget, show (1 : Fin 2) ≠ 0 by decide, ite_false, Nat.zero_add] at hUnary
    exact hUnary

end TiltedIsing.Impl.RG.Packet3
