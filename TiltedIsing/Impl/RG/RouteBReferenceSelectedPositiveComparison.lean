-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedPositiveFibre
import TiltedIsing.Impl.RG.RouteBReferenceOrientedPairing
import TiltedIsing.Impl.RG.JetKernelTrimAssembly

/-! # The restored positive orders on the matched shell-zero marginal -/

public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- Positive lattice orders on the restored shell-zero marginal have the
signed sum of the two chirality probes. The same origin disc mass gives
the canonical order identities and the sum to the diagonal read. -/
theorem routeBRestoredInitialOrdinaryQuartic_positive_zero_tendsto_of_matchedMarginal
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
        ∀ (bWide : ℝ) (c : Fin 3 → Fin 2 → ℂ) (F : RouteBReferenceOrders) (hfin) (e : Fin 3) (t : Fin 2),
        let A := movingNativeChart (P.O i.1 i.2)
        let D := packet7C3SelectedChart P i
        let X := (routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A bWide g c F hfin)).toPrimitive
        let B := bulk D (selectedOrdinaryUVEndpoint P i) g 0
        let ω := referenceLatticeOrientedFlavor D t
        let w := packet7C3Chirality ω
        let d := nativeDivisor D g 1
        let u (χ : Bool) : ℤˣ := if χ then 1 else -1
        let a (χ : Bool) := -c e (referenceLatticeOrientedFlavor D (if χ then 0 else 1)) /
          packet9InitialDensity D g (u χ)
        let L := routeBMixedRootLabels (fun χ => routeBSelectedPositiveColumnLabels D (u χ))
        let U := routeBMixedRootWords (fun χ => routeBSelectedPositiveColumnWords P i (g : ℂ) (u χ))
        let Y (l : Bool × MarkedUVPositionIndex 1) :=
          (a l.1 * (nativeDivisor D g 0)⁻¹^(L.degree 1 l / 2)) •
            (U 1 l).map (fermionRestrict (L.degree 1 l) 1)
        let read := routeBSelectedNativePositiveRead D (g : ℂ) w
        ‖nativeStepRatio D g 0‖ ≤ 1/201 → d ≠ 0 → 1 + routeBReferenceIncoming D g 0 ≠ 0 →
        PhysicalT2SourceCovariant (physicalKernelChart A false).p (X.sourcePrepared 0) →
        SourceLaw (fun l => X.sourcePrepared 0 [l.1]) →
        ∀ {κ ρ σ c₁ cΓ : ℝ} (C : JetKernelTreeShellControl (X.paired 0) κ σ c₁ cΓ)
          (J : JetKernel D.shell.p), 0 < κ → 0 < ρ → σ ≤ 1 →
        Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
        X.sourcePrepared 0 [] = B.value → B.FiniteAt κ ρ σ → (c₁ / cΓ) * (B.normAt κ ρ σ).toReal ≤ 1 / 2 →
        Summable (fun z : HmsosSampledSourceCoefficient =>
          hmsosSampledSourceDiscWeight κ ρ σ 0 z * ‖X.sourcePrepared 0 [(0,e)] z.1 z.2.1 z.2.2‖) →
        J.FiniteAt κ ρ σ → J.ExactMomentumSupport (jetEnlargedSamplingRadius D 0) →
        B.ExactMomentumSupport (jetEnlargedSamplingRadius D 0) →
        J.ReferenceFlavorNeutral → B.ReferenceFlavorNeutral →
        (∀ n α x, HasSum (fun y : Pt => X.sourcePrepared 0 [(selectedPatchFourierCoord y,e)] n α x)
          (J.value n α x)) →
        PlaneLeafSymbolInv D (L.degree 1) (L.colors 1) (L.directions 1) Y 0
          (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) J →
        HasSum (X.diagonalOrdinaryOrder 0 (0,e) t) (X.bilinearRead 0 (0,e) t t) ∧
        Tendsto (fun T =>
          (c e t * d / packet7C3ComplexOutgoingDensity D g 0 w) * read w T +
          (c e (referenceLatticeOrientedFlavor D (referenceLatticeFlavorSwap ω)) * d /
            packet7C3ComplexOutgoingDensity D g 0 (-w)) * read (-w) T)
          atTop (𝓝 (∑' n, X.diagonalOrdinaryOrder 0 (0,e) t (n+1))) := by
  obtain ⟨S, hS, hFibre⟩ := routeB_selectedUVPositiveFibre_hasSum_of_matchedMarginal support hsupport
  refine ⟨S, hS, ?_⟩
  intro W b s P hs
  obtain ⟨δ₀, hδ₀, hRows⟩ := hFibre P hs
  obtain ⟨δ₁, hδ₁, hLimit⟩ := routeBRestoredInitialOrdinaryQuartic_positive_zero_tendsto_of_signedFibres P
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, ?_⟩
  intro i g hg bWide c F hfin e t A D X B ω w d u a L U Y read hz hdiv hRatio hCov hLaw
    κ ρ σ c₁ cΓ C J hκ hρ hσ hGram hBval hB hSmall hDisc hJ hJSupp hBSupp hJNeu hBNeu hRead hInv
  have hPair : X.paired 0 = sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true 0) := by
    change (routeBOrientedTaylorRun A bWide g c F hfin).toPrimitive.paired 0 = _
    exact (routeBOrientedTaylorRun_paired_eq_nativeShell A bWide g c F hfin 0 hRatio).1
  obtain ⟨J', _, hRead', hOrders⟩ := X.diagonalOrdinaryOrders_hasSum_canonical_of_discMass
    0 e hCov hLaw C hσ hρ hGram B hBval hB hSmall hDisc rfl
  have hJJ : J' = J :=
    JetKernel.ext_value _ _ (funext fun n => funext fun α => funext fun x => (hRead' n α x).unique (hRead n α x))
  refine ⟨(hOrders t).1, hLimit i g (hg.trans_le (min_le_right ..)) bWide c F hfin e t hz ?_⟩
  intro n hAbs
  have hEq := (hOrders t).2.2 n
  rw [hJJ, hPair] at hEq
  have hg₀ : ‖(g : ℂ)‖ < δ₀ := Complex.norm_real g ▸ hg.trans_le (min_le_left ..)
  rw [hEq]
  exact hRows i (g : ℂ) hg₀ (n+1) (Nat.succ_pos n) t a hz hdiv (hPair ▸ C) J
    hκ hρ hJ hB hJSupp hBSupp hJNeu hBNeu hInv hAbs

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
