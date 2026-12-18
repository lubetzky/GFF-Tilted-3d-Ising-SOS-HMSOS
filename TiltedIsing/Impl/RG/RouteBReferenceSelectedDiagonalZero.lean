-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedPositiveComparison
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedUnaryOrder
import Mathlib.Tactic

/-! # The shell-zero restored diagonal on its matched source marginal -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal BigOperators Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem mixedProbe_calibration_sub
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 2 → ℂ) (t : Fin 2)
    (read : ℤˣ → ℂ) (carry : ℂ) :
    let ω := referenceLatticeOrientedFlavor D t
    let w := packet7C3Chirality ω
    let d := nativeDivisor D g 1
    let u (χ : Bool) : ℤˣ := if χ then 1 else -1
    let a (χ : Bool) := -c (referenceLatticeOrientedFlavor D (if χ then 0 else 1)) /
      packet9InitialDensity D g (u χ)
    (carry - d * (∑ χ, a χ * read (u χ))) - carry =
      (c t * d / packet7C3ComplexOutgoingDensity D g 0 w) * read w +
      (c (referenceLatticeOrientedFlavor D (referenceLatticeFlavorSwap ω)) * d /
        packet7C3ComplexOutgoingDensity D g 0 (-w)) * read (-w) := by
  intro ω w d u a
  rw [← routeB_mixedProbe_calibration D g 0 c t read, Fintype.sum_bool]
  ring

/-- The same matched marginal controls the shell-zero unary and positive
orders. Applying the native mixed comparison gives the diagonal read at the
origin, and covariance repins it to each edge with that colour. -/
theorem routeBRestoredInitialOrdinaryQuartic_diagonal_zero_of_matchedMarginal
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
        ∀ (bWide : ℝ) (c : Fin 3 → Fin 2 → ℂ) (F : RouteBReferenceOrders) (hfin)
          (e : CoefficientRgEdge) (t : Fin 2),
        let A := movingNativeChart (P.O i.1 i.2)
        let D := packet7C3SelectedChart P i
        let X := (routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A bWide g c F hfin)).toPrimitive
        let B := bulk D (selectedOrdinaryUVEndpoint P i) g 0
        let ω := referenceLatticeOrientedFlavor D t
        let w := packet7C3Chirality ω
        let N := packet7C3Parameters D
        let R := packet7InitialRadius D
        let U := gmt20NativePotential N packet7C3UVProfile R packet7Gaussian g
        let J₀ (v : ℤˣ) := gmt20NativeSourcePotential N packet7C3UVProfile R packet7Gaussian g v v
        let u (χ : Bool) : ℤˣ := if χ then 1 else -1
        let a (χ : Bool) := -c e.2 (referenceLatticeOrientedFlavor D (if χ then 0 else 1)) /
          packet9InitialDensity D g (u χ)
        let L := routeBMixedRootLabels (fun χ => routeBSelectedPositiveColumnLabels D (u χ))
        let V := routeBMixedRootWords (fun χ => routeBSelectedPositiveColumnWords P i (g : ℂ) (u χ))
        let Y (l : Bool × MarkedUVPositionIndex 1) :=
          (a l.1 * (nativeDivisor D g 0)⁻¹^(L.degree 1 l / 2)) •
            (V 1 l).map (fermionRestrict (L.degree 1 l) 1)
        ‖nativeStepRatio D g 0‖ ≤ 1/201 → 1 + routeBReferenceIncoming D g 0 ≠ 0 →
        nativeDivisor D g 1 ≠ 0 → packet7C3ComplexOutgoingDensity D g 0 w ≠ 0 →
        X.sourceCarry 0 (0,e.2) t t = c e.2 t →
        (∀ j : Fin 2, Tendsto (fun T => nativeFiniteDensity D g w T j.val) atTop
          (𝓝 (packet7C3ComplexDensity D g j.val w))) →
        (∀ j : Fin 2, Tendsto (fun T => nativeOutgoingProbe D g w T j.val (J₀ (-w) j.val T))
          atTop (𝓝 0)) →
        (∀ᶠ T : ℝ in atTop, (∀ᶠ M : ℤ in atTop,
          scalarPart (gmt20NativeUVWeight N packet7C3UVProfile R packet7Gaussian g T M) ≠ 0) ∧
          Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g T 0)
            (substitute (gmt20NativeShellInput N R T (nativeStepRatio D g 0) (U 0 T))) n)‖)) →
        PhysicalT2SourceCovariant (physicalKernelChart A false).p (X.sourcePrepared 0) →
        SourceLaw (fun l => X.sourcePrepared 0 [l.1]) →
        ∀ {κ ρ σ c₁ cΓ : ℝ} (C : JetKernelTreeShellControl (X.paired 0) κ σ c₁ cΓ)
          (J : JetKernel D.shell.p), 0 < κ → 0 < ρ → σ ≤ 1 →
        Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
        X.sourcePrepared 0 [] = B.value → B.FiniteAt κ ρ σ → (c₁ / cΓ) * (B.normAt κ ρ σ).toReal ≤ 1/2 →
        Summable (fun z : HmsosSampledSourceCoefficient =>
          hmsosSampledSourceDiscWeight κ ρ σ 0 z * ‖X.sourcePrepared 0 [(0,e.2)] z.1 z.2.1 z.2.2‖) →
        J.FiniteAt κ ρ σ → J.ExactMomentumSupport (jetEnlargedSamplingRadius D 0) →
        B.ExactMomentumSupport (jetEnlargedSamplingRadius D 0) →
        J.ReferenceFlavorNeutral → B.ReferenceFlavorNeutral →
        (∀ n α x, HasSum (fun y : Pt => X.sourcePrepared 0 [(selectedPatchFourierCoord y,e.2)] n α x)
          (J.value n α x)) →
        PlaneLeafSymbolInv D (L.degree 1) (L.colors 1) (L.directions 1) Y 0
          (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) J →
        X.bilinearRead 0 e t t = c e.2 t * (nativeDivisor D g 1 * packet7C3Density D g 1 w) := by
  obtain ⟨S, hS, hPositive⟩ :=
    routeBRestoredInitialOrdinaryQuartic_positive_zero_tendsto_of_matchedMarginal support hsupport
  refine ⟨S, hS, ?_⟩
  intro W b s P hs
  obtain ⟨d₀, hd₀, hPos⟩ := hPositive P hs
  obtain ⟨d₁, hd₁, hUnary⟩ := routeBRestoredInitialOrdinaryQuartic_zeroOrder_tendsto_of_selectedMarginal P
  refine ⟨min d₀ d₁, lt_min hd₀ hd₁, ?_⟩
  intro i g hg bWide c F hfin e t A D X B ω w N R U J₀ u a L V Y hz hRatio hDiv hq
    hCarry hDensity hOpp hGuard hCov hLaw κ ρ σ c₁ cΓ C J hκ hρ hσ hGram hBval hB hSmall
    hDisc hJ hSupp hSuppB hNeu hNeuB hRead hInv
  have hg₀ := hg.trans_le (min_le_left ..)
  have hg₁ : (g : ℂ) ∈ ball (0 : ℂ) d₁ :=
    mem_ball_zero_iff.mpr (by simpa only [Complex.norm_real] using hg.trans_le (min_le_right ..))
  obtain ⟨hHasSum, hP⟩ := hPos i g hg₀ bWide c F hfin e.2 t hz hDiv hRatio hCov hLaw
    C J hκ hρ hσ hGram hBval hB hSmall hDisc hJ hSupp hSuppB hNeu hNeuB hRead hInv
  have hU := hUnary i g hg₁ bWide c F hfin e.2 t hz hDiv hRatio hCov hLaw
    C J B hκ hρ hσ hGram hBval hB hSmall hDisc hJ hNeu hSupp hRead hInv
  rw [X.bilinearRead_diagonal_eq_origin_of_covariant 0 hCov e t]
  let opposite := c e.2 (referenceLatticeOrientedFlavor D (referenceLatticeFlavorSwap ω)) *
    nativeDivisor D g 1 / packet7C3ComplexOutgoingDensity D g 0 (-w)
  exact routeBRestoredInitialOrdinaryQuartic_diagonal_at_of_mixed_contraction_limits
    A bWide g c F hfin 0 (0,e.2) t opposite hq hDiv hCarry (hDensity 0) (hOpp 0)
    (hDensity 1) (hOpp 1) (hGuard.mono fun _ h => ⟨h.1, fun k hk => (Nat.not_lt_zero k hk).elim, h.2⟩)
    ((hU.sub_const (X.sourceCarry 0 (0,e.2) t t)).congr fun T =>
      mixedProbe_calibration_sub D g (c e.2) t
        (fun v => nativeOutgoingProbe D g w T 1 (nativeSelfContraction D g T 0 (J₀ v 0 T)))
        (X.sourceCarry 0 (0,e.2) t t)) hP hHasSum

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
