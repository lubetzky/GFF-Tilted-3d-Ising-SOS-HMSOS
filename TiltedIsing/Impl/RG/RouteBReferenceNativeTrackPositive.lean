-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeTrackProbeInputs
public import TiltedIsing.Impl.RG.RouteBReferenceMixedPositiveOrders
import TiltedIsing.Impl.RG.RouteBReferenceNativeUVMatchedInputs

/-! # Positive-order probe limits on the concrete restored track -/

public section

open Filter MeasureTheory PowerSeries
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- At every receiving depth, the positive-order read has its rooted
plane limit on the actual restored column. The incoming and tested
chiralities can be chosen independently. -/
theorem routeB_nativeTrackPositiveProbe_tendsto_of_comparedTracks
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 0 < cap ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (w wOut : ℤˣ) (g : ℂ) (j : ℕ)
      (B κ ρ : ℝ), 0 < κ → κ ≤ cap → 0 < ρ → 20 * Real.sqrt Γ ≤ ρ →
      θ * (B * ‖g‖) ≤ 1/8 →
    let D := packet7C3SelectedChart P i
    ∀ (ordT : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
      (ordP : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2),
    routeB_nativeOrdinaryTrackAt D g κ ρ B ordT ordP j →
    routeB_nativeRestoredTrackAt D g w κ ρ ordP j →
    packet7C3ComplexOutgoingDensity D g 0 w ≠ 0 →
    let c := packet7InitialRadius D
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let base := nativePositionOrdinaryTrackSeedLabels
    let O := (nativePositionTrackLabels base j).2
    let M := (routeB_nativeRestoredTrackLabels D w j).2
    let L := nativeColumnLabels O M
    let q := packet7C3ComplexOutgoingDensity D g 0 w
    let V := nativeColumnWords O M (nativePositionPlaneTrack base D g 1 0 ordP j 0)
      (q • routeB_nativeRestoredPlaneTrack D g w ordP j 1)
    let row (t : ℝ) (n : ℕ) :=
      let ordinary := nativePositionTorusTrackTarget D g w 0 j t 0
      let marked := nativePositionTorusTrackTarget D g w 0 j t 1
      nativeOutgoingProbe D g wOut t (j+1)
        (coeff (n+1) (markedStepLogSeries (partialWick (nativeReceivingCovariance D g t j))
          (substitute ordinary) (substitute (rescaleEven (nativeDivisor D g j)⁻¹ marked))))
    (∑' n : ℕ, ∑' p, routeBRootedPositiveTest L V D g wOut j (n+1) a (‖·‖ₑ) p) < ⊤ ∧
    Tendsto (fun t => ∑' n, row t n) atTop
      (𝓝 (∑' n : ℕ, ∑' p, routeBRootedPositiveTest L V D g wOut j (n+1) a id p)) := by
  obtain ⟨θ, Γ, cap, hθ, hcap, hProbe⟩ := routeB_nativePositiveProbe_tendsto_of_suppliedWords P
  refine ⟨θ, Γ, cap, hθ, hcap, ?_⟩
  intro i w wOut g j B κ ρ hκ hκcap hρ hGram hSmall D ordT ordP hOrd hMark hq c a base O M L q V row
  obtain ⟨U, hD, hOrdMass, hMarkedMass, hCmp, hRead⟩ :=
    routeB_nativeTrackProbeInputs_of_comparedTracks D g w j κ ρ B hκ hρ hq ordT ordP hOrd hMark
  obtain ⟨hAbs, _, hLimit⟩ :=
    hProbe i w g wOut j L U V B κ ρ hκ hκcap hρ hGram hSmall hOrd.1 hD hOrdMass hMarkedMass hCmp hRead
  have hMass (n : ℕ) :=
    routeB_planePositiveProbe_tsum_eq_rooted L D g wOut j (n+1) (Nat.succ_pos n)
      V a (fun z => ‖z‖ₑ) enorm_zero
  have hSigned (n : ℕ) :=
    routeB_planePositiveProbe_tsum_eq_rooted L D g wOut j (n+1) (Nat.succ_pos n)
      V a id rfl
  exact ⟨(tsum_congr hMass) ▸ hAbs, (tsum_congr hSigned) ▸ hLimit⟩

end TiltedIsing.Impl.Reference.Packet7R1
