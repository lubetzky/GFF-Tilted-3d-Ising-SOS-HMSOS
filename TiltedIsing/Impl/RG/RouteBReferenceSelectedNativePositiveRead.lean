-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMixedPositiveOrders
import Mathlib.Tactic

/-! # The native positive probe on the selected shell-zero words -/

public section

open Filter MeasureTheory PowerSeries
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The selected native ordinary and marked labels at shell zero. -/
@[expose] def routeBSelectedPositiveColumnLabels (D : AdaptedInfraredCutoffData) (v : ℤˣ) :=
  nativeColumnLabels nativePositionOrdinaryTrackSeedLabels.2 (markedUVPositionLabels D v)

/-- The selected native UV words for one incoming chirality. -/
@[expose] noncomputable def routeBSelectedPositiveColumnWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (v : ℤˣ) :
    NativePositionWords (routeBSelectedPositiveColumnLabels (packet7C3SelectedChart P i) v) :=
  nativeColumnWords nativePositionOrdinaryTrackSeedLabels.2
    (markedUVPositionLabels (packet7C3SelectedChart P i) v)
    (selectedOrdinaryUVSeedWords P i g 0) (markedUVPositionSeed (packet7C3SelectedChart P i) g v 1)

/-- The ordinary slot is the same selected UV word in either incoming column. -/
theorem routeBSelectedPositiveColumnWord_zero
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (v : ℤˣ)
    (l : NativeCenteredZeroIndex) :
    routeBSelectedPositiveColumnWords P i g v 0 l = selectedOrdinaryUVSeedWords P i g 0 l := by
  unfold routeBSelectedPositiveColumnWords nativeColumnWords
  rfl

/-- The normalization of the outgoing probe on the selected UV words. -/
@[expose] noncomputable def routeBSelectedPositiveAmplitude (D : AdaptedInfraredCutoffData) : ℂ :=
  (Real.sqrt ((packet7InitialRadius D / 2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹

/-- The positive-order shell-zero probe at finite period, summed over ordinary orders. -/
@[expose] noncomputable def routeBSelectedNativePositiveRead
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w v : ℤˣ) (T : ℝ) : ℂ :=
  let R := packet7InitialRadius D
  let N := packet7C3Parameters D
  ∑' n : ℕ, nativeOutgoingProbe D g w T 1
    (coeff (n+1) (markedStepLogSeries (partialWick (nativeReceivingCovariance D g T 0))
      (substitute (gmt20NativeShellInput N R T (nativeStepRatio D g 0)
        (gmt20NativePotential N packet7C3UVProfile R packet7Gaussian g 0 T)))
      (substitute (rescaleEven (nativeDivisor D g 0)⁻¹
        (gmt20NativeSourcePotential N packet7C3UVProfile R packet7Gaussian g v v 0 T)))))

/-- The native UV input supplies both the absolute mass and the limit
for the rooted shell-zero probe. -/
theorem routeB_selectedNativePositiveRead_zero_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
      ∀ (v w : ℤˣ),
      let D := packet7C3SelectedChart P i
      let L := routeBSelectedPositiveColumnLabels D v
      let V := routeBSelectedPositiveColumnWords P i g v
      let a := routeBSelectedPositiveAmplitude D
      ‖nativeStepRatio D g 0‖ ≤ 1/201 →
      (∑' n, ∑' p, routeBRootedPositiveTest L V D g w 0 (n+1) a (fun z => ‖z‖ₑ) p) < ⊤ ∧
      Tendsto (routeBSelectedNativePositiveRead D g w v) atTop
        (𝓝 (∑' n, ∑' p, routeBRootedPositiveTest L V D g w 0 (n+1) a id p)) := by
  obtain ⟨δ, hδ, hNative⟩ := routeB_selectedNativePositiveProbe_zero_tendsto_on_matchedSeed P
  refine ⟨δ, hδ, ?_⟩
  intro i g hg v w D L V a hz
  obtain ⟨hMass, hLimit⟩ := hNative i g hg v w hz
  refine ⟨hMass, hLimit.congr fun T => ?_⟩
  simp only [routeBSelectedNativePositiveRead, D, nativePositionTorusTrackTarget,
    Nat.zero_add, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]

end TiltedIsing.Impl.Reference.Packet7R1
