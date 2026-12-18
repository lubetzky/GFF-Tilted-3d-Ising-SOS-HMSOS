-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneTrack
public import TiltedIsing.Impl.Reference.PositionShellComparison
public import TiltedIsing.Impl.Reference.C3NativeGraphHistoryAdapter
public import TiltedIsing.Impl.Reference.SelectedOrdinaryQuarticLimit
public import TiltedIsing.Impl.Reference.NativeColumnCenteredRows
public import TiltedIsing.Impl.Reference.SelectedUVStart
public import TiltedIsing.Impl.Reference.PositionOrdinaryTrackSeed
public import TiltedIsing.Impl.Reference.W1Interface
import Mathlib.Tactic

/-! # Selected ordinary UV endpoint -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped ENNReal Topology

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
  {s : {v : ℝ // 0 < v}}
noncomputable def selectedOrdinaryUVOrders
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) :
    (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ := by
  let hq := (selectedNativeUV_positivePlaneMass P 1 one_pos).choose_spec.2
  let hd := hq.choose_spec.2
  let hC := hd.choose_spec.2
  let V := hC.choose_spec.2.choose
  let w : Set.Icc (s.val / (4 * (1 + b * s.val))) (1 / 2 : ℝ) :=
    ⟨packet7InitialRadius (packet7C3SelectedChart P i) / 2,
      (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2⟩
  exact fun f hf β => V f 0 hf Fin.elim0 β w

noncomputable def selectedOrdinaryUVEndpoint
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) : OrdinaryEndpoint := by
  classical
  let G := packet7C3SelectedChart P i
  let u := g / ((packet7C3Parameters G).discriminant : ℂ)
  intro f β
  exact if hf : 2 ≤ f then
    let A := fun r : ℕ => u^(r+1) • selectedOrdinaryUVOrders P i f hf β (r+1)
    if h : (∑' r, (A r).variation Set.univ) ≠ ⊤ then
      (packet7C3SeedPhysicalFactor G f : ℂ) • referenceUV_sumCoefficients A h
    else 0
  else 0

noncomputable def ordinaryUVDepthOneRead
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) : Prop :=
  let B := nativePositionOrdinaryTrackSeedLabels
  let G := packet7C3SelectedChart P i
  let Q := packet7C3Parameters G
  let c := packet7InitialRadius G
  let t := c / 2
  let u := g / (Q.discriminant : ℂ)
  let z := nativeStepRatio G g 0
  let a := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
  let kin := fun ω : ℤˣ =>
    (volume.withDensityᵥ (shellInverseFourierInterpolation
      (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 z ω q))).map
      nativeCenteredKineticPositions
  let V₀ : NativePositionWords B.2 :=
    Fin.cases (nativeCenteredZeroMeasure z u (selectedOrdinaryUVOrders P i) kin)
      (fun _ e => PEmpty.elim e)
  let V₁ := nativePositionPlaneTrack B G g 1 0 V₀ 1
  ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < t * L,
    ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
      (∀ X, read (nativeReceivingLowModeProjection c L 1 X) = read X) →
      HasSum
        (fun l => read (nativePositionTorusTrackRow B G 1 L hT 0 V₁ l))
        (read (nativeReceivingLowModeProjection c L 1
          (packet7C3AntiperiodizeOrdinary G L
            (bulk G (selectedOrdinaryUVEndpoint P i) g 1))))

end TiltedIsing.Impl.Reference.Packet7R1
