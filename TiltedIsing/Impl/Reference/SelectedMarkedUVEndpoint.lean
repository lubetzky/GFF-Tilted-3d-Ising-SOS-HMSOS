-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W1Interface
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneLimit
public import TiltedIsing.Impl.Reference.NativeUVWordFamily
public import TiltedIsing.Impl.Reference.GMT20FiniteModelParameters
public import TiltedIsing.Impl.Reference.GMT17TwoBlockGrassmann
public import TiltedIsing.Impl.Reference.C3SeedOrderedFourier
public import TiltedIsing.Impl.Reference.C3QuarticSeedPhysicalUnits
public import TiltedIsing.Impl.Reference.C3AntiperiodizationCalibration
public import TiltedIsing.Impl.Reference.C3QuarticSampledSeed
public import TiltedIsing.Impl.Reference.PositionShellContacts
public import TiltedIsing.Impl.RG.ReferencePlanarSampledKernel
public import TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingPhase
public import TiltedIsing.Impl.RG.MultiscaleRecursion
import Mathlib.Tactic

/-! # The source-pinned calibrated marked UV endpoint -/

@[expose] public section

open Filter MeasureTheory Metric Set TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open scoped Topology ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.TwoBlock

noncomputable def markedUVOrders (G : AdaptedInfraredCutoffData) (w : ℤˣ)
    (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) :
    ℕ → VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ := by
  let s := packet7InitialRadius G / 2
  let K := Set.Icc s s
  let v : K := ⟨s, le_rfl, le_rfl⟩
  have hp : K ⊆ Set.Ioi 0 := fun _ hx => (packet7C3PositionScale_pos G).trans_le hx.1
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have he : 0 < ε := by unfold ε; positivity
  have hs : Real.sqrt 1000 * ε ≤ 1/64 := by
    unfold ε; rw [mul_inv_le_iff₀ (by positivity)]; nlinarith only [Real.sqrt_nonneg 1000]
  let H := nativeUVC3Top_planeDiagonal_on_compact K isCompact_Icc hp ε he hs ⟨1, by norm_num⟩
  let h := H.choose_spec.2.choose_spec.2 f 1 hf (fun _ => decide (w = 1)) β (.inr 0)
  exact h.choose_spec.choose v

abbrev MarkedMeasures := (f : ℕ) → (Fin f → Bool × Bool) →
  VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ

noncomputable def markedUVRead (G : AdaptedInfraredCutoffData) (μ : MarkedMeasures) :
    JetKernel G.shell.p := by
  classical
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G)
    (packet7InitialRadius G / 2) (packet7C3PositionScale_pos G)).symm
  let k := (jetF54SamplingKernel G).kernel G.shell 0
  exact JetKernel.ofRelative G.shell.p fun n a y =>
    let f := n+1
    let β := packet7C3SeedLabelEquiv G f (fun i => referenceTorus_jetToLabel (a i).1)
    let E (x : (Fin f ⊕ Fin 1) → ℝ × ℝ) : Fin (f+1) → ℝ × ℝ :=
      Fin.snoc (fun i => e (x (.inl i))) (e (x (.inr 0)))
    if ∀ i, (a i).2 = JetMultiIndex.zero then
      (f.factorial : ℂ) * (packet7C3SeedPhysicalFactor G f : ℂ) *
        ∑' b : ℤ × ℤ, referencePlanar_sampledValue k ((μ f β).map E)
          (Fin.snoc y.val b) * o4WardSamplingPhase 0 (rgIntegerDisplacement b)
    else 0

noncomputable def markedUVRaw (G : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) :
    JetKernel G.shell.p := by
  classical
  let P := packet7C3Parameters G
  let u := g / (P.discriminant : ℂ)
  let c : ℂ := (((packet7InitialRadius G / 2) * P.sqrtDisc : ℝ) : ℂ)⁻¹
  let bare : MarkedMeasures
    | 2, β => if β = nativePositionLocalPairColors (decide (w = 1))
              then VectorMeasure.dirac 0 c else 0
    | _, _ => 0
  let V := fun f (hf : 2 ≤ f ∧ Even f) => markedUVOrders G w f hf.1
  exact (markedUVRead G bare).add (JetKernel.tsum fun r : ℕ =>
    markedUVRead G fun f β => if hf : 2 ≤ f ∧ Even f then
      nativeUVMarkedMeasure u c V ⟨⟨f, hf⟩, r, β⟩ else 0)

noncomputable def packet7C3SelectedMarkedUVEndpoint (G : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) : JetKernel G.shell.p :=
  (markedUVRaw G g w).smul (packet7C3ComplexOutgoingDensity G g 0 w)⁻¹

def markedUVDepthOne (G : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint)
    (B : Σ I : Fin 2 → Type, NativePositionWordLabels I) (seed : NativePositionWords B.2)
    (g : ℂ) (w : ℤˣ) : Prop := by
  classical
  let c := packet7InitialRadius G
  let Y := nativePositionPlaneTrack B G g w 0 seed 1
  let b := packet7C3ComplexOutgoingDensity G g 1 w
  exact ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < c/2*L, ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
    (∀ X, read (nativeReceivingLowModeProjection c L 1 X) = read X) →
    HasSum (fun l => read (nativePositionTorusTrackRow B G 1 L hT 1 Y l -
      if l = NativePositionShellLabel.contact (nativePositionLocalPairColors (decide (w = 1))) then
        b • nativeSourceUnit G g w L 1 else 0))
      (read (nativeReceivingLowModeProjection c L 1 (targetS G ν (markedUVRaw G) g w 0 L 1)))

def markedUVDepthOneCalibration (G : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint)
    (g : ℂ) (w : ℤˣ) (L : ℝ) : Prop :=
  packet7C3CalibratedAntiperiodization G L
      (markedFlow G ν (packet7C3SelectedMarkedUVEndpoint G) g w 1) -
    packet7C3ComplexDensity G g 1 w • nativeSourceUnit G g w L 1 =
  (packet7C3ComplexOutgoingDensity G g 0 w)⁻¹ • targetS G ν (markedUVRaw G) g w 0 L 1

end TiltedIsing.Impl.Reference.Packet7R1
