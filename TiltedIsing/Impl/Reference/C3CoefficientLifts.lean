-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3NativePCompositionCarrier
public import TiltedIsing.Impl.Reference.C3SampledFiniteCarrier
public import TiltedIsing.Impl.Reference.C3NativeSampledOrdinary
public import TiltedIsing.Impl.Reference.C3NativeCoefficientCarrier
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledInput
import TiltedIsing.Impl.Reference.LatticeComparisonNorm

/-! # Coefficient lifts for the selected C.3 comparison

This module exposes the native P-composition and selected sampled input on
the same integer-address lattice. The native coefficient extraction is a
single-depth component of the joint restart state: its labels are selected
after the coupling and prefix guard, and the joint induction supplies each
successor state.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 GMT20Parameters
open Packet7R1 TwoBlock

/-- Compose every pinned native coefficient row with the selected C.3
reconstruction multiplier, then place the signed row on its integer-address
lattice. The coefficient label and ordered occurrence addresses are kept
unchanged. -/
@[expose] noncomputable def packet7C3NativeCoefficientLift
    (G : AdaptedInfraredCutoffData) (j : ℕ) {Label : Type*}
    (n : Label → ℕ)
    (μ : ∀ a, VectorMeasure (Fin (n a + 1) → ℝ × ℝ) ℂ) :
    ∀ a, VectorMeasure ((Fin (n a + 1) ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  fun a => packet7C3NativePCompositionCoefficientMeasure G j
    ((μ a).map (fun x => (nativeUVC3PositionEquiv (packet7C3Parameters G)
      (packet7InitialRadius G / 2) (packet7C3PositionScale_pos G)).symm ∘ x))

/-- The P-composed native coefficient readout is the original native
Fourier coefficient readout on the plateau. The equality is rowwise
and so preserves contact rows and all coefficient labels. -/
theorem packet7C3NativeCoefficientLift_fourier_readout
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) (j n : ℕ)
    (q : Fin (n + 1) → ℝ × ℝ)
    (hq : ∀ i, ‖q i‖ ≤ jetEnlargedSamplingRadius G j)
    (hzero : ∑ i, q i = 0)
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0)
    (hrows : Summable (fun y : RGAnchoredPositionTuple n =>
      ‖packet7C3NativePComposition G j
        (μ.map (fun x => (nativeUVC3PositionEquiv (packet7C3Parameters G)
          s hs).symm ∘ x)) y‖)) :
    (∫ᵛ x, (∏ i, o4WardSamplingPhase (q i) (x (.inl i)))
      ∂[ContinuousLinearMap.mul ℝ ℂ;
        packet7C3NativePCompositionCoefficientMeasure G j
          (μ.map (fun x => (nativeUVC3PositionEquiv (packet7C3Parameters G)
            s hs).symm ∘ x))]) =
      ∫ᵛ x, (∏ i, o4WardSamplingPhase
        (s⁻¹ • (packet7C3Parameters G).chartInv (q i)) (x i))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  exact packet7C3NativePCompositionCoefficientMeasure_fourier_readout
    G s hs j n q hq hzero μ hpin hrows

/-- Package the P-composed native rows in the finite-mass carrier. The
finite-mass proof is explicit: it is the weighted estimate that must be
provided for the selected native rows. -/
@[expose] noncomputable def packet7C3NativeCoefficientLiftCarrier
    (G : AdaptedInfraredCutoffData) (j : ℕ) {Label : Type*}
    (n : Label → ℕ) (T κ ρ s r : ℝ)
    (dirs : ∀ a, Fin (n a + 1) → List (Fin 2))
    (μ : ∀ a, VectorMeasure (Fin (n a + 1) → ℝ × ℝ) ℂ)
    (hfinite : nativeJetFamilyMassAt (fun a => n a + 1) T κ ρ s r dirs
      (packet7C3NativeCoefficientLift G j n μ) < ⊤) :
    nativeJetFiniteFamilies 0 (fun a => n a + 1) T κ ρ s r dirs :=
  ⟨packet7C3NativeCoefficientLift G j n μ, hfinite⟩

/-- The native P-composed family is supported on the same integer-address
lattice used by the sampled coefficient map. -/
theorem packet7C3NativeCoefficientLiftCarrier_mem_lattice
    (G : AdaptedInfraredCutoffData) (j : ℕ) {Label : Type*}
    (n : Label → ℕ) (T κ ρ s r : ℝ)
    (dirs : ∀ a, Fin (n a + 1) → List (Fin 2))
    (μ : ∀ a, VectorMeasure (Fin (n a + 1) → ℝ × ℝ) ℂ)
    (hfinite : nativeJetFamilyMassAt (fun a => n a + 1) T κ ρ s r dirs
      (packet7C3NativeCoefficientLift G j n μ) < ⊤) :
    packet7C3NativeCoefficientLiftCarrier G j n T κ ρ s r dirs μ hfinite ∈
      nativeJetLatticeFamilies 0 (fun a => n a + 1) T κ ρ s r dirs
        rgIntegerDisplacement := by
  apply nativeJetLatticeFamilies_mem_of_map
    (m := 0) (f := fun a => n a + 1) T κ ρ s r dirs rgIntegerDisplacement
    (fun a y => Sum.elim (fun i => y.val i) Fin.elim0)
    (packet7C3NativeCoefficientLiftCarrier G j n T κ ρ s r dirs μ hfinite)
    (fun a => Measure.count.withDensityᵥ
      (fun y : RGAnchoredPositionTuple (n a) =>
        packet7C3NativePComposition G j
          ((μ a).map (fun x => (nativeUVC3PositionEquiv (packet7C3Parameters G)
            (packet7InitialRadius G / 2) (packet7C3PositionScale_pos G)).symm ∘ x)) y))
    (by
      intro a
      change packet7C3NativeCoefficientLift G j n μ a =
        (Measure.count.withDensityᵥ (fun y : RGAnchoredPositionTuple (n a) =>
          packet7C3NativePComposition G j
            ((μ a).map (fun x => (nativeUVC3PositionEquiv (packet7C3Parameters G)
              (packet7InitialRadius G / 2) (packet7C3PositionScale_pos G)).symm ∘ x)) y)).map
          (fun z => rgIntegerDisplacement ∘ Sum.elim (fun i => z.val i) Fin.elim0)
      unfold packet7C3NativeCoefficientLift packet7C3NativePCompositionCoefficientMeasure
      congr 1
      funext z i
      cases i with
      | inl i => rfl
      | inr k => exact Fin.elim0 k)

/-- The native map in the exact lattice-family type consumed by
`NativeSampledAtOrdinaryLattice`. Its only coefficient-side obligations are
the finite labelled-mass estimate and the actual shell readout identity
recorded in `Packet7C3NativeCoefficientLiftAt`. -/
@[expose] noncomputable def packet7C3NativeCoefficientLatticeLift
    (G : AdaptedInfraredCutoffData) (j : ℕ) {Label : Type*}
    (n : Label → ℕ) (T κ ρ s r : ℝ)
    (dirs : ∀ a, Fin (n a + 1) → List (Fin 2))
    (μ : ∀ a, VectorMeasure (Fin (n a + 1) → ℝ × ℝ) ℂ)
    (hfinite : nativeJetFamilyMassAt (fun a => n a + 1) T κ ρ s r dirs
      (packet7C3NativeCoefficientLift G j n μ) < ⊤) :
    nativeJetLatticeFamilies 0 (fun a => n a + 1) T κ ρ s r dirs
      rgIntegerDisplacement :=
  ⟨packet7C3NativeCoefficientLiftCarrier G j n T κ ρ s r dirs μ hfinite,
    packet7C3NativeCoefficientLiftCarrier_mem_lattice G j n T κ ρ s r dirs μ hfinite⟩

/-- The sampled lift on the comparison lattice is the actual selected
`flowInput`, with every sampled colour and derivative label retained. The
period and lattice addresses agree with the native P-composition above. -/
@[expose] noncomputable def packet7C3SelectedSampledCoefficientLift
    (G : AdaptedInfraredCutoffData) (L κ' ρ' s' r : ℝ)
    {K : JetKernel G.shell.p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    nativeJetFiniteFamilies 0 packet7C3SampledDegree
      ((packet7InitialRadius G / 2) * L) κ' ρ' s' r
      packet7C3SampledDirections :=
  ⟨packet7C3SampledRetainedMeasures (irDim (packet7InitialRadius G) L) K,
    packet7C3SampledRetainedMeasures_mem_of_finiteAt hK hκ hρ hs
      (irDim (packet7InitialRadius G) L) ((packet7InitialRadius G / 2) * L)
      κ' ρ' s' r⟩

/-- The sampled coefficient lift is supported on the same integer addresses
as the native P-composition. Each retained sector is the pushforward of its
counting-measure coefficient by `packet7C3SampledOccurrence`; discarded
sectors are zero. -/
theorem packet7C3SelectedSampledCoefficientLift_mem_lattice
    (G : AdaptedInfraredCutoffData) (L κ' ρ' s' r : ℝ)
    {K : JetKernel G.shell.p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    packet7C3SelectedSampledCoefficientLift G L κ' ρ' s' r hK hκ hρ hs ∈
      nativeJetLatticeFamilies 0 packet7C3SampledDegree
        ((packet7InitialRadius G / 2) * L) κ' ρ' s' r
        packet7C3SampledDirections rgIntegerDisplacement := by
  apply nativeJetLatticeFamilies_mem_of_map
    (m := 0) (f := packet7C3SampledDegree)
    ((packet7InitialRadius G / 2) * L) κ' ρ' s' r
    packet7C3SampledDirections rgIntegerDisplacement
    (fun a x => Sum.elim (fun i => x.val i) Fin.elim0)
    (packet7C3SelectedSampledCoefficientLift G L κ' ρ' s' r hK hκ hρ hs)
    (fun a => if a.1 < 2 * (2 * irDim (packet7InitialRadius G) L) then
      Measure.count.withDensityᵥ (fun x : RGAnchoredPositionTuple (a.1 + 1) =>
        K.value (a.1 + 1 + 1) a.2 x.val) else 0)
    (by
      intro a
      have hmap : packet7C3SampledOccurrence (n := a.1 + 1) =
          (fun z : RGAnchoredPositionTuple (a.1 + 1) =>
            rgIntegerDisplacement ∘ Sum.elim (fun i => z.val i) Fin.elim0) := by
        funext z i
        cases i with
        | inl i => rfl
        | inr k => exact Fin.elim0 k
      by_cases hcut : a.1 < 2 * (2 * irDim (packet7InitialRadius G) L)
      · simp [packet7C3SelectedSampledCoefficientLift,
          packet7C3SampledRetainedMeasures, packet7C3SampledOrdinaryMeasures,
          packet7C3SampledCoefficientMeasure, hcut, hmap]
        rfl
      · simp [packet7C3SelectedSampledCoefficientLift,
          packet7C3SampledRetainedMeasures, packet7C3SampledOrdinaryMeasures,
          packet7C3SampledCoefficientMeasure, hcut, hmap])

/-- The selected sampled map in the exact lattice-family type consumed by
`NativeSampledAtOrdinaryLattice`, at the selected period and derivative radius. -/
@[expose] noncomputable def packet7C3SelectedSampledCoefficientLatticeLift
    (G : AdaptedInfraredCutoffData) (L κ' ρ' s' r : ℝ)
    {K : JetKernel G.shell.p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    nativeJetLatticeFamilies 0 packet7C3SampledDegree
      ((packet7InitialRadius G / 2) * L) κ' ρ' s' r
      packet7C3SampledDirections rgIntegerDisplacement :=
  ⟨packet7C3SelectedSampledCoefficientLift G L κ' ρ' s' r hK hκ hρ hs,
    packet7C3SelectedSampledCoefficientLift_mem_lattice
      G L κ' ρ' s' r hK hκ hρ hs⟩

/-- Readout of the sampled lattice lift is exactly the selected sampled
antiperiodization. In particular this applies when `K` is the depth-`j`
`JetKernelIntegration.flowInput` used by the ordinary comparison. -/
theorem packet7C3SelectedSampledCoefficientLift_readout
    (G : AdaptedInfraredCutoffData) (L κ' ρ' s' r : ℝ)
    {K : JetKernel G.shell.p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    packet7C3ReadSampledOrdinaryMeasures (M := Packet7C3NativeMode G L)
      (d := irDim (packet7InitialRadius G) L) (p := G.shell.p)
      Prod.fst (packet7C3NativeModeMomentum G L)
      (packet7C3NativeModeGenerator G L)
      (fun n => (((L : ℂ) ^ 2) ^ (n + 1) * ((n + 2).factorial : ℂ))⁻¹)
      (packet7C3SelectedSampledCoefficientLift G L κ' ρ' s' r hK hκ hρ hs).val =
    packet7C3AntiperiodizeOrdinary G L K := by
  simpa only [packet7C3SelectedSampledCoefficientLift,
    packet7C3AntiperiodizeOrdinary] using
      packet7C3ReadSampledRetainedMeasures_eq_calibratedAntiperiodization
        G L hK hκ hρ hs

/-- One depth's native coefficient-extraction component in the joint
restart state. The coupling is fixed before the extraction data is chosen,
and the only coupling range is the common disc `ball 0 R` under the quartic
prefix guard through depth `j`. Thus labels, colours, directions, weights,
radius, and amplitude may be chosen for this guarded state entry; no
uniformity of those choices over `g` is asserted. The coefficient family is
required only eventually in the period variable. The base entry is supplied
by the depth-one labelled extraction, and the joint induction must produce
successor entries by reconstructing them on a common signed label set. This
definition does not assert an independent all-depth extraction premise. -/
@[expose] def Packet7C3NativeCoefficientLiftAt
    (G : AdaptedInfraredCutoffData)
    (R ε : ℝ) (g : ℂ) (j : ℕ)
    : Prop :=
  0 < R ∧ 0 < ε ∧
  ∀ (_hg : g ∈ Metric.ball (0 : ℂ) R)
    (_hprefix : ∀ k ≤ j, ‖packet7C3ComplexQuartic G k g‖ ≤ ε),
    ∃ (Label : Type*) (n : Label → ℕ)
    (β : ∀ a, Fin (n a + 1) → Bool × Bool)
    (dirs : ∀ a, Fin (n a + 1) → List (Fin 2))
    (κ ρ radius : ℝ) (amplitude : ℂ),
    ∃ μ : ∀ L : ℝ, ∀ a, VectorMeasure (Fin (n a + 1) → ℝ × ℝ) ℂ,
      ∀ᶠ L : ℝ in atTop,
        ∀ hT : 0 < (packet7InitialRadius G / 2) * L,
          let P := packet7C3Parameters G
          let c := packet7InitialRadius G
          let T := c / 2 * L
          letI periodPositive : Fact (0 < T) := ⟨by simpa [T, c] using hT⟩
          let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
          let z k := P.scalarRatio (limitLocalValues c (V k))
          let native := gmt20NativeShellInput P c L (z j) (V j L)
          let rows a := nativeOrdinaryPairedJetWord c L T amplitude
            (β a) (dirs a) (packet7C3SquareOccurrenceMeasure G
              (packet7C3NativeCoefficientLift G j n (μ L) a))
          nativeJetFamilyMassAt (fun a => n a + 1) T κ ρ radius radius dirs
            (packet7C3NativeCoefficientLift G j n (μ L)) < ⊤ ∧
          ∀ read : TwoBlock.Alg (irDim c L) →ₗ[ℂ] ℂ,
            (∀ X, read (nativeReceivingLowModeProjection c L j X) = read X) →
          HasSum (fun a => read (rows a))
            (read (nativeReceivingLowModeProjection c L j native))

/-- The coefficient-lift condition is carried as a conjunct of the depth-j
joint-induction state. `R1State` denotes the other components of that state,
including the quartic prefix information. This packages one guarded depth
entry only: the base entry comes from the depth-one labelled extraction, and
the successor entry must be reconstructed on the common signed label set.
It therefore gives the joint induction a state component, not an independent
all-depth extraction premise. -/
@[expose] def Packet7C3JointInductionState.{u}
    (G : AdaptedInfraredCutoffData) (R ε : ℝ)
    (R1State : ℂ → ℕ → Prop) (g : ℂ) (j : ℕ) : Prop :=
  R1State g j ∧ Packet7C3NativeCoefficientLiftAt.{u} G R ε g j

end TiltedIsing.Impl.Reference
