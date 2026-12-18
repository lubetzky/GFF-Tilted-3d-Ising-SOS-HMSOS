-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3NativeSampledOrdinary
public import TiltedIsing.Impl.Reference.LatticeNormTransfer
public import TiltedIsing.Impl.Reference.LatticeComparisonNorm
public import TiltedIsing.Impl.Reference.LatticeReadout
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticeScaledRow
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlane

/-! # Lattice-convention native and sampled coefficients -/

public section

open Filter Metric MeasureTheory
open scoped BigOperators Topology ENNReal NNReal

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG
open TiltedIsing.Impl.Reference.Packet7R1

/-- The external-leg reconstruction kernel on the selected C.3 chart. Its
Fourier multiplier is the Gevrey cutoff, and it is applied separately to
every occurrence before a coefficient measure is integrated. -/
@[expose] noncomputable def packet7C3NativeP
    (G : AdaptedInfraredCutoffData) (j : ℕ) : ℝ × ℝ → ℂ :=
  (jetF54SamplingKernel G).kernel G.shell j

/-- The lattice-convention coefficient of a pinned continuum row: each leg
of the signed coefficient measure is composed with the same native P kernel.
This is a coefficient lift, before exterior-algebra evaluation. -/
@[expose] noncomputable def packet7C3NativePComposition
    (G : AdaptedInfraredCutoffData) (j : ℕ) {n : ℕ}
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    (y : RGAnchoredPositionTuple n) : ℂ :=
  referencePlanar_sampledValue (packet7C3NativeP G j) μ y.val

/-- The P-composed pinned row obeys the weighted transfer estimate. The
right side is the original signed coefficient mass; the factor is the
per-leg Gevrey reconstruction cost. -/
theorem packet7C3NativePComposition_weighted
    (G : AdaptedInfraredCutoffData) (j n : ℕ) (s κ : ℝ) (hκ : 0 ≤ κ)
    (B : ℝ≥0∞) (hrow : ∀ x : ℝ × ℝ,
      (∑' z : ℤ × ℤ, ENNReal.ofReal
        (referenceUV_steinerEdgeWeight κ (s • x) (s • rgIntegerDisplacement z)) *
        ‖packet7C3NativeP G j (x - rgIntegerDisplacement z)‖ₑ) ≤ B)
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0) :
    (∑' y : RGAnchoredPositionTuple n,
      referencePlanar_steinerWeight κ
        (fun i => s • rgIntegerDisplacement (y.val i)) *
        ‖packet7C3NativePComposition G j μ y‖ₑ) ≤
      B ^ (n + 1) * ∫⁻ u, referencePlanar_steinerWeight κ (fun i => s • u i)
        ∂μ.variation := by
  simpa only [packet7C3NativePComposition, packet7C3NativeP] using
    nativeUVC3_sampledValue_scaledWeight_le s κ hκ
      (packet7C3NativeP G j)
      ((jetF54SamplingKernel G).continuous G.shell j).measurable B
      hrow n μ hpin

/-- Unit-modulus period and chirality twists do not change the absolute
weighted P-composition estimate. The phase is multiplied only after the
signed coefficient row has been assembled. -/
theorem packet7C3NativePComposition_twisted_weighted
    (G : AdaptedInfraredCutoffData) (j n : ℕ) (s κ : ℝ) (hκ : 0 ≤ κ)
    (B : ℝ≥0∞) (hrow : ∀ x : ℝ × ℝ,
      (∑' z : ℤ × ℤ, ENNReal.ofReal
        (referenceUV_steinerEdgeWeight κ (s • x) (s • rgIntegerDisplacement z)) *
        ‖packet7C3NativeP G j (x - rgIntegerDisplacement z)‖ₑ) ≤ B)
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0)
    (phase : RGAnchoredPositionTuple n → ℂ)
    (hphase : ∀ y, ‖phase y‖ = 1) :
    (∑' y : RGAnchoredPositionTuple n,
      referencePlanar_steinerWeight κ
        (fun i => s • rgIntegerDisplacement (y.val i)) *
        ‖packet7C3NativePComposition G j μ y * phase y‖ₑ) ≤
      B ^ (n + 1) * ∫⁻ u, referencePlanar_steinerWeight κ (fun i => s • u i)
        ∂μ.variation := by
  calc
    (∑' y : RGAnchoredPositionTuple n,
      referencePlanar_steinerWeight κ
        (fun i => s • rgIntegerDisplacement (y.val i)) *
        ‖packet7C3NativePComposition G j μ y * phase y‖ₑ) ≤
      ∑' y : RGAnchoredPositionTuple n,
        referencePlanar_steinerWeight κ
          (fun i => s • rgIntegerDisplacement (y.val i)) *
          ‖packet7C3NativePComposition G j μ y‖ₑ := by
      apply ENNReal.tsum_le_tsum
      intro y
      have hphaseE : ‖phase y‖ₑ = 1 := by
        rw [← ofReal_norm (phase y), hphase y, ENNReal.ofReal_one]
      rw [enorm_mul, hphaseE, mul_one]
    _ ≤ B ^ (n + 1) * ∫⁻ u,
        referencePlanar_steinerWeight κ (fun i => s • u i) ∂μ.variation :=
      packet7C3NativePComposition_weighted G j n s κ hκ B hrow μ hpin

/-- Once the per-row P-composition estimate has been put in the torus
Steiner weight, the labelled-family transfer absorbs the cost per fermion
into `B * ρ` and leaves exactly `B ^ m` for the `m` source slots. -/
theorem packet7C3NativePComposition_latticeFamilyTransfer
    {I : Type*} {m : ℕ} (f : I → ℕ) (T κ ρ s r : ℝ)
    [Fact (0 < r*T)] (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (B : ℝ≥0)
    (U V : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hrow : ∀ l,
      (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ
        (fun i => r • x i) ∂(V l).variation) ≤
        (B : ℝ≥0∞) ^ (f l + m) *
          ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ
            (fun i => r • x i) ∂(U l).variation) :
    nativeJetFamilyMass f T κ ρ s r dirs V ≤
      (B : ℝ≥0∞) ^ m * nativeJetFamilyMass f T κ ((B : ℝ) * ρ) s r dirs U :=
  nativeJetFamilyMass_le_of_legwiseReconstruction f T κ ρ s r dirs B U V hrow

/-- The P-composition has the same conserved Fourier readout as its
continuum signed coefficient measure on the multiplier plateau. This
identity includes contact measures because the theorem is measure-valued,
not an assertion about densities. -/
theorem packet7C3NativePComposition_fourier_readout
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) (j n : ℕ)
    (q : Fin (n + 1) → ℝ × ℝ)
    (hq : ∀ i, ‖q i‖ ≤ jetEnlargedSamplingRadius G j)
    (hzero : ∑ i, q i = 0)
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0) :
    let P := packet7C3Parameters G
    let e := (nativeUVC3PositionEquiv P s hs).symm
    let ν := μ.map (fun x => e ∘ x)
    Summable (fun y : RGAnchoredPositionTuple n =>
      packet7C3NativePComposition G j ν y *
        ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))) ∧
    (∑' y : RGAnchoredPositionTuple n,
      packet7C3NativePComposition G j ν y *
        ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))) =
      ∫ᵛ x, (∏ i, o4WardSamplingPhase (s⁻¹ • (packet7C3Parameters G).chartInv (q i))
        (x i)) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  simpa only [packet7C3NativePComposition, packet7C3NativeP] using
    packet7C3PlaneSample_fourier G s hs j n q hq hzero μ hpin

/-- The P-composition preserves every mixed zero-relative-momentum jet of
the conserved pairing. In particular, a contact coefficient at the pinned
origin is unchanged. -/
theorem packet7C3NativePComposition_iteratedJet
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) (j n d : ℕ)
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0)
    (b : (Fin n → ℝ × ℝ) → ℂ) :
    let P := packet7C3Parameters G
    let e := (nativeUVC3PositionEquiv P s hs).symm
    let ν := μ.map (fun x => e ∘ x)
    let q (p : Fin n → ℝ × ℝ) := Fin.cons (-∑ i, p i) p
    iteratedFDeriv ℝ d
      (fun p => b p * ∑' y : RGAnchoredPositionTuple n,
        packet7C3NativePComposition G j ν y *
          ∏ i, o4WardSamplingPhase (q p i) (rgIntegerDisplacement (y.val i))) 0 =
    iteratedFDeriv ℝ d (fun p => b p * ∫ᵛ x,
      (∏ i, o4WardSamplingPhase (s⁻¹ • P.chartInv (q p i)) (x i))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) 0 := by
  simpa only [packet7C3NativePComposition, packet7C3NativeP] using
    nativeJetPlaneSample_iteratedFDeriv_zero G s hs j n d μ hpin b

/-- The pinned contact coefficient, including every zero-relative-momentum
jet, is unchanged by the P-composition. -/
theorem packet7C3NativePComposition_contact_iteratedJet
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) (j n d : ℕ)
    (a : ℂ) (b : (Fin n → ℝ × ℝ) → ℂ) :
    let P := packet7C3Parameters G
    let e := (nativeUVC3PositionEquiv P s hs).symm
    let μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ := VectorMeasure.dirac 0 a
    let ν := μ.map (fun x => e ∘ x)
    let q (p : Fin n → ℝ × ℝ) := Fin.cons (-∑ i, p i) p
    iteratedFDeriv ℝ d
      (fun p => b p * ∑' y : RGAnchoredPositionTuple n,
        packet7C3NativePComposition G j ν y *
          ∏ i, o4WardSamplingPhase (q p i) (rgIntegerDisplacement (y.val i))) 0 =
    iteratedFDeriv ℝ d (fun p => b p * a) 0 := by
  simpa only [packet7C3NativePComposition, packet7C3NativeP] using
    nativeJetPlaneSample_contact_iteratedFDeriv_zero G s hs j n d a b

/-- The generic lattice-convention comparison. `native` and `sampled` are
aligned signed coefficient lifts on the same chart lattice. Exterior
readouts are intentionally absent here; they are applied only after this
coefficient comparison. -/
@[expose] def NativeSampledAtLattice
    {I : Type*} {m : ℕ} (f : I → ℕ)
    (period : ℝ → ℝ) (κ ρ : ℝ) (radius : ℕ → ℝ)
    (dirs : ℕ → ∀ i, Fin (f i) → List (Fin 2))
    (site : ℝ → ℤ × ℤ → ℝ × ℝ)
    (native sampled : ∀ (g : ℂ) (j : ℕ) (L : ℝ),
      nativeJetLatticeFamilies m f (period L) κ ρ (radius j) (radius j)
        (dirs j) (site L)) (R ε : ℝ) (j : ℕ) : Prop :=
  0 < R ∧ 0 < ε ∧ ∀ g : ℂ, g ∈ ball (0 : ℂ) R →
    Tendsto (fun L : ℝ => nativeJetLatticeRealNorm m f (period L) κ ρ
      (radius j) (radius j) (dirs j) (site L)
      (native g j L - sampled g j L))
      atTop (𝓝 0)

/-- The selected ordinary comparison in the lattice convention. Its only
coefficient-lift inputs are the maps from the actual selected native shell
input and the actual sampled `flowInput`; the seed, history, and prefix guard
are fixed by the selected C.3 chart. -/
@[expose] def NativeSampledAtOrdinaryLattice
    (G : AdaptedInfraredCutoffData)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    {Label : Type*} (f : Label → ℕ)
    (dirs : ℕ → ∀ l, Fin (f l) → List (Fin 2))
    (κ ρ : ℝ) (radius : ℕ → ℝ) (site : ℝ → ℤ × ℤ → ℝ × ℝ)
    (nativeLift : ∀ (g : ℂ) (j : ℕ) (L : ℝ),
      TwoBlock.Alg (irDim (packet7InitialRadius G) L) →
        nativeJetLatticeFamilies 0 f ((packet7InitialRadius G / 2) * L) κ ρ
          (radius j) (radius j) (dirs j) (site L))
    (sampledLift : ∀ (g : ℂ) (j : ℕ) (L : ℝ),
      JetKernel G.shell.p →
        nativeJetLatticeFamilies 0 f ((packet7InitialRadius G / 2) * L) κ ρ
          (radius j) (radius j) (dirs j) (site L))
    (R ε : ℝ) (j : ℕ) : Prop :=
  0 < R ∧ 0 < ε ∧ ∀ g : ℂ, g ∈ ball (0 : ℂ) R →
    (∀ k ≤ j, ‖packet7C3ComplexQuartic G k g‖ ≤ ε) →
      let P := packet7C3Parameters G
      let c := packet7InitialRadius G
      let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
      let z k := P.scalarRatio (limitLocalValues c (V k))
      let H := packet7C3NativeOrdinaryHistory G g
      let I := packet7C3SampledOrdinarySeed G ν (1 + z 0)
      let K := sourceRGIntegration G (criticalComplexShells G z true)
      Tendsto (fun L : ℝ => nativeJetLatticeRealNorm 0 f (c / 2 * L) κ ρ
        (radius j) (radius j) (dirs j) (site L)
        (nativeLift g j L (gmt20NativeShellInput P c L (z j) (V j L)) -
          sampledLift g j L (@JetKernelIntegration.flowInput (jetF54SamplingKernel G) _
            K G.shell H I j))) atTop (𝓝 0)

/-- Explicit domination required of the derivative-labelled lattice norm.
Convergence of the coefficient lifts implies the two finite-volume
readouts and the local-value limit. This remains a separate
premise of each ordinary comparison use. -/
@[expose] def Packet7C3OrdinaryLatticeNormControlsReadouts
    (G : AdaptedInfraredCutoffData)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    {Label : Type*} (f : Label → ℕ)
    (dirs : ℕ → ∀ l, Fin (f l) → List (Fin 2))
    (κ ρ : ℝ) (radius : ℕ → ℝ) (site : ℝ → ℤ × ℤ → ℝ × ℝ)
    (nativeLift : ∀ (g : ℂ) (j : ℕ) (L : ℝ),
      TwoBlock.Alg (irDim (packet7InitialRadius G) L) →
        nativeJetLatticeFamilies 0 f ((packet7InitialRadius G / 2) * L) κ ρ
          (radius j) (radius j) (dirs j) (site L))
    (sampledLift : ∀ (g : ℂ) (j : ℕ) (L : ℝ),
      JetKernel G.shell.p →
        nativeJetLatticeFamilies 0 f ((packet7InitialRadius G / 2) * L) κ ρ
          (radius j) (radius j) (dirs j) (site L))
    (R ε : ℝ) : Prop :=
  ∀ g : ℂ, g ∈ ball (0 : ℂ) R → ∀ j : ℕ,
    (∀ k ≤ j, ‖packet7C3ComplexQuartic G k g‖ ≤ ε) →
      let P := packet7C3Parameters G
      let c := packet7InitialRadius G
      let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
      let z k := P.scalarRatio (limitLocalValues c (V k))
      let H := packet7C3NativeOrdinaryHistory G g
      let I := packet7C3SampledOrdinarySeed G ν (1 + z 0)
      let K := sourceRGIntegration G (criticalComplexShells G z true)
      let ζ := 1 + z (j + 1)
      let d := linearDispersion G.shell 0 (jetMomentumBasis 0)
      let B := jetFlowLocalEncode (jetFlowBetaFromWithSampling K G.shell H I j)
      (Tendsto (fun L : ℝ => nativeJetLatticeRealNorm 0 f (c / 2 * L) κ ρ
        (radius j) (radius j) (dirs j) (site L)
        (nativeLift g j L (gmt20NativeShellInput P c L (z j) (V j L)) -
          sampledLift g j L (@JetKernelIntegration.flowInput (jetF54SamplingKernel G) _
            K G.shell H I j))) atTop (𝓝 0) →
        LocalValuesConverge c (V j) ∧
        Tendsto (fun L : ℝ =>
          ((finiteLocalValues c L
            (V (j + 1) L - gmt20NativeShellInput P c L (z j) (V j L))).grad 1).2)
          atTop (𝓝 (-(P.sqrtDisc : ℂ) * (ζ * B.2.1 0 0 / d))) ∧
        Tendsto (fun L => quarticKernel c L
          (V (j + 1) L - gmt20NativeShellInput P c L (z j) (V j L)))
          atTop (𝓝 (ζ ^ 2 * B.2.2)))

/-- Once the comparison norm has the stated readout domination, the lattice
comparison supplies the ordinary restart readouts at every guarded depth. -/
theorem packet7C3NativeOrdinaryLatticeReadouts_of_nativeSampledAt
    (G : AdaptedInfraredCutoffData)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    {Label : Type*} (f : Label → ℕ)
    (dirs : ℕ → ∀ l, Fin (f l) → List (Fin 2))
    (κ ρ : ℝ) (radius : ℕ → ℝ) (site : ℝ → ℤ × ℤ → ℝ × ℝ)
    (nativeLift : ∀ (g : ℂ) (j : ℕ) (L : ℝ),
      TwoBlock.Alg (irDim (packet7InitialRadius G) L) →
        nativeJetLatticeFamilies 0 f ((packet7InitialRadius G / 2) * L) κ ρ
          (radius j) (radius j) (dirs j) (site L))
    (sampledLift : ∀ (g : ℂ) (j : ℕ) (L : ℝ),
      JetKernel G.shell.p →
        nativeJetLatticeFamilies 0 f ((packet7InitialRadius G / 2) * L) κ ρ
          (radius j) (radius j) (dirs j) (site L))
    (R ε : ℝ)
    (hControls : Packet7C3OrdinaryLatticeNormControlsReadouts G ν f dirs
      κ ρ radius site nativeLift sampledLift R ε)
    (hSampled : ∀ j, NativeSampledAtOrdinaryLattice G ν f dirs κ ρ radius site
      nativeLift sampledLift R ε j) :
    ∀ (g : ℂ), g ∈ ball (0 : ℂ) R → ∀ j : ℕ,
      (∀ k ≤ j, ‖packet7C3ComplexQuartic G k g‖ ≤ ε) →
        let P := packet7C3Parameters G
        let c := packet7InitialRadius G
        let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
        let z k := P.scalarRatio (limitLocalValues c (V k))
        let H := packet7C3NativeOrdinaryHistory G g
        let I := packet7C3SampledOrdinarySeed G ν (1 + z 0)
        let K := sourceRGIntegration G (criticalComplexShells G z true)
        let ζ := 1 + z (j + 1)
        let d := linearDispersion G.shell 0 (jetMomentumBasis 0)
        let B := jetFlowLocalEncode (jetFlowBetaFromWithSampling K G.shell H I j)
        LocalValuesConverge c (V j) ∧
        Tendsto (fun L : ℝ =>
          ((finiteLocalValues c L
            (V (j + 1) L - gmt20NativeShellInput P c L (z j) (V j L))).grad 1).2)
          atTop (𝓝 (-(P.sqrtDisc : ℂ) * (ζ * B.2.1 0 0 / d))) ∧
        Tendsto (fun L => quarticKernel c L
          (V (j + 1) L - gmt20NativeShellInput P c L (z j) (V j L)))
          atTop (𝓝 (ζ ^ 2 * B.2.2)) := by
  intro g hg j hprefix
  have hlim := (hSampled j).2.2 g hg hprefix
  exact hControls g hg j hprefix hlim

/-- The one-source coefficient comparison on the same lattice carrier.
The native object is the actual C.3 potential with one source insertion;
the sampled object is the selected ordinary `flowInput`, passed through its
one-source coefficient-lift map. The maps return aligned signed lattice
families, and the real labelled mass is taken only after subtraction. -/
@[expose] def NativeSampledAtOneSourceLattice
    (G : AdaptedInfraredCutoffData)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    {Label : Type*} (f : Label → ℕ)
    (dirs : ℕ → ∀ l, Fin (f l) → List (Fin 2))
    (κ ρ : ℝ) (radius : ℕ → ℝ)
    (site : ℝ → ℤ × ℤ → ℝ × ℝ)
    (nativeLift : ∀ (g : ℂ) (j : ℕ) (L : ℝ) (w : ℤˣ),
      TwoBlock.Alg (irDim (packet7InitialRadius G) L) →
        nativeJetLatticeFamilies 1 f ((packet7InitialRadius G / 2) * L)
          κ ρ (radius j) (radius j) (dirs j) (site L))
    (sampledLift : ∀ (g : ℂ) (j : ℕ) (L : ℝ) (w : ℤˣ),
      JetKernel G.shell.p →
        nativeJetLatticeFamilies 1 f ((packet7InitialRadius G / 2) * L)
          κ ρ (radius j) (radius j) (dirs j) (site L))
    (R ε : ℝ) (j : ℕ) : Prop :=
  0 < R ∧ 0 < ε ∧ ∀ g : ℂ, g ∈ ball (0 : ℂ) R →
    (∀ k ≤ j, ‖packet7C3ComplexQuartic G k g‖ ≤ ε) →
      let P := packet7C3Parameters G
      let c := packet7InitialRadius G
      let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
      let H := packet7C3NativeOrdinaryHistory G g
      let z k := P.scalarRatio (limitLocalValues c (V k))
      let I := packet7C3SampledOrdinarySeed G ν (1 + z 0)
      let K := sourceRGIntegration G (criticalComplexShells G z true)
      ∀ w : ℤˣ,
        Tendsto (fun L : ℝ => nativeJetLatticeRealNorm 1 f
          ((c / 2) * L) κ ρ (radius j) (radius j) (dirs j) (site L)
          (nativeLift g j L w
              (gmt20NativeSourcePotential P packet7C3UVProfile c packet7Gaussian
                g w w j L) -
            sampledLift g j L w
              (@JetKernelIntegration.flowInput (jetF54SamplingKernel G) _
                K G.shell H I j))) atTop (𝓝 0)

end TiltedIsing.Impl.Reference
