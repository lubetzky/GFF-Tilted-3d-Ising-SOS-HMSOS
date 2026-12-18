-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W1SelectedPhysical
public import TiltedIsing.Impl.Reference.SelectedMarkedUVEndpoint
public import TiltedIsing.External.GMT17Proposition10
import TiltedIsing.Impl.Reference.W4DepthOneJointState
import TiltedIsing.Impl.Reference.W4DepthOneSmall
import TiltedIsing.Impl.Reference.W4FirstShellQuarticInput12
import TiltedIsing.Impl.Reference.NativeCoefficientGuardedSeed
import TiltedIsing.Impl.Reference.NativeComplexDisc
import Mathlib.Tactic

/-! # The depth-zero instance of `Packet7W1SelectedPhysical`: the clauses without a producer

`Packet7W4SelectedDepthZeroInstance` is the depth-zero instance of the consumer
`Packet7W1SelectedPhysical`, in the consumer's quantifier order: for a fixed chart `i` and fixed
constants, every `g` in the disc with the depth-zero `Prefix` satisfies the plane-mass and seed block
and `Packet7W1SelectedPhysicalAtDepth` at depth zero.  The remaining clauses are named below as
`Prop`s, each literally the corresponding clause of the consumer at `j = 0`. -/

@[expose] public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}

/-- The torus period words `U` of the consumer. -/
abbrev Packet7W4TorusWords (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (R κ ρ : ℝ) : Type _ :=
  ∀ (_z : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R}) (j : ℕ) (L : ℝ), NativePositionPeriodWords
    (nativePositionTrackLabels (Packet7W1SelectedCombinedBase
      (packet7C3SelectedChart P i) 1) (Nat.succ j)).2
    (packet7InitialRadius (packet7C3SelectedChart P i)/2*L) κ ρ (((2 : ℝ)^Nat.succ j)⁻¹)

/-- The plane words `V` of the consumer. -/
abbrev Packet7W4PlaneWords (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (R κ ρ : ℝ) : Type _ :=
  ∀ (_z : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R}) (j : ℕ), NativePositionPlaneWords
    (nativePositionTrackLabels (Packet7W1SelectedCombinedBase
      (packet7C3SelectedChart P i) 1) (Nat.succ j)).2 κ ρ (((2 : ℝ)^Nat.succ j)⁻¹)

/-- **The word identities of the consumer at `j = 0`** (clauses
`W1SelectedPhysical.lean`): the period words `U` and plane words `V` of the
consumer are the outgoing and centered tracks.  These constrain the choice of `U` and `V`; they
carry no estimate. -/
def Packet7W4DepthZeroWords (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (R ε κ ρ : ℝ)
    (seedT : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (seedP : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (U : Packet7W4TorusWords P i R κ ρ) (V : Packet7W4PlaneWords P i R κ ρ) : Prop :=
  ∀ g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R}, Prefix (packet7C3SelectedChart P i) R ε g.1 0 →
    let G := packet7C3SelectedChart P i
    let base := Packet7W1SelectedCombinedBase G 1
    let b₀ := packet7C3ComplexOutgoingDensity G g.1 0 1
    let planeContacts (k : ℕ) : ∀ m, NativePositionLocalLabel m → ℂ := Fin.cases
      (nativePositionPrescribedContacts G g.1 1 (k+1) 0)
      (fun _ β => b₀⁻¹ * nativePositionPrescribedMarkedContacts G g.1 1 (k+1) β)
    let planeShell (k : ℕ) (_L : ℝ)
        (W : NativePositionWords (nativePositionTrackLabels base k).2) :=
      nativePositionShellRowsP (nativePositionTrackLabels base k).2
        nativePositionLocalWordLabels G g.1 k W (planeContacts k)
    let planeTrack (k : ℕ) := nativeJetRecursiveTrack
      (Pair := fun k _ => NativePositionWords (nativePositionTrackLabels base k).2)
      (fun _ => packet7W1SelectedCombinedPlaneSeed G g.1 1 (seedP g)) planeShell k
    let x (L : ℝ) := nativeCalibratedInsertion G g.1 1 L 0
    let incomingT (L : ℝ) := nativePositionTorusTrack base G g.1 0
      (packet7W1SelectedCombinedTorusSeed G g.1 1 (seedT g)) 0 L
    let centeredT (L : ℝ) := if hT : 0 < packet7InitialRadius G / 2 * L then
      haveI : Fact (0 < packet7InitialRadius G / 2 * L) := ⟨hT⟩
      haveI : Fact (0 < ((2 : ℝ)^0)⁻¹ * (packet7InitialRadius G / 2 * L)) := ⟨by positivity⟩
      nativePositionColumnRowsT (nativePositionTrackLabels base 0).2
        G g.1 1 0 L (incomingT L) (x L)
      else 0
    let outgoingT (L : ℝ) := nativePositionTorusTrack base G g.1 0
      (packet7W1SelectedCombinedTorusSeed G g.1 1 (seedT g)) (Nat.succ 0) L
    let incomingP := planeTrack 0 0
    let centeredP := nativePositionShellRowsP (nativePositionTrackLabels base 0).2
      nativePositionLocalWordLabels G g.1 0 incomingP
        (Fin.cases (nativePositionPrescribedContacts G g.1 1 (0+1) 0) (fun _ _ => 0))
    let outgoingP := planeTrack (Nat.succ 0) 0
    (∀ L l, (U g 0 L 0).val l = outgoingT L 0 l) ∧
    (∀ L l, (U g 0 L 1).val l = b₀ • centeredT L 1 l) ∧
    (∀ l, (V g 0 0).val l = outgoingP 0 l) ∧
    (∀ l, (V g 0 1).val l = b₀ • centeredP 1 l)

/-- **R1 state at depth one** (clause `W1SelectedPhysical.lean` at `j = 0`):
the initial outgoing density of the one-source sector does not vanish and the first density
step satisfies the ratio bound `41/40`. -/
def Packet7W4DepthOneR1State (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (R ε : ℝ) : Prop :=
  ∀ g : ℂ, Prefix (packet7C3SelectedChart P i) R ε g 0 →
    Packet7R1DepthR1State (packet7C3SelectedChart P i) g 1 1

/-- **R1 state at depth one from the complex disc.** A complex one-source disc
`Packet7C3NativeOneSourceComplexDisc` of the selected charts (the producers
`packet7C3NativeOneSourceComplexDisc_of_proposition10_and_shortLagShift` and
`…_interiorLagShift`) gives `Packet7W4DepthOneR1State` for every radius below a threshold
independent of the chart. -/
theorem packet7W4_depthOneR1State_of_complexDisc (P : VacuumPacketOneMember W support s b)
    {r : ℝ} {rho : (W.weights × DressedSourceParameter s.val b) → ℤˣ → ℂ → ℂ}
    (h : Packet7C3NativeOneSourceComplexDisc (packet7C3SelectedChart P) r rho) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ (i : W.weights × DressedSourceParameter s.val b) (R ε : ℝ), R ≤ R₀ →
      Packet7W4DepthOneR1State P i R ε := by
  obtain ⟨C, hC, hState⟩ := packet7R1DepthR1State_of_complexDisc h
  refine ⟨min r (1 / (200 * C)), lt_min h.1 (by positivity), fun i R ε hR g hpre => ?_⟩
  have hg : ‖g‖ < R := mem_ball_zero_iff.mp hpre.1
  have hgr : g ∈ Metric.ball (0 : ℂ) r :=
    mem_ball_zero_iff.mpr (hg.trans_le (hR.trans (min_le_left _ _)))
  refine hState i 1 g hgr ?_ 1
  have h1 : ‖g‖ ≤ 1 / (200 * C) := hg.le.trans (hR.trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at h1
  linarith

/-- **Plane-seed identification** (second half of the first clause under `∀ i` of
`Packet7W1SelectedPhysical`, `:296-318`): the ordinary plane seed of the consumer is the centered
zero-source measure of the selected ordinary UV orders with the shell kinetic readout. -/
def Packet7W4PlaneSeedIdentification (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (R : ℝ)
    (seedP : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) : Prop :=
  ∀ z : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R},
    let G := packet7C3SelectedChart P i
    let K := packet7C3Parameters G
    let t := packet7InitialRadius G / 2
    let v := nativeStepRatio G z.1 0
    let u := z.1 / (K.discriminant : ℂ)
    let a := (Real.sqrt (t^3*K.sqrtDisc) : ℂ)⁻¹
    ∀ l, seedP z 0 l = nativeCenteredZeroMeasure v u (selectedOrdinaryUVOrders P i)
      (fun ω => (volume.withDensityᵥ (shellInverseFourierInterpolation
        (fun q => a^2*(t : ℂ)^3*nativeCenteredKineticSymbol K 2 0 v ω q))).map
        nativeCenteredKineticPositions) l

/-- **Sector-one depth-one read** (the marked analogue of `ordinaryUVDepthOneRead`; the sector
`m = 1` half of the receiving-rows clause of `AtDepth` at `j = 0`, rows of the plane words `V`
at the period `L`), under the plane-seed identification `Packet7W4PlaneSeedIdentification` and
the word identities `Packet7W4DepthZeroWords` as antecedents. Both are needed: the statement is
false for arbitrary `V`, and also for arbitrary `seedP`, because the sector-one rows at shell one
contain Wick tuples whose slots after the first are sector-zero words (there is a counterexample at `ρ = 0`). -/
def Packet7W4SectorOneRows (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (R ε κ ρ : ℝ) (hκ : 0 ≤ κ)
    (seedT : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (seedP : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (U : Packet7W4TorusWords P i R κ ρ) (V : Packet7W4PlaneWords P i R κ ρ) : Prop :=
  Packet7W4PlaneSeedIdentification P i R seedP →
  Packet7W4DepthZeroWords P i R ε κ ρ seedT seedP U V →
  ∀ g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R}, Prefix (packet7C3SelectedChart P i) R ε g.1 0 →
    let G := packet7C3SelectedChart P i
    let base := Packet7W1SelectedCombinedBase G 1
    ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < packet7InitialRadius G / 2 * L,
      ∀ read : Alg (irDim (packet7InitialRadius G) L) →ₗ[ℂ] ℂ,
        (∀ X, read (nativeReceivingLowModeProjection (packet7InitialRadius G) L (Nat.succ 0) X) =
          read X) →
        HasSum (fun l => read (nativePositionTorusTrackRow base G (Nat.succ 0) L hT 1
          (fun n => Subtype.val (nativePositionPlaneWordsAtPeriod
            (nativePositionTrackLabels base (Nat.succ 0)).2 (packet7InitialRadius G / 2 * L) κ ρ
            (((2 : ℝ)^Nat.succ 0)⁻¹) hκ (V g 0) n)) l))
          (read (nativeReceivingLowModeProjection (packet7InitialRadius G) L (Nat.succ 0)
            (targetS G (fun z => selectedOrdinaryUVEndpoint P i z) (markedUVRaw G) g.1 1 0 L 1)))

/-- **Sector-zero rows** (the sector `m = 0` half of the receiving-rows clause of `AtDepth` at
`j = 0`), for the plane seeds of the consumer's identification clause and the word identities
`Packet7W4DepthZeroWords` (both antecedents: the statement is false for arbitrary `V`).  It
follows from `ordinaryUVDepthOneRead` (clause `:347`) by a relabeling of the sector-zero shell
labels (`packet7W4_sectorZeroRows_of_depthOneRead`). -/
def Packet7W4SectorZeroRows (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (R ε κ ρ : ℝ) (hκ : 0 ≤ κ)
    (seedT : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (seedP : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (U : Packet7W4TorusWords P i R κ ρ) (V : Packet7W4PlaneWords P i R κ ρ) : Prop :=
  Packet7W4PlaneSeedIdentification P i R seedP →
  Packet7W4DepthZeroWords P i R ε κ ρ seedT seedP U V →
  ∀ g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R}, Prefix (packet7C3SelectedChart P i) R ε g.1 0 →
    let G := packet7C3SelectedChart P i
    let base := Packet7W1SelectedCombinedBase G 1
    ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < packet7InitialRadius G / 2 * L,
      ∀ read : Alg (irDim (packet7InitialRadius G) L) →ₗ[ℂ] ℂ,
        (∀ X, read (nativeReceivingLowModeProjection (packet7InitialRadius G) L (Nat.succ 0) X) =
          read X) →
        HasSum (fun l => read (nativePositionTorusTrackRow base G (Nat.succ 0) L hT 0
          (fun n => Subtype.val (nativePositionPlaneWordsAtPeriod
            (nativePositionTrackLabels base (Nat.succ 0)).2 (packet7InitialRadius G / 2 * L) κ ρ
            (((2 : ℝ)^Nat.succ 0)⁻¹) hκ (V g 0) n)) l))
          (read (nativeReceivingLowModeProjection (packet7InitialRadius G) L (Nat.succ 0)
            (targetS G (fun z => selectedOrdinaryUVEndpoint P i z) (markedUVRaw G) g.1 1 0 L 0)))

/-- **Centered pair-mass limit** (third conjunct of `AtDepth` at `j = 0`): the torus words at
depth one and the embedded plane words are asymptotically equal in the pair mass at radius `1/2`. -/
def Packet7W4CenteredPairMassLimit (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (R ε κ ρ : ℝ) (hκ : 0 ≤ κ)
    (seedT : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (seedP : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (U : Packet7W4TorusWords P i R κ ρ) (V : Packet7W4PlaneWords P i R κ ρ) : Prop :=
  Packet7W4DepthZeroWords P i R ε κ ρ seedT seedP U V →
  ∀ g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R}, Prefix (packet7C3SelectedChart P i) R ε g.1 0 →
    let G := packet7C3SelectedChart P i
    let base := Packet7W1SelectedCombinedBase G 1
    Tendsto (fun L : ℝ => nativeJetPositionPairMass
      (fun k => (nativePositionTrackLabels base (Nat.succ k)).2.degree)
      (fun k => (nativePositionTrackLabels base (Nat.succ k)).2.directions)
      (fun L => packet7InitialRadius G / 2 * L) κ ρ
      (fun k => ((2 : ℝ) ^ Nat.succ k)⁻¹) 0 L
      (U g 0 L - nativePositionPlaneWordsAtPeriod
        (nativePositionTrackLabels base (Nat.succ 0)).2 (packet7InitialRadius G / 2 * L) κ ρ
        (((2 : ℝ)^Nat.succ 0)⁻¹) hκ (V g 0))) atTop (𝓝 0)

/-- **Full-transfer read** (clause `W1SelectedPhysical.lean` at `j = 0`): the
sector-one rows of the outgoing torus words sum to the receiving projection of the transfer,
which equals the projection of the calibrated sampled marked endpoint. -/
def Packet7W4FullTransferRead (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (R ε : ℝ)
    (seedT : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) : Prop :=
  ∀ g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R}, Prefix (packet7C3SelectedChart P i) R ε g.1 0 →
    let G := packet7C3SelectedChart P i
    let base := Packet7W1SelectedCombinedBase G 1
    let x (L : ℝ) := nativeCalibratedInsertion G g.1 1 L 0
    let sampled (L : ℝ) := packet7C3CalibratedAntiperiodization G L
      (markedFlow G (fun z => selectedOrdinaryUVEndpoint P i z)
        (packet7C3SelectedMarkedUVEndpoint G) g.1 1 (0+1))
    let outgoingT (L : ℝ) := nativePositionTorusTrack base G g.1 0
      (packet7W1SelectedCombinedTorusSeed G g.1 1 (seedT g)) (Nat.succ 0) L
    ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < packet7InitialRadius G/2*L,
      let mask := nativeReceivingLowModeProjection (packet7InitialRadius G) L (0+1)
      let y := mask (nativeReceivingTransfer G g.1 L 0 (x L))
      y = mask (sampled L) ∧ ∀ read : Alg (irDim (packet7InitialRadius G) L) →ₗ[ℂ] ℂ,
        (∀ Z, read (mask Z) = read Z) →
        HasSum (fun l => read (nativePositionTorusTrackRow base G (0+1) L hT 1 (outgoingT L) l))
          (read y)

/-- **Calibration** (last clause of `AtDepth` at `j = 0`; it is `markedUVDepthOneCalibration`
verbatim at `w = 1`). -/
def Packet7W4SectorOneCalibration (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (R ε : ℝ) : Prop :=
  ∀ g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R}, Prefix (packet7C3SelectedChart P i) R ε g.1 0 →
    ∀ᶠ L : ℝ in atTop, markedUVDepthOneCalibration (packet7C3SelectedChart P i)
      (fun z => selectedOrdinaryUVEndpoint P i z) g.1 1 L

/-- **Plane-mass bounds of the combined plane seed** (clause `W1SelectedPhysical.lean`):
the sector-one relevant and irrelevant plane masses are bounded by `B` times the bare contact
amplitude. -/
def Packet7W4CombinedSeedPlaneMass (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (R ε κ ρ B : ℝ)
    (seedP : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) : Prop :=
  ∀ g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R}, Prefix (packet7C3SelectedChart P i) R ε g.1 0 →
    let G := packet7C3SelectedChart P i
    let base := Packet7W1SelectedCombinedBase G 1
    let Z := packet7W1SelectedCombinedPlaneSeed G g.1 1 (seedP g)
    let m := ENNReal.ofReal (B * ‖nativePositionMarkedContactAmplitude G g.1 1 0‖)
    nativePositionPlaneRelevantMass base.2 κ ρ 1 1 Z ≤ m ∧
    nativePositionPlaneIrrelevantMass base.2 κ ρ 1 1 Z ≤ m

/-- **Shell-zero marked sums** for the raw marked endpoint (first conjunct of `AtDepth`). -/
def Packet7W4MarkedSumsZero (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (R ε : ℝ) : Prop :=
  ∀ g : ℂ, Prefix (packet7C3SelectedChart P i) R ε g 0 →
    MarkedSums (packet7C3SelectedChart P i) (fun z => selectedOrdinaryUVEndpoint P i z)
      (fun z w => markedUVRaw (packet7C3SelectedChart P i) z w) g 1 0

/-- **The depth-zero instance of `Packet7W1SelectedPhysical`**, in the consumer's quantifier
order (clauses `:340-352` at `j = 0`): for the fixed chart `i`, seeds `seedT seedP` and words `U V`,
every `g` of the disc with the depth-zero `Prefix` satisfies the plane-mass and seed block and
`Packet7W1SelectedPhysicalAtDepth` at depth zero. -/
def Packet7W4SelectedDepthZeroInstance (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (R ε κ ρ e Q B C : ℝ) (hκ : 0 ≤ κ)
    (seedT : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (seedP : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (U : Packet7W4TorusWords P i R κ ρ) (V : Packet7W4PlaneWords P i R κ ρ) : Prop :=
  ∀ g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R}, Prefix (packet7C3SelectedChart P i) R ε g.1 0 →
    (let G := packet7C3SelectedChart P i
     let base := Packet7W1SelectedCombinedBase G 1
     let Z := packet7W1SelectedCombinedPlaneSeed G g.1 1 (seedP g)
     let m := ENNReal.ofReal (B * ‖nativePositionMarkedContactAmplitude G g.1 1 0‖)
     nativePositionPlaneRelevantMass base.2 κ ρ 1 1 Z ≤ m ∧
     nativePositionPlaneIrrelevantMass base.2 κ ρ 1 1 Z ≤ m ∧
     ordinaryUVDepthOneRead P i g.1 ∧
     Packet7W1SelectedOrdinarySeedData P i κ ρ C g.1 (seedT g) (seedP g)) ∧
    Packet7W1SelectedPhysicalAtDepth P i R ε κ ρ e Q hκ (seedT g) (seedP g) U V g.1 g.property 0

/-- The degree weight of the labelled mass is monotone. -/
theorem nativeJetFamilyMassAt_mono_degreeWeight {I : Type*} {m : ℕ} (f : I → ℕ)
    (T κ ρ' ρ s r : ℝ) (hρ' : 0 ≤ ρ') (hρ : ρ' ≤ ρ) (hs : 0 ≤ s)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeJetFamilyMassAt f T κ ρ' s r dirs U ≤ nativeJetFamilyMassAt f T κ ρ s r dirs U := by
  unfold nativeJetFamilyMassAt
  split_ifs with h
  · unfold nativeJetFamilyMass nativeJetMass
    refine ENNReal.tsum_le_tsum fun l => mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    gcongr
  · exact le_rfl

/-- The depth-zero `AtDepth` clauses of the consumer from the independently produced pieces
(pointwise in `g`). -/
theorem packet7W4_atDepthZero_of_parts (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (R ε κ ρ e Q C : ℝ) (hκ : 0 ≤ κ)
    (hρ : 0 ≤ ρ)
    (seedT : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (seedP : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (U : Packet7W4TorusWords P i R κ ρ) (V : Packet7W4PlaneWords P i R κ ρ)
    (g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R})
    (hpre : Prefix (packet7C3SelectedChart P i) R ε g.1 0)
    (hSeed : Packet7W1SelectedOrdinarySeedData P i κ ρ C g.1 (seedT g) (seedP g))
    (hCe : C * ‖g.1‖ ≤ e)
    (hLift : Packet7C3NativeCoefficientLiftAt.{0} (packet7C3SelectedChart P i) R ε g.1 1)
    (hQ : ∀ k ≤ 0, ‖((packet7C3NativeOrdinaryHistory (packet7C3SelectedChart P i)
        g.1).localCoefficients (k + 1)).quartic /
        ((packet7C3Parameters (packet7C3SelectedChart P i)).sqrtDisc : ℂ)^2‖ ≤ Q * ‖g.1‖)
    (hR1 : Packet7W4DepthOneR1State P i R ε)
    (hMS : Packet7W4MarkedSumsZero P i R ε)
    (hId : Packet7W4PlaneSeedIdentification P i R seedP)
    (hZero : Packet7W4SectorZeroRows P i R ε κ ρ hκ seedT seedP U V)
    (hOne : Packet7W4SectorOneRows P i R ε κ ρ hκ seedT seedP U V)
    (hPair : Packet7W4CenteredPairMassLimit P i R ε κ ρ hκ seedT seedP U V)
    (hWords : Packet7W4DepthZeroWords P i R ε κ ρ seedT seedP U V)
    (hRead : Packet7W4FullTransferRead P i R ε seedT)
    (hCal : Packet7W4SectorOneCalibration P i R ε) :
    Packet7W1SelectedPhysicalAtDepth P i R ε κ ρ e Q hκ (seedT g) (seedP g) U V g.1 g.property 0 := by
  have hz := g.property
  obtain ⟨hC, hD, hE, hF⟩ := hWords g hpre
  have h0 := hZero hId hWords g hpre
  have h1 := hOne hId hWords g hpre
  have hp := hPair hWords g hpre
  have hr := hRead g hpre
  have hc := hCal g hpre
  unfold Packet7W1SelectedPhysicalAtDepth
  dsimp only
  dsimp only at h0 h1 hp
  refine ⟨⟨hR1 g.1 hpre, hLift⟩, ?_, hC, hD, hE, hF, ?_, ?_, hQ, hr, hc⟩
  · unfold AtDepth
    dsimp only
    refine ⟨hMS g.1 hpre, ?_, ?_⟩
    · simp only [dif_pos hz]
      unfold Packet7R1LatticeReceivingRows
      filter_upwards [h0, h1] with L a b hT m read hread
      fin_cases m
      · exact a hT read hread
      · exact b hT read hread
    · simp only [dif_pos hz]
      exact hp
  · intro hpre' L hT
    haveI : Fact (0 < packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L) := ⟨hT⟩
    haveI : Fact (0 < ((2 : ℝ)^0)⁻¹ * (packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L)) :=
      ⟨by simpa using hT⟩
    have := packet7W4_markedCenterRestore_of_currentPrefix
      (nativePositionTrackLabels (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1) 0).2
      (packet7C3SelectedChart P i) R ε g.1 0 hpre' L hT
      (nativePositionTorusTrack (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1)
        (packet7C3SelectedChart P i) g.1 0
        (packet7W1SelectedCombinedTorusSeed (packet7C3SelectedChart P i) g.1 1 (seedT g)) 0 L)
      (nativeJetRecursiveTrack
        (fun _ => packet7W1SelectedCombinedPlaneSeed (packet7C3SelectedChart P i) g.1 1 (seedP g))
        (fun k _L W_1 => nativePositionShellRowsP
          (nativePositionTrackLabels (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1) k).2
          nativePositionLocalWordLabels (packet7C3SelectedChart P i) g.1 k W_1
          (Fin.cases (motive := fun x => NativePositionLocalLabel x → ℂ)
            (nativePositionPrescribedContacts (packet7C3SelectedChart P i) g.1 1 (k + 1) 0)
            (fun x β => (packet7C3ComplexOutgoingDensity (packet7C3SelectedChart P i) g.1 0 1)⁻¹ *
              nativePositionPrescribedMarkedContacts (packet7C3SelectedChart P i) g.1 1 (k + 1) β)))
        0 0)
    have hout : nativePositionTorusTrack (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1)
        (packet7C3SelectedChart P i) g.1 0
        (packet7W1SelectedCombinedTorusSeed (packet7C3SelectedChart P i) g.1 1 (seedT g)) (Nat.succ 0) L =
        nativePositionShellRowsT_withContacts
          (nativePositionTrackLabels (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1) 0).2
          (packet7C3SelectedChart P i) g.1 0 L
          (nativePositionTorusTrack (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1)
            (packet7C3SelectedChart P i) g.1 0
            (packet7W1SelectedCombinedTorusSeed (packet7C3SelectedChart P i) g.1 1 (seedT g)) 0 L) :=
      dif_pos hT
    rw [hout]
    exact this
  · obtain ⟨-, hT, hP, -⟩ := hSeed
    refine ⟨?_, ?_⟩
    · simp only [pow_zero, inv_one]
      exact hP.trans (ENNReal.ofReal_le_ofReal hCe)
    · filter_upwards [hT] with L hL
      simp only [pow_zero, inv_one]
      exact (nativeJetFamilyMassAt_mono_degreeWeight _ _ _ _ _ _ _ (by positivity)
        (by linarith) zero_le_one _ _).trans (hL.trans (ENNReal.ofReal_le_ofReal hCe))

/-- **W4: the depth-zero instance of `Packet7W1SelectedPhysical`, from the named remaining
clauses.** Under the printed trajectory input (`GMT17Proposition10Input`): for members
with `s.val ≤ S` there are thresholds `ε₀ r₀ Q₀` such that for all constants with `R ≤ r₀`,
`ε ≤ ε₀`, `Q₀ ≤ Q`, `R` below the radius of the selected coefficient lift and `C * R ≤ e`, and for
every chart `i`, seeds and words satisfying the named clauses
`Packet7W4DepthOneR1State`, `Packet7W4MarkedSumsZero`, `Packet7W4PlaneSeedIdentification`,
`Packet7W4SectorZeroRows`,
`Packet7W4SectorOneRows`, `Packet7W4CenteredPairMassLimit`, `Packet7W4DepthZeroWords`,
`Packet7W4FullTransferRead`, `Packet7W4SectorOneCalibration`, `Packet7W4CombinedSeedPlaneMass`
and the ordinary seed data of every `g` with the depth-zero `Prefix`, the depth-zero instance
holds. The proven ingredients used inside are the depth-one read
(`packet7W4_depthOneRead_small_prefix`, clause `:347`), the shell-one quartic clause
(`packet7W4_firstQuarticClause_of_proposition10`, clause `:246-247`), the depth-one coefficient
lift, the marked center restore, and the mass bounds `≤ e` of the incoming words. -/
theorem packet7W4_selectedPhysicalAtDepthZero_of_remaining
    (support : ℝ) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ ε₀ r₀ Q₀ : ℝ, 0 < ε₀ ∧ 0 < r₀ ∧ 0 ≤ Q₀ ∧
      ∀ (R ε κ ρ e Q B C : ℝ) (hκ : 0 < κ), 0 ≤ ρ → 0 ≤ C → 0 < R → 0 < ε →
        R ≤ r₀ → ε ≤ ε₀ → Q₀ ≤ Q →
        R ≤ (packet7R1NativeFirstInput_coefficientLiftAt P).choose → C * R ≤ e →
      ∀ (i : W.weights × DressedSourceParameter s.val b)
        (seedT : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ →
          NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
        (seedP : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} →
          NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
        (U : Packet7W4TorusWords P i R κ ρ) (V : Packet7W4PlaneWords P i R κ ρ),
        (∀ g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R},
          Prefix (packet7C3SelectedChart P i) R ε g.1 0 →
          Packet7W1SelectedOrdinarySeedData P i κ ρ C g.1 (seedT g) (seedP g)) →
        Packet7W4DepthOneR1State P i R ε → Packet7W4MarkedSumsZero P i R ε →
        Packet7W4PlaneSeedIdentification P i R seedP →
        Packet7W4SectorZeroRows P i R ε κ ρ hκ.le seedT seedP U V →
        Packet7W4SectorOneRows P i R ε κ ρ hκ.le seedT seedP U V →
        Packet7W4CenteredPairMassLimit P i R ε κ ρ hκ.le seedT seedP U V →
        Packet7W4DepthZeroWords P i R ε κ ρ seedT seedP U V →
        Packet7W4FullTransferRead P i R ε seedT → Packet7W4SectorOneCalibration P i R ε →
        Packet7W4CombinedSeedPlaneMass P i R ε κ ρ B seedP →
        Packet7W4SelectedDepthZeroInstance P i R ε κ ρ e Q B C hκ.le seedT seedP U V := by
  obtain ⟨S₁, hS₁, H₁⟩ := packet7W4_depthOneRead_small_prefix support hsupport
  obtain ⟨S₂, hS₂, H₂⟩ := packet7W4_firstQuarticClause_of_proposition10 support hsupport hPrinted
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, fun W s b P hs => ?_⟩
  obtain ⟨ε₁, r₁, hε₁, hr₁, h₁⟩ := H₁ W s b P (hs.trans (min_le_left _ _))
  obtain ⟨r₂, Q₂, hr₂, hQ₂, h₂⟩ := H₂ W s b P (hs.trans (min_le_right _ _))
  refine ⟨ε₁, min r₁ r₂, Q₂, hε₁, lt_min hr₁ hr₂, hQ₂, ?_⟩
  intro R ε κ ρ e Q B C hκ hρ hC hR hε hRr hεε hQQ hRlift hCe i seedT seedP U V hSeed hR1 hMS hId hZero
    hOne hPair hWords hRead hCal hMass g hpre
  have hgR : ‖g.1‖ < R := mem_ball_zero_iff.mp g.property
  have hSeed' := hSeed g hpre
  have hmass := hMass g hpre
  dsimp only at hmass
  refine ⟨⟨hmass.1, hmass.2, h₁ R ε (hRr.trans (min_le_left _ _)) hεε i g.1 hpre, hSeed'⟩, ?_⟩
  refine packet7W4_atDepthZero_of_parts P i R ε κ ρ e Q C hκ.le hρ seedT seedP U V g hpre hSeed'
    ((mul_le_mul_of_nonneg_left hgR.le hC).trans hCe) ?_ ?_ hR1 hMS hId hZero hOne hPair hWords hRead hCal
  · exact packet7W4_nativeCoefficientLift_of_selectedRadius P i _
      (fun g ε hε => (packet7R1NativeFirstInput_coefficientLiftAt P).choose_spec.2 i g ε hε)
      R ε hR hε hRlift g.1
  · exact fun k hk => (h₂ i g.1 (hgR.trans_le (hRr.trans (min_le_right _ _))) k hk).trans
      (mul_le_mul_of_nonneg_right hQQ (norm_nonneg _))

end TiltedIsing.Impl.Reference.Packet7R1
