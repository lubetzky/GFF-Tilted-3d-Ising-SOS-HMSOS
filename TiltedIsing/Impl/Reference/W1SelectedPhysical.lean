-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W1Interface
public import TiltedIsing.Impl.Reference.SelectedOrdinaryUVEndpoint
public import TiltedIsing.Impl.Reference.PositionOrdinaryTrackSeed
public import TiltedIsing.Impl.Reference.MarkedUVPositionBridge
public import TiltedIsing.Impl.Reference.JointStepGuards
public import TiltedIsing.Impl.Reference.C3CoefficientLifts
public import TiltedIsing.Impl.Reference.NativeColumnBirth
public import TiltedIsing.Impl.Reference.NativeColumnContraction
public import TiltedIsing.Impl.Reference.NativeColumnRatioPrefix
public import TiltedIsing.Impl.Reference.NativeCoefficientGuardedSeed
public import TiltedIsing.Impl.Reference.NativeComplexDiscUV
import Mathlib.Tactic

/-! # Physical specialization of the W1 interface -/

@[expose] public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

/-- The selected ordinary seed data retain its receiving rows, both mass
bounds, and the torus-to-plane comparison from the UV seed producer. -/
def Packet7W1SelectedOrdinarySeedData
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (κ ρ C : ℝ) (g : ℂ)
    (seedT : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (seedP : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) : Prop :=
  let G := packet7C3SelectedChart P i
  let c := packet7InitialRadius G
  Packet7R1LatticeReceivingRows G id
    (nativePositionTorusTrackRow nativePositionOrdinaryTrackSeedLabels G)
    (fun j L m => if m = 0 then nativePositionTorusTrackTarget G g 1 0 j L 0 else 0)
    0 seedT ∧
  (∀ᶠ L : ℝ in atTop, nativeJetFamilyMassAt
    (nativePositionOrdinaryTrackSeedLabels.2.degree 0) (c/2*L) κ ρ 1 1
    (nativePositionOrdinaryTrackSeedLabels.2.directions 0) (seedT L 0) ≤
      ENNReal.ofReal (C * ‖g‖)) ∧
  nativeJetPlaneFamilyMass (nativePositionOrdinaryTrackSeedLabels.2.degree 0) κ ρ 1 1
    (nativePositionOrdinaryTrackSeedLabels.2.directions 0) (seedP 0) ≤
      ENNReal.ofReal (C * ‖g‖) ∧
  Tendsto (fun L : ℝ => nativeJetFamilyMassAt
    (nativePositionOrdinaryTrackSeedLabels.2.degree 0) (c/2*L) κ ρ 1 1
    (nativePositionOrdinaryTrackSeedLabels.2.directions 0) (seedT L 0 - seedP 0))
    atTop (𝓝 0)

/-- The physical seed has the ordinary UV labels in sector zero and the
full one-source UV labels, including the bare contact, in sector one. -/
def Packet7W1SelectedCombinedBase
    (G : AdaptedInfraredCutoffData) (w : ℤˣ) :
    Σ I : Fin 2 → Type, NativePositionWordLabels I := by
  let I : Fin 2 → Type := Fin.cases (motive := fun _ => Type) NativeCenteredZeroIndex
    (fun _ => MarkedUVPositionIndex 1)
  let M := markedUVPositionLabels G w
  let labels : NativePositionWordLabels I := {
    degree := Fin.cases (motive := fun m => I m → ℕ)
      nativeCenteredZeroDegree (fun _ => M.degree 1)
    colors := Fin.cases (motive := fun m =>
      (i : I m) → Fin ((Fin.cases (motive := fun n => I n → ℕ)
        nativeCenteredZeroDegree (fun _ => M.degree 1) m) i) → Bool × Bool)
      nativeCenteredZeroColors (fun _ => M.colors 1)
    directions := Fin.cases (motive := fun m =>
      (i : I m) → Fin ((Fin.cases (motive := fun n => I n → ℕ)
        nativeCenteredZeroDegree (fun _ => M.degree 1) m) i) → List (Fin 2))
      (fun i => nativePositionOrdinaryTrackSeedLabels.2.directions 0 i)
      (fun _ i => M.directions 1 i)
    even := Fin.cases (motive := fun m => (i : I m) →
      Even ((Fin.cases (motive := fun n => I n → ℕ)
        nativeCenteredZeroDegree (fun _ => M.degree 1) m) i))
      (fun i => nativePositionOrdinaryTrackSeedLabels.2.even 0 i)
      (fun _ i => M.even 1 i)
    positive := Fin.cases (motive := fun m => (i : I m) →
      0 < (Fin.cases (motive := fun n => I n → ℕ)
        nativeCenteredZeroDegree (fun _ => M.degree 1) m i))
      (fun i => nativePositionOrdinaryTrackSeedLabels.2.positive 0 i)
      (fun _ i => M.positive 1 i)
  }
  exact ⟨I, labels⟩

/-- Combine the selected ordinary torus rows with the calibrated raw
one-mark rows. The marked part is divided by its own incoming density once. -/
noncomputable def packet7W1SelectedCombinedTorusSeed
    (G : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (seedT : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) :
    ℝ → NativePositionWords (Packet7W1SelectedCombinedBase G w).2 := by
  intro L
  exact Fin.cases (motive := fun m =>
    (i : (Packet7W1SelectedCombinedBase G w).1 m) →
      VectorMeasure ((Fin ((Packet7W1SelectedCombinedBase G w).2.degree m i) ⊕ Fin m.val) →
        ℝ × ℝ) ℂ)
    (seedT L 0) (fun i l => by
      have hi : i = 0 := Fin.eq_zero i
      subst i
      exact selectedMarkedUVPositionSeed G g w 1 l)

/-- The plane seed uses the selected ordinary plane rows and the same
calibrated one-mark UV seed. -/
noncomputable def packet7W1SelectedCombinedPlaneSeed
    (G : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (seedP : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) :
    NativePositionWords (Packet7W1SelectedCombinedBase G w).2 :=
  Fin.cases (motive := fun m =>
    (i : (Packet7W1SelectedCombinedBase G w).1 m) →
      VectorMeasure ((Fin ((Packet7W1SelectedCombinedBase G w).2.degree m i) ⊕ Fin m.val) →
        ℝ × ℝ) ℂ)
    (seedP 0) (fun i l => by
      have hi : i = 0 := Fin.eq_zero i
      subst i
      exact selectedMarkedUVPositionSeed G g w 1 l)

/-- The zero family supplies the total extension of a physical track
outside its producer disc. -/
noncomputable def packet7W1ZeroPeriodWords
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
    (T κ ρ R : ℝ) : NativePositionPeriodWords labels T κ ρ R :=
  fun _ => 0

/-- The zero plane family supplies the total extension outside the disc. -/
noncomputable def packet7W1ZeroPlaneWords
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
    (κ ρ R : ℝ) : NativePositionPlaneWords labels κ ρ R :=
  fun m => ⟨0, by simp [nativeJetPlaneFamilyMass]⟩

/-- Each outgoing marked row is split at the atom prescribed by its own
torus density or plane density. The centered row plus that atom is the row
fed back into the recursive track. -/
def Packet7W1SelectedMarkedCenterRestore
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
    (G : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    (hT : 0 < packet7InitialRadius G / 2 * L)
    (incomingT incomingP : NativePositionWords labels)
    (outgoingT outgoingP :
      NativePositionWords (nativePositionShellWordLabels labels nativePositionLocalWordLabels)) : Prop := by
  letI : Fact (0 < packet7InitialRadius G / 2 * L) := ⟨hT⟩
  letI : Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius G / 2 * L)) := ⟨by positivity⟩
  let b₀ := packet7C3ComplexOutgoingDensity G g 0 1
  let x := nativeCalibratedInsertion G g 1 L j
  let β : NativePositionLocalLabel 1 := nativePositionLocalPairColors true
  let ℓ : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 := .contact β
  let planeContacts : ∀ m, NativePositionLocalLabel m → ℂ := Fin.cases
    (nativePositionPrescribedContacts G g 1 (j+1) 0)
    (fun _ _ => 0)
  let centeredT := nativePositionColumnRowsT labels G g 1 j L incomingT x
  let centeredP := nativePositionShellRowsP labels nativePositionLocalWordLabels G g j
    incomingP planeContacts
  let atomT : VectorMeasure ((Fin ((nativePositionShellWordLabels labels
      nativePositionLocalWordLabels).degree 1 ℓ) ⊕ Fin ((1 : Fin 2).val)) → ℝ × ℝ) ℂ :=
    VectorMeasure.dirac 0
      (nativeOutgoingProbe G g 1 L (j+1)
        (nativeReceivingTransfer G g L j x) *
        nativeSourceUnitAtomAmplitude G g (j+1))
  let atomP : VectorMeasure ((Fin ((nativePositionShellWordLabels labels
      nativePositionLocalWordLabels).degree 1 ℓ) ⊕ Fin ((1 : Fin 2).val)) → ℝ × ℝ) ℂ :=
    VectorMeasure.dirac 0
      (b₀⁻¹ * nativePositionPrescribedMarkedContacts G g 1 (j+1) β)
  exact centeredT 1 ℓ + atomT = outgoingT 1 ℓ ∧
    centeredP 1 ℓ + atomP = outgoingP 1 ℓ ∧
    ∀ l ≠ ℓ, centeredT 1 l = outgoingT 1 l ∧ centeredP 1 l = outgoingP 1 l

/-- At physical depth `j+1`, both weighted tracks are the recursive tracks
from the combined selected seeds. `AtDepth` is bound to the selected ordinary
endpoint and the full raw marked endpoint, including its bare atom. -/
noncomputable def Packet7W1SelectedPhysicalAtDepth
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (R ε κ ρ e Q : ℝ) (hκ : 0 ≤ κ)
    (seedT : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (seedP : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (U : ∀ (_z : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R}) (j : ℕ) (L : ℝ), NativePositionPeriodWords
      (nativePositionTrackLabels (Packet7W1SelectedCombinedBase
        (packet7C3SelectedChart P i) 1) (Nat.succ j)).2
      (packet7InitialRadius (packet7C3SelectedChart P i)/2*L) κ ρ
      (((2 : ℝ)^Nat.succ j)⁻¹))
    (V : ∀ (_z : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R}) (j : ℕ), NativePositionPlaneWords
      (nativePositionTrackLabels (Packet7W1SelectedCombinedBase
        (packet7C3SelectedChart P i) 1) (Nat.succ j)).2 κ ρ
      (((2 : ℝ)^Nat.succ j)⁻¹)) (g : ℂ) (hg : g ∈ Metric.ball (0 : ℂ) R)
    (j : ℕ) : Prop :=
  let G := packet7C3SelectedChart P i
  let base := Packet7W1SelectedCombinedBase G 1
  let b₀ := packet7C3ComplexOutgoingDensity G g 0 1
  let planeContacts (k : ℕ) : ∀ m, NativePositionLocalLabel m → ℂ := Fin.cases
    (nativePositionPrescribedContacts G g 1 (k+1) 0)
    (fun _ β => b₀⁻¹ * nativePositionPrescribedMarkedContacts G g 1 (k+1) β)
  let planeShell (k : ℕ) (_L : ℝ)
      (W : NativePositionWords (nativePositionTrackLabels base k).2) :=
    nativePositionShellRowsP (nativePositionTrackLabels base k).2
      nativePositionLocalWordLabels G g k W (planeContacts k)
  let planeTrack (k : ℕ) := nativeJetRecursiveTrack
    (Pair := fun k _ => NativePositionWords (nativePositionTrackLabels base k).2)
    (fun _ => packet7W1SelectedCombinedPlaneSeed G g 1 seedP) planeShell k
  let x (L : ℝ) := nativeCalibratedInsertion G g 1 L j
  let sampled (L : ℝ) := packet7C3CalibratedAntiperiodization G L
    (markedFlow G (fun z => selectedOrdinaryUVEndpoint P i z)
      (packet7C3SelectedMarkedUVEndpoint G) g 1 (j+1))
  let incomingT (L : ℝ) := nativePositionTorusTrack base G g 0
    (packet7W1SelectedCombinedTorusSeed G g 1 seedT) j L
  let centeredT (L : ℝ) := if hT : 0 < packet7InitialRadius G / 2 * L then
    haveI : Fact (0 < packet7InitialRadius G / 2 * L) := ⟨hT⟩
    haveI : Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius G / 2 * L)) := ⟨by positivity⟩
    nativePositionColumnRowsT (nativePositionTrackLabels base j).2
      G g 1 j L (incomingT L) (x L)
    else 0
  let outgoingT (L : ℝ) := nativePositionTorusTrack base G g 0
    (packet7W1SelectedCombinedTorusSeed G g 1 seedT) (Nat.succ j) L
  let incomingP := planeTrack j 0
  let centeredP := nativePositionShellRowsP (nativePositionTrackLabels base j).2
    nativePositionLocalWordLabels G g j incomingP
      (Fin.cases (nativePositionPrescribedContacts G g 1 (j+1) 0) (fun _ _ => 0))
  let outgoingP := planeTrack (Nat.succ j) 0
  letI : DecidablePred (fun z : ℂ => z ∈ Metric.ball (0 : ℂ) R) :=
    fun z => Classical.propDecidable (z ∈ Metric.ball (0 : ℂ) R)
  let UAll : ∀ (_z : ℂ) (k : ℕ) (L : ℝ), NativePositionPeriodWords
      (nativePositionTrackLabels base (Nat.succ k)).2
      (packet7InitialRadius G/2*L) κ ρ (((2 : ℝ)^Nat.succ k)⁻¹) :=
    fun _z k L => if hz : _z ∈ Metric.ball (0 : ℂ) R then U ⟨_z,hz⟩ k L
      else packet7W1ZeroPeriodWords (nativePositionTrackLabels base (Nat.succ k)).2
        (packet7InitialRadius G/2*L) κ ρ (((2 : ℝ)^Nat.succ k)⁻¹)
  let VAll : ∀ (_z : ℂ) (k : ℕ), NativePositionPlaneWords
      (nativePositionTrackLabels base (Nat.succ k)).2 κ ρ (((2 : ℝ)^Nat.succ k)⁻¹) :=
    fun _z k => if hz : _z ∈ Metric.ball (0 : ℂ) R then V ⟨_z,hz⟩ k
      else packet7W1ZeroPlaneWords (nativePositionTrackLabels base (Nat.succ k)).2 κ ρ
        (((2 : ℝ)^Nat.succ k)⁻¹)
  Packet7C3JointInductionState.{0} G R ε
      (fun z p => Packet7R1DepthR1State G z 1 p) g (Nat.succ j) ∧
  AtDepth G base κ ρ hκ (fun z => selectedOrdinaryUVEndpoint P i z)
    (fun z w => markedUVRaw G z w) UAll VAll 1 g j ∧
  (∀ L l, (U ⟨g,hg⟩ j L 0).val l = outgoingT L 0 l) ∧
  (∀ L l, (U ⟨g,hg⟩ j L 1).val l = b₀ • centeredT L 1 l) ∧
  (∀ l, (V ⟨g,hg⟩ j 0).val l = outgoingP 0 l) ∧
  (∀ l, (V ⟨g,hg⟩ j 1).val l = b₀ • centeredP 1 l) ∧
  (Prefix G R ε g j →
    ∀ L hT, Packet7W1SelectedMarkedCenterRestore (nativePositionTrackLabels base j).2
      G g j L hT (incomingT L) incomingP (outgoingT L) outgoingP) ∧
  (let lab := (nativePositionTrackLabels base j).2
   let r := ((2 : ℝ)^j)⁻¹
   nativeJetPlaneFamilyMass (lab.degree 0) κ ρ r r (lab.directions 0) (incomingP 0) ≤ ENNReal.ofReal e ∧
   ∀ᶠ L : ℝ in atTop, nativeJetFamilyMassAt (lab.degree 0) (packet7InitialRadius G/2*L)
     κ (24/25*ρ) r r (lab.directions 0) (incomingT L 0) ≤ ENNReal.ofReal e) ∧
  (∀ k ≤ j, ‖((packet7C3NativeOrdinaryHistory G g).localCoefficients (k+1)).quartic /
    ((packet7C3Parameters G).sqrtDisc : ℂ)^2‖ ≤ Q * ‖g‖) ∧
  (∀ᶠ L : ℝ in atTop, ∀ hT : 0 < packet7InitialRadius G/2*L,
    let mask := nativeReceivingLowModeProjection (packet7InitialRadius G) L (j+1)
    let y := mask (nativeReceivingTransfer G g L j (x L))
    y = mask (sampled L) ∧ ∀ read : Alg (irDim (packet7InitialRadius G) L) →ₗ[ℂ] ℂ,
      (∀ Z, read (mask Z) = read Z) →
      HasSum (fun l => read (nativePositionTorusTrackRow base G (j+1) L hT 1 (outgoingT L) l)) (read y)) ∧
  ∀ᶠ L : ℝ in atTop,
    packet7C3CalibratedAntiperiodization G L
        (markedFlow G (fun z => selectedOrdinaryUVEndpoint P i z)
          (packet7C3SelectedMarkedUVEndpoint G) g 1 (j+1)) -
      packet7C3ComplexDensity G g (j+1) 1 • nativeSourceUnit G g 1 L (j+1) =
        b₀⁻¹ • targetS G (fun z => selectedOrdinaryUVEndpoint P i z)
          (markedUVRaw G) g 1 j L 1

/-- The common positive disc and admissible weights are selected before the
member and coupling. Within that disc, ordinary seeds are the selected UV
producer's seeds and both tracks are constrained to the recursive combined
ordinary/one-mark constructions. -/
noncomputable def Packet7W1SelectedPhysical
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) : Prop :=
  let pin := selectedNativeUV_positivePlaneMass P 1 one_pos
  let pd := pin.choose_spec.2.choose_spec.2
  let rows := pd.choose_spec.2.choose_spec.2.choose_spec.1
  let col := selectedPositionTorusColumnRowsT_mass_le_of_smallDiscInputs P
  let birth := selectedPositionTorusColumnBirth_mass_le_of_transferReads P
  let rat := selectedPositionTorusRun_allDepth_stepRatio_of_prefixComparison P
  let rc := rat.choose_spec.choose_spec.choose_spec
  let ord := selectedPositionPlaneShell_ordinaryRemainder_step.{0} P
  let src := selectedPositionPlaneShell_sourceRemainder_step.{0} P
  let op := selectedPositionPlaneTrack_ordinaryRemainder_le_upTo P
  let sp := selectedPositionPlaneTrack_sourceRemainder_le_upTo P
  let Γt := max col.choose_spec.choose (max birth.choose_spec.choose rat.choose_spec.choose)
  let Γp := max ord.choose_spec.choose (max src.choose_spec.choose (max op.choose_spec.choose sp.choose))
  let θ := max col.choose (max birth.choose (max ord.choose src.choose))
  ∃ (ρ : ℝ) (hρ : 1 ≤ ρ),
    let uv := selectedPositionOrdinaryTrackSeed_of_uv P ρ hρ
    let cap := [pin.choose, uv.choose_spec.choose_spec.choose, rc.choose,
      col.choose_spec.choose_spec.choose, birth.choose_spec.choose_spec.choose,
      ord.choose_spec.choose_spec.choose, src.choose_spec.choose_spec.choose,
      op.choose_spec.choose_spec.choose].foldr min sp.choose_spec.choose
    ∃ (κ : ℝ) (hκ : 0 < κ) (_hc : κ ≤ cap) (Q B e ε : ℝ)
      (hq : 0 ≤ Q) (hb : 0 ≤ B)
      (ho : κ ≤ op.choose_spec.choose_spec.choose) (hs : κ ≤ sp.choose_spec.choose)
      (hdo : 16*Real.sqrt op.choose_spec.choose ≤ ρ) (hds : 16*Real.sqrt sp.choose ≤ ρ)
      (hto : 512*op.choose_spec.choose/ρ^2 * nativePositionPlaneTrimConstant κ ≤ 1/4)
      (hts : 512*sp.choose/ρ^2 * nativePositionPlaneTrimConstant κ ≤ 1/4),
    let hp := zero_lt_one.trans_le hρ
    let O := op.choose_spec.choose_spec.choose_spec.2.2.2 κ hκ ho ρ hp hdo hto Q B hq hb
    let S := sp.choose_spec.choose_spec.2.2 κ hκ hs ρ hp hds hts Q B hq hb
    let C := uv.choose_spec.choose
    let R := [uv.choose, pd.choose, rc.choose_spec.choose, (packet7R1NativeFirstInput_coefficientLiftAt P).choose,
      (selectedNativeUVRestart_initialColumn_guards P).choose, O.choose_spec.choose,
      S.choose_spec.choose].foldr min (e / (C + 2*O.choose + 1))
    0 < R ∧ 0 < ε ∧ 0 < e ∧ C ≤ B ∧ 20*Real.sqrt Γt ≤ ρ ∧ 16*Real.sqrt Γp ≤ ρ ∧
    ρ*Real.sqrt (1/2) + 4*Real.sqrt birth.choose_spec.choose ≤ 24/25*ρ ∧
    512*Γp/ρ^2 * nativePositionPlaneTrimConstant κ ≤ 1/4 ∧
    512*Γt/(24/25*ρ)^2 * nativePositionTorusTrimCost κ ≤ 3/100 ∧
    θ*e ≤ 1/2 ∧ 64*nativePositionTorusTrimCost κ*θ*e ≤ 3/100 ∧
    e ≤ min (1/(8*rat.choose)) (min 1 ((ρ*Real.sqrt (1/2))^2*(1/201) /
      (72*(rat.choose_spec.choose_spec.choose + 8*rat.choose + 1)))) ∧
    ∀ i : W.weights × DressedSourceParameter s.val b,
      ∃ (seedT : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ →
          NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
        (seedP : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} →
          NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
        (U : ∀ (_z : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R}) (j : ℕ) (L : ℝ), NativePositionPeriodWords
          (nativePositionTrackLabels (Packet7W1SelectedCombinedBase
            (packet7C3SelectedChart P i) 1) (Nat.succ j)).2
          (packet7InitialRadius (packet7C3SelectedChart P i)/2*L) κ ρ
          (((2 : ℝ)^Nat.succ j)⁻¹))
        (V : ∀ (_z : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R}) (j : ℕ), NativePositionPlaneWords
          (nativePositionTrackLabels (Packet7W1SelectedCombinedBase
            (packet7C3SelectedChart P i) 1) (Nat.succ j)).2 κ ρ
          (((2 : ℝ)^Nat.succ j)⁻¹)),
      (∀ z : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R},
        let G := packet7C3SelectedChart P i
        let K := packet7C3Parameters G
        let t := packet7InitialRadius G / 2
        let w : Set.Icc (s.val/(4*(1+b*s.val))) (1/2 : ℝ) :=
          ⟨t, (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2⟩
        let v := nativeStepRatio G z.1 0
        let u := z.1 / (K.discriminant : ℂ)
        let a := (Real.sqrt (t^3*K.sqrtDisc) : ℂ)⁻¹
        (∀ L l, seedT z L 0 l = if h : 1 ≤ t*L then nativeCenteredZeroMeasure v u
          (fun f hf β r => (rows f 0 hf Fin.elim0 β).choose w ⟨t*L,h⟩ r)
          (nativeCenteredC3KineticCoefficient K t (t*L) 0 v a) l else 0) ∧
        ∀ l, seedP z 0 l = nativeCenteredZeroMeasure v u (selectedOrdinaryUVOrders P i)
          (fun ω => (volume.withDensityᵥ (shellInverseFourierInterpolation
            (fun q => a^2*(t : ℂ)^3*nativeCenteredKineticSymbol K 2 0 v ω q))).map
            nativeCenteredKineticPositions) l) ∧
      (∀ g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R},
        Prefix (packet7C3SelectedChart P i) R ε g.1 0 →
        let G := packet7C3SelectedChart P i
        let base := Packet7W1SelectedCombinedBase G 1
        let Z := packet7W1SelectedCombinedPlaneSeed G g.1 1 (seedP g)
        let m := ENNReal.ofReal (B * ‖nativePositionMarkedContactAmplitude G g.1 1 0‖)
        nativePositionPlaneRelevantMass base.2 κ ρ 1 1 Z ≤ m ∧
        nativePositionPlaneIrrelevantMass base.2 κ ρ 1 1 Z ≤ m ∧
        ordinaryUVDepthOneRead P i g.1 ∧
        Packet7W1SelectedOrdinarySeedData P i κ ρ C g.1 (seedT g) (seedP g)) ∧
      ∀ g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R}, ∀ j,
        Prefix (packet7C3SelectedChart P i) R ε g.1 j →
        Packet7W1SelectedPhysicalAtDepth P i R ε κ ρ e Q hκ.le
          (seedT g) (seedP g) U V g.1 g.property j

end TiltedIsing.Impl.Reference.Packet7R1
