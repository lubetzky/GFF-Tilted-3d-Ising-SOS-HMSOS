-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W1SelectedPhysical
public import TiltedIsing.Impl.Reference.PositionOrdinarySeedIdentification
import Mathlib.Tactic

/-! # Adopted selected W1 physical statement -/

@[expose] public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

/-- The depth clause carries the actual finite-period marked UV family
through the torus seed, chosen independently of the depth. -/
noncomputable def Packet7W1SelectedPhysicalAtDepthV2
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (R ε κ ρ e Q : ℝ) (hκ : 0 ≤ κ)
    (seedT : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (μ : ℝ → ∀ q : NativeUVMarkedIndex,
      VectorMeasure ((Fin q.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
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
  let torusSeed : ℝ → NativePositionWords base.2 := fun L =>
    Fin.cases (motive := fun m =>
      (i : base.1 m) →
        VectorMeasure ((Fin (base.2.degree m i) ⊕ Fin m.val) → ℝ × ℝ) ℂ)
      (seedT L 0) (fun i l => by
        have hi : i = 0 := Fin.eq_zero i
        subst i
        exact match l with
        | .inl _ => selectedMarkedUVPositionSeed G g 1 1 (.inl ())
        | .inr q => b₀⁻¹ • μ L q)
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
  let incomingT (L : ℝ) := nativePositionTorusTrack base G g 0
    torusSeed j L
  let centeredT (L : ℝ) := if hT : 0 < packet7InitialRadius G / 2 * L then
    letI instFactT : Fact (0 < packet7InitialRadius G / 2 * L) := ⟨hT⟩
    letI instFactScale : Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius G / 2 * L)) := by
      exact ⟨mul_pos (inv_pos.mpr (pow_pos (by norm_num) j)) hT⟩
    nativePositionColumnRowsT (nativePositionTrackLabels base j).2
      G g 1 j L (incomingT L) (x L)
    else 0
  let outgoingT (L : ℝ) := nativePositionTorusTrack base G g 0
    torusSeed (Nat.succ j) L
  let incomingP := planeTrack j 0
  let centeredP := nativePositionShellRowsP (nativePositionTrackLabels base j).2
    nativePositionLocalWordLabels G g j incomingP
      (Fin.cases (nativePositionPrescribedContacts G g 1 (j+1) 0) (fun _ _ => 0))
  let outgoingP := planeTrack (Nat.succ j) 0
  letI instDecidablePred : DecidablePred (fun z : ℂ => z ∈ Metric.ball (0 : ℂ) R) :=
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
  (∀ᶠ L : ℝ in atTop, ∀ l, (U ⟨g,hg⟩ j L 0).val l = outgoingT L 0 l) ∧
  (∀ᶠ L : ℝ in atTop, ∀ l, (U ⟨g,hg⟩ j L 1).val l = b₀ • centeredT L 1 l) ∧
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
  (let k := j + 1; let c := packet7InitialRadius G;
    (∀ᶠ L : ℝ in atTop, ∀ hT : 0 < c / 2 * L,
      let Q := nativeReceivingLowModeProjection c L k
      ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
        (∀ Z, read (Q Z) = read Z) →
        HasSum (fun l => read (nativePositionTorusTrackRow base G k L hT 1 (outgoingT L) l))
          (read (Q (nativeReceivingTransfer G g L j (x L))))) ∧
    Tendsto (fun L : ℝ => nativeFiniteDensity G g 1 L k) atTop
      (𝓝 (packet7C3ComplexDensity G g k 1)))

/-- Adopted W1 interface. It places a positive spatial cap before the degree
price, uses the cutoff-limits seed producer, and retains the same finite-period
torus seed equation on the selected `seedT`. For each chart and coupling the
finite-period marked family is selected before depth. The marked row read and
density limit are eventual in the period. -/
noncomputable def Packet7W1SelectedPhysicalV2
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
  ∃ (κ₀ : ℝ), 0 < κ₀ ∧
  ∃ (ρ : ℝ) (hρ : 1 ≤ ρ),
    let uv := selectedPositionOrdinaryTrackSeed_of_uv_cutoffLimits P ρ hρ
    let cap := min κ₀ ([pin.choose, uv.choose_spec.choose_spec.choose, rc.choose,
      col.choose_spec.choose_spec.choose, birth.choose_spec.choose_spec.choose,
      ord.choose_spec.choose_spec.choose, src.choose_spec.choose_spec.choose,
      op.choose_spec.choose_spec.choose].foldr min sp.choose_spec.choose)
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
        (μ : ∀ (_z : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R}) (L : ℝ)
          (q : NativeUVMarkedIndex),
          VectorMeasure ((Fin q.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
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
        Packet7W1SelectedPhysicalAtDepthV2 P i R ε κ ρ e Q hκ.le
          (seedT g) (μ g) (seedP g) U V g.1 g.property j

end TiltedIsing.Impl.Reference.Packet7R1
