-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W1SelectedPhysicalRevised
public import TiltedIsing.Impl.Reference.W4DepthZeroRemaining
public import TiltedIsing.Impl.Reference.NativeColumnProbeLimit
public import TiltedIsing.Impl.Reference.SelectedSignedRows
public import TiltedIsing.Impl.Reference.NativeUVCalibratedSeed

/-! # Receiving rows for the adopted W1 interface -/

@[expose] public section

open Finset Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

/-- Extend period words on the coupling disc by zero outside it. -/
noncomputable def packet7W1V2PeriodWordsAll
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b)
    (R κ ρ : ℝ) (U : Packet7W4TorusWords P i R κ ρ) :
    ∀ (_z : ℂ) (k : ℕ) (L : ℝ), NativePositionPeriodWords
      (nativePositionTrackLabels
        (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1)
        (Nat.succ k)).2
      (packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L)
      κ ρ (((2 : ℝ)^Nat.succ k)⁻¹) := by
  classical
  exact fun z k L => if hz : z ∈ Metric.ball (0 : ℂ) R then U ⟨z, hz⟩ k L
    else packet7W1ZeroPeriodWords
      (nativePositionTrackLabels
        (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1)
        (Nat.succ k)).2
      (packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L)
      κ ρ (((2 : ℝ)^Nat.succ k)⁻¹)

/-- Extend plane words on the coupling disc by zero outside it. -/
noncomputable def packet7W1V2PlaneWordsAll
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b)
    (R κ ρ : ℝ) (V : Packet7W4PlaneWords P i R κ ρ) :
    ∀ (_z : ℂ) (k : ℕ), NativePositionPlaneWords
      (nativePositionTrackLabels
        (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1)
        (Nat.succ k)).2 κ ρ (((2 : ℝ)^Nat.succ k)⁻¹) := by
  classical
  exact fun z k => if hz : z ∈ Metric.ball (0 : ℂ) R then V ⟨z, hz⟩ k
    else packet7W1ZeroPlaneWords
      (nativePositionTrackLabels
        (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1)
        (Nat.succ k)).2 κ ρ (((2 : ℝ)^Nat.succ k)⁻¹)

/-- The all-depth receiving rows follow by induction from W4's
depth-zero instance and the one-step W1 rule. The one-step rule remains the
explicit input to this assembly theorem. -/
theorem packet7W1SelectedPhysicalV2_allDepthReceivingRows_of_w4Base_and_step
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b)
    (R ε κ ρ e Q B C : ℝ) (hκ : 0 ≤ κ)
    (seedT : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (seedP : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (U : Packet7W4TorusWords P i R κ ρ)
    (V : Packet7W4PlaneWords P i R κ ρ)
    (hBase : Packet7W4SelectedDepthZeroInstance P i R ε κ ρ e Q B C hκ
      seedT seedP U V)
    (hStep : Packet7W1Step (packet7C3SelectedChart P i)
      (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1)
      κ ρ hκ (fun z => selectedOrdinaryUVEndpoint P i z)
      (fun z w => markedUVRaw (packet7C3SelectedChart P i) z w)
      (packet7W1V2PeriodWordsAll P i R κ ρ U)
      (packet7W1V2PlaneWordsAll P i R κ ρ V) 1 R ε) :
    ∀ (g : ℂ) (j : ℕ),
      Prefix (packet7C3SelectedChart P i) R ε g j →
      AtDepth (packet7C3SelectedChart P i)
        (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1)
        κ ρ hκ (fun z => selectedOrdinaryUVEndpoint P i z)
        (fun z w => markedUVRaw (packet7C3SelectedChart P i) z w)
        (packet7W1V2PeriodWordsAll P i R κ ρ U)
        (packet7W1V2PlaneWordsAll P i R κ ρ V) 1 g j := by
  let G := packet7C3SelectedChart P i
  let base := Packet7W1SelectedCombinedBase G 1
  have hBase' : ∀ g : ℂ, Prefix G R ε g 0 →
      AtDepth G base κ ρ hκ (fun z => selectedOrdinaryUVEndpoint P i z)
        (fun z w => markedUVRaw G z w)
        (packet7W1V2PeriodWordsAll P i R κ ρ U)
        (packet7W1V2PlaneWordsAll P i R κ ρ V) 1 g 0 := by
    intro g hprefix
    have h := hBase ⟨g, hprefix.1⟩ hprefix
    have hPhysical := h.2
    change _ ∧ AtDepth G base κ ρ hκ (fun z => selectedOrdinaryUVEndpoint P i z)
      (fun z w => markedUVRaw G z w)
      (packet7W1V2PeriodWordsAll P i R κ ρ U)
      (packet7W1V2PlaneWordsAll P i R κ ρ V) 1 g 0 ∧ _ at hPhysical
    exact hPhysical.2.1
  exact packet7W1_of_base_and_step G base κ ρ hκ
    (fun z => selectedOrdinaryUVEndpoint P i z)
    (fun z w => markedUVRaw G z w)
    (packet7W1V2PeriodWordsAll P i R κ ρ U)
    (packet7W1V2PlaneWordsAll P i R κ ρ V) 1 R ε hBase' hStep

/-- The depth predicate includes this `AtDepth` receiving-row clause. -/
theorem packet7W1SelectedPhysicalAtDepthV2_receivingRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b)
    (R ε κ ρ e Q : ℝ) (hκ : 0 ≤ κ)
    (seedT : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (μ : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ → ∀ q : NativeUVMarkedIndex,
      VectorMeasure ((Fin q.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (seedP : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (U : Packet7W4TorusWords P i R κ ρ)
    (V : Packet7W4PlaneWords P i R κ ρ)
    (g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R}) (j : ℕ)
    (h : Packet7W1SelectedPhysicalAtDepthV2 P i R ε κ ρ e Q hκ
      (seedT g) (μ g) (seedP g) U V g.1 g.property j) :
    AtDepth (packet7C3SelectedChart P i)
      (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1)
      κ ρ hκ (fun z => selectedOrdinaryUVEndpoint P i z)
      (fun z w => markedUVRaw (packet7C3SelectedChart P i) z w)
      (packet7W1V2PeriodWordsAll P i R κ ρ U)
      (packet7W1V2PlaneWordsAll P i R κ ρ V) 1 g.1 j := by
  classical
  letI instDecidablePred : DecidablePred
      (fun z : ℂ => z ∈ Metric.ball (0 : ℂ) R) :=
    fun z => Classical.propDecidable (z ∈ Metric.ball (0 : ℂ) R)
  have hRows := h.2.1
  change AtDepth (packet7C3SelectedChart P i)
    (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1)
    κ ρ hκ (fun z => selectedOrdinaryUVEndpoint P i z)
    (fun z w => markedUVRaw (packet7C3SelectedChart P i) z w)
    (packet7W1V2PeriodWordsAll P i R κ ρ U)
    (packet7W1V2PlaneWordsAll P i R κ ρ V) 1 g.1 j at hRows
  exact hRows

/-- All depth clauses except the `AtDepth` receiving-row package. This
remainder records the R1 state, seed and track identities, restoration, mass
and quartic bounds, and the transfer read with its density limit. -/
noncomputable def Packet7W1SelectedPhysicalAtDepthV2Rest
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b)
    (R ε κ ρ e Q : ℝ) (hκ : 0 ≤ κ)
    (seedT : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (μ : ℝ → ∀ q : NativeUVMarkedIndex,
      VectorMeasure ((Fin q.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (seedP : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (U : Packet7W4TorusWords P i R κ ρ)
    (V : Packet7W4PlaneWords P i R κ ρ)
    (g : ℂ) (hg : g ∈ Metric.ball (0 : ℂ) R) (j : ℕ) : Prop :=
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
      (X : NativePositionWords (nativePositionTrackLabels base k).2) :=
    nativePositionShellRowsP (nativePositionTrackLabels base k).2
      nativePositionLocalWordLabels G g k X (planeContacts k)
  let planeTrack (k : ℕ) := nativeJetRecursiveTrack
    (Pair := fun k _ => NativePositionWords (nativePositionTrackLabels base k).2)
    (fun _ => packet7W1SelectedCombinedPlaneSeed G g 1 seedP)
    planeShell k
  let x (L : ℝ) := nativeCalibratedInsertion G g 1 L j
  let incomingT (L : ℝ) := nativePositionTorusTrack base G g 0 torusSeed j L
  let centeredT (L : ℝ) := if hT : 0 < packet7InitialRadius G / 2 * L then
    letI instFactT : Fact (0 < packet7InitialRadius G / 2 * L) := ⟨hT⟩
    letI instFactScale : Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius G / 2 * L)) :=
      ⟨mul_pos (inv_pos.mpr (pow_pos (by norm_num) j)) hT⟩
    nativePositionColumnRowsT (nativePositionTrackLabels base j).2
      G g 1 j L (incomingT L) (x L)
    else 0
  let outgoingT (L : ℝ) := nativePositionTorusTrack base G g 0 torusSeed (Nat.succ j) L
  let incomingP := planeTrack j 0
  let centeredP := nativePositionShellRowsP (nativePositionTrackLabels base j).2
    nativePositionLocalWordLabels G g j incomingP
      (Fin.cases (nativePositionPrescribedContacts G g 1 (j+1) 0) (fun _ _ => 0))
  let outgoingP := planeTrack (Nat.succ j) 0
  Packet7C3JointInductionState.{0} G R ε
    (fun z p => Packet7R1DepthR1State G z 1 p) g (Nat.succ j) ∧
  (∀ᶠ L : ℝ in atTop, ∀ l, (U ⟨g, hg⟩ j L 0).val l = outgoingT L 0 l) ∧
  (∀ᶠ L : ℝ in atTop, ∀ l, (U ⟨g, hg⟩ j L 1).val l = b₀ • centeredT L 1 l) ∧
  (∀ l, (V ⟨g, hg⟩ j 0).val l = outgoingP 0 l) ∧
  (∀ l, (V ⟨g, hg⟩ j 1).val l = b₀ • centeredP 1 l) ∧
  (Prefix G R ε g j →
    ∀ L hT, Packet7W1SelectedMarkedCenterRestore (nativePositionTrackLabels base j).2
      G g j L hT (incomingT L) incomingP (outgoingT L) outgoingP) ∧
  (let lab := (nativePositionTrackLabels base j).2
   let r := ((2 : ℝ)^j)⁻¹
   nativeJetPlaneFamilyMass (lab.degree 0) κ ρ r r (lab.directions 0) (incomingP 0) ≤
     ENNReal.ofReal e ∧
   ∀ᶠ L : ℝ in atTop, nativeJetFamilyMassAt (lab.degree 0)
     (packet7InitialRadius G/2*L) κ (24/25*ρ) r r (lab.directions 0) (incomingT L 0) ≤
     ENNReal.ofReal e) ∧
  (∀ k ≤ j, ‖((packet7C3NativeOrdinaryHistory G g).localCoefficients (k+1)).quartic /
    ((packet7C3Parameters G).sqrtDisc : ℂ)^2‖ ≤ Q * ‖g‖) ∧
  (let k := j + 1
   let c := packet7InitialRadius G
   (∀ᶠ L : ℝ in atTop, ∀ hT : 0 < c / 2 * L,
      let Q := nativeReceivingLowModeProjection c L k
      ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
        (∀ Z, read (Q Z) = read Z) →
        HasSum (fun l =>
          read (nativePositionTorusTrackRow base G k L hT 1 (outgoingT L) l))
          (read (Q (nativeReceivingTransfer G g L j (x L))))) ∧
    Tendsto (fun L : ℝ => nativeFiniteDensity G g 1 L k) atTop
      (𝓝 (packet7C3ComplexDensity G g k 1)))

/-- Qualitative native-column limits determine the actual finite-density
limit at every fixed depth. The finite receiving identity supplies the
induction, and the probe identity identifies its limit with the native
outgoing density. -/
theorem nativeFiniteDensity_tendsto_of_nativeColumnLimits
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (hcal : packet7C3ComplexOutgoingDensity D g 0 w ≠ 0)
    (hdiv : ∀ j, nativeDivisor D g j ≠ 0)
    (hzero : Tendsto (fun L : ℝ => nativeFiniteDensity D g w L 0) atTop
      (𝓝 (packet7C3ComplexDensity D g 0 w)))
    (k : ℕ → ℕ → ℂ) (u : ℕ → ℂ)
    (hk : ∀ j t, t ≤ j → Tendsto (fun L : ℝ => nativeBirthColumn D g w L j t)
      atTop (𝓝 (k j t)))
    (hu : ∀ j, Tendsto (fun L : ℝ => nativeInitialColumn D g w L j) atTop (𝓝 (u j))) :
    ∀ j, Tendsto (fun L : ℝ => nativeFiniteDensity D g w L j) atTop
      (𝓝 (packet7C3ComplexDensity D g j w)) := by
  have hfield (j : ℕ) : gmt20NativeField (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian g j ≠ 0 := by
    unfold gmt20NativeField
    rw [packet7C3_bareField_eq_one, Complex.ofReal_one, one_mul]
    exact prod_ne_zero_iff.mpr fun j _ => hdiv j
  have hq : ∀ j, Tendsto (fun L : ℝ => nativeFiniteDensity D g w L j) atTop
      (𝓝 (packet7C3ComplexDensity D g j w)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact hzero
      | succ j =>
        have hPrevious (t : ℕ) (ht : t ≤ j) := ih t (Nat.lt_succ_of_le ht)
        have hSum : Tendsto (fun L : ℝ => ∑ t ∈ range (j+1),
            nativeBirthColumn D g w L j t * nativeFiniteDensity D g w L t) atTop
            (𝓝 (∑ t ∈ range (j+1), k j t * packet7C3ComplexDensity D g t w)) := by
          apply tendsto_finsetSum
          intro t ht
          have ht' : t ≤ j := Nat.le_of_lt_succ (mem_range.mp ht)
          exact (hk j t ht').mul (hPrevious t ht')
        have hCarry := (tendsto_const_nhds (x := nativeCarry D j g)).mul
          (hPrevious j le_rfl)
        have hRight := hCarry.add hSum |>.add (hu j)
        have hFinite : Tendsto (fun L : ℝ => nativeFiniteDensity D g w L (j+1)) atTop
            (𝓝 (nativeCarry D j g * packet7C3ComplexDensity D g j w +
              (∑ t ∈ range (j+1), k j t * packet7C3ComplexDensity D g t w) + u j)) :=
          hRight.congr fun L => (nativeFiniteDensity_succ_eq_receiving_rows D g w L j).symm
        let ζ := nativeDivisor D g (j+1)
        let q₀ := packet7C3ComplexOutgoingDensity D g 0 w
        have hζ : ζ ≠ 0 := hdiv (j+1)
        have hProbe : Tendsto (fun L : ℝ => nativeSourceProbe (packet7InitialRadius D) L
            (0, 0) w w (gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile
              (packet7InitialRadius D) packet7Gaussian g w w (j+1) L)) atTop
            (𝓝 (ζ * q₀ * (nativeCarry D j g * packet7C3ComplexDensity D g j w +
              (∑ t ∈ range (j+1), k j t * packet7C3ComplexDensity D g t w) + u j))) :=
          (hFinite.const_mul (ζ * q₀)).congr fun L => by
            dsimp only [nativeFiniteDensity, nativeOutgoingProbe, nativeCalibratedInsertion]
            simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
            let p := nativeSourceProbe (packet7InitialRadius D) L (0, 0) w w
              (gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile
                (packet7InitialRadius D) packet7Gaussian g w w (j+1) L)
            change (ζ * q₀) * (q₀⁻¹ * (ζ⁻¹ * p)) = p
            calc
              _ = p * (q₀ * q₀⁻¹) * (ζ * ζ⁻¹) := by ac_rfl
              _ = p := by simp [hζ, hcal, q₀]
        unfold nativeFiniteDensity nativeCalibratedInsertion
        simpa only [map_smul, smul_eq_mul, div_eq_mul_inv, mul_comm] using
          nativeDensity_tendsto_of_probe D g w (j+1) (hfield (j+1)) hProbe
  exact hq

/-- The column limits supply amendment (d)'s density clause on the
small-member disc. The selector can intersect this radius with its other
depth-uniform caps before choosing the coupling disc. -/
theorem selectedNativeFiniteDensity_tendsto_allDepth_of_proposition10
    (support : ℝ) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ}
      {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
        g ∈ ball (0 : ℂ) d → ∀ j,
          Tendsto (fun L : ℝ => nativeFiniteDensity (packet7C3SelectedChart P i) g 1 L j)
            atTop (𝓝 (packet7C3ComplexDensity (packet7C3SelectedChart P i) g j 1)) := by
  obtain ⟨S, hS, hSelected⟩ :=
    selectedNativeSignedRows_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs
  obtain ⟨dS, A, hdS, hA, hComparison, k, u, hk, hu, _⟩ := hSelected P hs
  obtain ⟨dG, hdG, hGuards⟩ := selectedNativeUVRestart_initialColumn_guards P
  obtain ⟨dZ, hdZ, hZero⟩ := selectedNativeFiniteDensity_zero_tendsto P
  let d := min dS (min dG (min dZ ((1/2)/A)))
  have hd : 0 < d := lt_min hdS (lt_min hdG (lt_min hdZ (by positivity)))
  refine ⟨d, hd, ?_⟩
  intro i g hg j
  let D := packet7C3SelectedChart P i
  have hgS : g ∈ ball (0 : ℂ) dS := ball_subset_ball (by dsimp [d]; simp) hg
  have hgG : g ∈ ball (0 : ℂ) dG := ball_subset_ball (by dsimp [d]; simp) hg
  have hgZ : g ∈ ball (0 : ℂ) dZ := ball_subset_ball (by dsimp [d]; simp) hg
  obtain ⟨hdiv0, hcal, _⟩ := hGuards i 1 g hgG
  have hdiv (n : ℕ) : nativeDivisor D g n ≠ 0 := by
    cases n with
    | zero => exact hdiv0
    | succ n =>
      intro hz
      have hnorm : ‖g‖ < (1/2)/A := (mem_ball_zero_iff.mp hg).trans_le (by dsimp [d]; simp)
      have hsmall : A * ‖g‖ < 1/2 := by
        rw [mul_comm]
        exact (lt_div_iff₀ hA).mp hnorm
      have hNear := (hComparison i).2.2 n g hgS |>.1
      change ‖(nativeDivisor D g (n+1))⁻¹ - 1‖ ≤ A * ‖g‖ at hNear
      rw [hz, inv_zero, zero_sub, norm_neg, norm_one] at hNear
      linarith only [hNear, hsmall]
  have hzero : Tendsto (fun L : ℝ => nativeFiniteDensity D g 1 L 0) atTop
      (𝓝 (packet7C3ComplexDensity D g 0 1)) := by
    have h := hZero i 1 g hgZ
    have hq : packet7C3ComplexDensity D g 0 1 = 1 := div_self hcal
    rw [hq]
    exact h
  have hAll := nativeFiniteDensity_tendsto_of_nativeColumnLimits D g 1 hcal hdiv hzero
      (k i 1 · · g) (u i 1 · g) (fun n t ht => hk i 1 g hgS n t ht)
      (fun n => hu i 1 g hgS n)
  simpa only [D] using hAll j

/-- Package the selected finite-density limit with the radius inequality
needed by the selector. Choosing the coupling radius below `d` makes
the density clause hold at every depth. -/
theorem selectedNativeFiniteDensity_tendsto_on_disc_of_proposition10
    (support : ℝ) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ}
      {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ d > 0, ∀ R : ℝ, R ≤ d →
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
          g ∈ ball (0 : ℂ) R → ∀ j,
            Tendsto (fun L : ℝ => nativeFiniteDensity
              (packet7C3SelectedChart P i) g 1 L (j+1)) atTop
              (𝓝 (packet7C3ComplexDensity (packet7C3SelectedChart P i) g (j+1) 1)) := by
  obtain ⟨S, hS, hSelected⟩ :=
    selectedNativeFiniteDensity_tendsto_allDepth_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs
  obtain ⟨d, hd, hDensity⟩ := hSelected P hs
  refine ⟨d, hd, ?_⟩
  intro R hRd i g hg j
  exact hDensity i g (ball_subset_ball hRd hg) (j+1)

/-- Transfer the receiving-row conjunct of the original depth result to the revised depth predicate;
its additional clauses remain explicit in `hRest`. -/
theorem packet7W1SelectedPhysicalAtDepthV2_of_originalDepth_and_rest
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b)
    (R ε κ ρ e Q : ℝ) (hκ : 0 ≤ κ)
    (seedT : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (μ : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ → ∀ q : NativeUVMarkedIndex,
      VectorMeasure ((Fin q.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (seedP : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (U : Packet7W4TorusWords P i R κ ρ)
    (V : Packet7W4PlaneWords P i R κ ρ)
    (g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R}) (j : ℕ)
    (hOriginal : Packet7W1SelectedPhysicalAtDepth P i R ε κ ρ e Q hκ
      (seedT g) (seedP g) U V g.1 g.property j)
    (hRest : Packet7W1SelectedPhysicalAtDepthV2Rest P i R ε κ ρ e Q hκ
      (seedT g) (μ g) (seedP g) U V g.1 g.property j) :
    Packet7W1SelectedPhysicalAtDepthV2 P i R ε κ ρ e Q hκ
      (seedT g) (μ g) (seedP g) U V g.1 g.property j := by
  classical
  letI instDecidablePred : DecidablePred
      (fun z : ℂ => z ∈ Metric.ball (0 : ℂ) R) :=
    fun z => Classical.propDecidable (z ∈ Metric.ball (0 : ℂ) R)
  have hRows := hOriginal.2.1
  change AtDepth (packet7C3SelectedChart P i)
    (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1)
    κ ρ hκ (fun z => selectedOrdinaryUVEndpoint P i z)
    (fun z w => markedUVRaw (packet7C3SelectedChart P i) z w)
    (packet7W1V2PeriodWordsAll P i R κ ρ U)
    (packet7W1V2PlaneWordsAll P i R κ ρ V) 1 g.1 j at hRows
  unfold Packet7W1SelectedPhysicalAtDepthV2
  unfold Packet7W1SelectedPhysicalAtDepthV2Rest at hRest
  exact ⟨hRest.1, hRows, hRest.2⟩

/-- Assemble the row induction with the remaining depth clauses. -/
theorem packet7W1SelectedPhysicalAtDepthV2_of_receivingRows_and_rest
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b)
    (R ε κ ρ e Q : ℝ) (hκ : 0 ≤ κ)
    (seedT : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (μ : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ → ∀ q : NativeUVMarkedIndex,
      VectorMeasure ((Fin q.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (seedP : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (U : Packet7W4TorusWords P i R κ ρ)
    (V : Packet7W4PlaneWords P i R κ ρ)
    (g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R}) (j : ℕ)
    (hRows : AtDepth (packet7C3SelectedChart P i)
      (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1)
      κ ρ hκ (fun z => selectedOrdinaryUVEndpoint P i z)
      (fun z w => markedUVRaw (packet7C3SelectedChart P i) z w)
      (packet7W1V2PeriodWordsAll P i R κ ρ U)
      (packet7W1V2PlaneWordsAll P i R κ ρ V) 1 g.1 j)
    (hRest : Packet7W1SelectedPhysicalAtDepthV2Rest P i R ε κ ρ e Q hκ
      (seedT g) (μ g) (seedP g) U V g.1 g.property j) :
    Packet7W1SelectedPhysicalAtDepthV2 P i R ε κ ρ e Q hκ
      (seedT g) (μ g) (seedP g) U V g.1 g.property j := by
  classical
  letI instDecidablePred : DecidablePred
      (fun z : ℂ => z ∈ Metric.ball (0 : ℂ) R) :=
    fun z => Classical.propDecidable (z ∈ Metric.ball (0 : ℂ) R)
  unfold Packet7W1SelectedPhysicalAtDepthV2
  unfold Packet7W1SelectedPhysicalAtDepthV2Rest at hRest
  exact ⟨hRest.1, hRows, hRest.2⟩

/-- W4's depth-zero base and the W1 step assemble the receiving rows into the
full depth predicate once the explicit non-row remainder is supplied. -/
theorem packet7W1SelectedPhysicalV2_allDepthAtDepth_of_w4Base_step_and_rest
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b)
    (R ε κ ρ e Q B C : ℝ) (hκ : 0 ≤ κ)
    (seedT : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (μ : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} → ℝ → ∀ q : NativeUVMarkedIndex,
      VectorMeasure ((Fin q.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (seedP : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} →
      NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (U : Packet7W4TorusWords P i R κ ρ)
    (V : Packet7W4PlaneWords P i R κ ρ)
    (hBase : Packet7W4SelectedDepthZeroInstance P i R ε κ ρ e Q B C hκ
      seedT seedP U V)
    (hStep : Packet7W1Step (packet7C3SelectedChart P i)
      (Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1)
      κ ρ hκ (fun z => selectedOrdinaryUVEndpoint P i z)
      (fun z w => markedUVRaw (packet7C3SelectedChart P i) z w)
      (packet7W1V2PeriodWordsAll P i R κ ρ U)
      (packet7W1V2PlaneWordsAll P i R κ ρ V) 1 R ε)
    (hRest : ∀ (g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R}) (j : ℕ),
      Prefix (packet7C3SelectedChart P i) R ε g.1 j →
      Packet7W1SelectedPhysicalAtDepthV2Rest P i R ε κ ρ e Q hκ
        (seedT g) (μ g) (seedP g) U V g.1 g.property j) :
    ∀ (g : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R}) (j : ℕ),
      Prefix (packet7C3SelectedChart P i) R ε g.1 j →
      Packet7W1SelectedPhysicalAtDepthV2 P i R ε κ ρ e Q hκ
        (seedT g) (μ g) (seedP g) U V g.1 g.property j := by
  intro g j hprefix
  apply packet7W1SelectedPhysicalAtDepthV2_of_receivingRows_and_rest P i R ε κ ρ e Q hκ
    seedT μ seedP U V g j
  · exact packet7W1SelectedPhysicalV2_allDepthReceivingRows_of_w4Base_and_step
      P i R ε κ ρ e Q B C hκ seedT seedP U V hBase hStep g.1 j hprefix
  · exact hRest g j hprefix

end TiltedIsing.Impl.Reference.Packet7R1
