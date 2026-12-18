-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3CoefficientLifts
public import TiltedIsing.Impl.Reference.C3SeedVolumeUniqueness
public import TiltedIsing.Impl.Reference.NativeCoefficientGuardedSeed
public import TiltedIsing.Impl.Reference.C3SelectedFamily
public import TiltedIsing.Impl.Reference.W1SelectedPhysical
public import TiltedIsing.Impl.Reference.W1MarkedSums
public import TiltedIsing.Impl.Reference.PositionOrdinaryShellStepReads
public import TiltedIsing.Impl.Reference.PositionMatchedQuarticVolume
public import TiltedIsing.Impl.Reference.NativeColumnCenteredRows
public import TiltedIsing.Impl.Reference.PositionOrdinarySeedIdentification
public import TiltedIsing.Impl.RG.CoefficientRgStatementsWitnesses
public import TiltedIsing.Impl.RG.DressedDispersionSourceWitness
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingWitness
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2PrefixScaling
public import TiltedIsing.Impl.Reference.C3WardFirstShellBudget
public import TiltedIsing.Impl.Reference.PlaneTargetCoordinates
import TiltedIsing.Impl.Reference.PositionMaskedReads
import TiltedIsing.Impl.Reference.PositionWordSupport
import Mathlib.Tactic

/-! # Depth-one inputs for the W4 base -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.RG
open TiltedIsing.Impl.RG.Weak51
open Metric
open Filter MeasureTheory
open scoped Topology
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/- The first plane successor read reduces to its retained Fourier coordinates.
The coordinate identities are uniform over the retained support. -/
@[expose] def FirstShellRetainedSymbols
    (B : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (G : AdaptedInfraredCutoffData)
    (V : NativePositionWords (nativePositionTrackLabels B 1).2)
    (K : JetKernel G.shell.p) : Prop := by
  classical
  exact let c := packet7InitialRadius G
  ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < c / 2 * L,
    ∀ (n : ℕ) (u : Finset (Fin (4 * irDim c L))) (hn : u.card = n + 2)
      (i : Fin (n + 2) → Fin (irDim c L)) (p : Fin (n + 2) → Bool),
      (∀ k, u.orderEmbOfFin hn k = phiIdx (i k) (p k)) →
      (∀ Z, (basis _).coord u (nativeReceivingLowModeProjection c L 1 Z) =
        (basis _).coord u Z) →
      let m k := (irEquiv c L).symm (i k)
      let α k := packet7C3SeedJetLabel G (m k).2 (p k)
      let q k := packet7C3NativeModeMomentum G L (α k, (m k).1)
      HasSum (fun l => (basis _).coord u
        (nativePositionTorusTrackRow B G 1 L hT 0 V l))
        ((∏ k, if p k then (1 : ℂ) else -1) * (((L : ℂ) ^ 2) ^ (n + 1))⁻¹ *
          (if InfraredReciprocalMomentum
            (∑ k, infraredPhysicalMomenta G.shell.p α q k)
           then K.symbol (n + 1) α q else 0))

/-- At depth one, the ordinary masked read is exactly the retained
coordinate identity for the calibrated antiperiodized shell input. -/
theorem firstShellRead_iff_retainedSymbols
    (B : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (G : AdaptedInfraredCutoffData)
    (V : NativePositionWords (nativePositionTrackLabels B 1).2)
    (K : JetKernel G.shell.p) :
    (let c := packet7InitialRadius G
     ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < c / 2 * L,
       ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
         (∀ Z, read (nativeReceivingLowModeProjection c L 1 Z) = read Z) →
         HasSum (fun l => read (nativePositionTorusTrackRow B G 1 L hT 0 V l))
           (read (nativeReceivingLowModeProjection c L 1
             (packet7C3AntiperiodizeOrdinary G L K)))) ↔
      FirstShellRetainedSymbols B G V K := by
  classical
  constructor
  · intro hRead
    change ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < packet7InitialRadius G / 2 * L,
      ∀ (n : ℕ) (u : Finset (Fin (4 * irDim (packet7InitialRadius G) L)))
        (hn : u.card = n + 2) (i : Fin (n + 2) → Fin (irDim (packet7InitialRadius G) L))
        (p : Fin (n + 2) → Bool),
        (∀ k, u.orderEmbOfFin hn k = phiIdx (i k) (p k)) →
        (∀ Z, (basis _).coord u (nativeReceivingLowModeProjection
          (packet7InitialRadius G) L 1 Z) = (basis _).coord u Z) →
        let m k := (irEquiv (packet7InitialRadius G) L).symm (i k)
        let α k := packet7C3SeedJetLabel G (m k).2 (p k)
        let q k := packet7C3NativeModeMomentum G L (α k, (m k).1)
        HasSum (fun l => (basis _).coord u (nativePositionTorusTrackRow B G 1 L hT 0 V l))
          ((∏ k, if p k then (1 : ℂ) else -1) *
            (((L : ℂ) ^ 2) ^ (n + 1))⁻¹ *
            (if InfraredReciprocalMomentum
              (∑ k, infraredPhysicalMomenta G.shell.p α q k)
             then K.symbol (n + 1) α q else 0))
    filter_upwards [hRead] with L hRead
    intro hT n u hn i p hu hMask
    let read : Alg (irDim (packet7InitialRadius G) L) →ₗ[ℂ] ℂ := (basis _).coord u
    have hCoord := hRead hT read (fun Z => hMask Z)
    change HasSum (fun l => (basis _).coord u
      (nativePositionTorusTrackRow B G 1 L hT 0 V l))
      ((basis _).coord u (nativeReceivingLowModeProjection
        (packet7InitialRadius G) L 1 (packet7C3AntiperiodizeOrdinary G L K))) at hCoord
    have hProj := hMask (packet7C3AntiperiodizeOrdinary G L K)
    rw [hProj] at hCoord
    rw [packet7C3AntiperiodizeOrdinary, packet7C3CalibratedAntiperiodization_coord
      G L K u hn i p hu] at hCoord
    exact hCoord
  · intro hSymbols
    change ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < packet7InitialRadius G / 2 * L,
      ∀ read : Alg (irDim (packet7InitialRadius G) L) →ₗ[ℂ] ℂ,
        (∀ Z, read (nativeReceivingLowModeProjection (packet7InitialRadius G) L 1 Z) = read Z) →
        HasSum (fun l => read (nativePositionTorusTrackRow B G 1 L hT 0 V l))
          (read (nativeReceivingLowModeProjection (packet7InitialRadius G) L 1
            (packet7C3AntiperiodizeOrdinary G L K)))
    filter_upwards [hSymbols] with L hSymbols
    intro hT read hRead
    letI : Fact (0 < packet7InitialRadius G / 2 * L) := ⟨hT⟩
    have hCoords : ∀ u : Finset (Fin (4 * irDim (packet7InitialRadius G) L)),
        (∀ Z, (basis _).coord u
          (nativeReceivingLowModeProjection (packet7InitialRadius G) L 1 Z) =
            (basis _).coord u Z) →
        HasSum (fun l => (basis _).coord u
          (nativePositionTorusTrackRow B G 1 L hT 0 V l))
          ((basis _).coord u (packet7C3AntiperiodizeOrdinary G L K)) := by
      intro u hMask
      by_cases hsmall : u.card < 2
      · have hRows : ∀ l, (basis _).coord u
            (nativePositionTorusTrackRow B G 1 L hT 0 V l) = 0 := by
          intro l
          let C := (nativePositionTrackLabels B 1).2
          let f := C.degree 0 l
          have hfpos : 0 < f := C.positive 0 l
          have hfEven : Even f := C.even 0 l
          change (basis _).coord u (nativeSuccessorPairedJetWord
            (packet7InitialRadius G) L (packet7InitialRadius G / 2 * L)
            (Real.sqrt ((packet7InitialRadius G / 2)^3 *
              (packet7C3Parameters G).sqrtDisc) : ℂ)⁻¹
            (C.colors 0 l) (C.directions 0 l) (V 0 l)) = 0
          exact nativeSuccessorPairedJetWord_coord_eq_zero_of_card_ne
            (packet7InitialRadius G) L (packet7InitialRadius G / 2 * L)
            (Real.sqrt ((packet7InitialRadius G / 2)^3 *
              (packet7C3Parameters G).sqrtDisc) : ℂ)⁻¹
            (C.colors 0 l) (C.directions 0 l) (V 0 l) (by
              intro heq
              have hfLower : 2 ≤ f := by
                rcases hfEven with ⟨k, hk⟩
                omega
              omega)
        have hTarget := packet7C3CalibratedAntiperiodization_coord_eq_zero_of_card_lt
          G L K u hsmall
        have hrows' : (fun l => (basis _).coord u
            (nativePositionTorusTrackRow B G 1 L hT 0 V l)) = fun _ => 0 := funext hRows
        simpa only [packet7C3AntiperiodizeOrdinary, hrows', hTarget] using hasSum_zero
      · by_cases hPhi : ∀ l ∈ u, InPhiBlock l
        · have nbound : 2 ≤ u.card := by omega
          let n := u.card - 2
          have hn : u.card = n + 2 := by dsimp [n]; omega
          let i : Fin (n + 2) → Fin (irDim (packet7InitialRadius G) L) := fun k =>
            ⟨(u.orderEmbOfFin hn k).val / 2, by
              have hmem : u.orderEmbOfFin hn k ∈ u := by
                have hrange : u.orderEmbOfFin hn k ∈ Set.range (u.orderEmbOfFin hn) :=
                  ⟨k, rfl⟩
                rw [Finset.range_orderEmbOfFin] at hrange
                exact hrange
              have hk := hPhi _ hmem
              have hk' : (u.orderEmbOfFin hn k).val <
                  2 * irDim (packet7InitialRadius G) L := by
                simpa [InPhiBlock] using hk
              omega⟩
          let p : Fin (n + 2) → Bool := fun k =>
            decide ((u.orderEmbOfFin hn k).val % 2 = 1)
          have hu : ∀ k, u.orderEmbOfFin hn k = phiIdx (i k) (p k) := by
            intro k
            let x := (u.orderEmbOfFin hn k).val
            have hmod : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
            have hdivmod : x % 2 + 2 * (x / 2) = x := by
              simpa [Nat.mul_comm] using Nat.mod_add_div x 2
            rcases hmod with hmod | hmod
            · have hp : p k = false := by simp [p, x, hmod]
              apply Fin.ext
              simp only [phiIdx, Fin.val_mk]
              dsimp [i, x]
              rw [hp]
              simp only [Bool.false_eq_true, ite_false]
              omega
            · have hp : p k = true := by simp [p, x, hmod]
              apply Fin.ext
              simp only [phiIdx, Fin.val_mk]
              dsimp [i, x]
              rw [hp]
              simp only [ite_true]
              omega
          have hSym := hSymbols hT n u hn i p hu hMask
          rw [packet7C3AntiperiodizeOrdinary,
            packet7C3CalibratedAntiperiodization_coord G L K u hn i p hu]
          exact hSym
        · have hRows : ∀ l, (basis _).coord u
              (nativePositionTorusTrackRow B G 1 L hT 0 V l) = 0 := by
            intro l
            let C := (nativePositionTrackLabels B 1).2
            change (basis _).coord u (nativeSuccessorPairedJetWord
              (packet7InitialRadius G) L (packet7InitialRadius G / 2 * L)
              (Real.sqrt ((packet7InitialRadius G / 2)^3 *
                (packet7C3Parameters G).sqrtDisc) : ℂ)⁻¹
              (C.colors 0 l) (C.directions 0 l) (V 0 l)) = 0
            rw [coord_nativeSuccessorPairedJetWord]
            exact nativeSuccessorPairedJetCoord_eq_zero_of_not_all_phi
              (packet7InitialRadius G) L (packet7InitialRadius G / 2 * L)
              (Real.sqrt ((packet7InitialRadius G / 2)^3 *
                (packet7C3Parameters G).sqrtDisc) : ℂ)⁻¹ u hPhi
              (C.colors 0 l) (C.directions 0 l) (V 0 l)
          have htargetPhi : ∃ s ∈ u, ∀ (i : Fin (irDim (packet7InitialRadius G) L))
              (p : Bool), phiIdx i p ≠ s := by
            push Not at hPhi
            obtain ⟨s, hs, hsPhi⟩ := hPhi
            refine ⟨s, hs, ?_⟩
            intro i p hEq
            apply hsPhi
            rw [← hEq]
            have hi := i.isLt
            cases p <;>
              simp only [InPhiBlock, phiIdx, Fin.val_mk, Bool.false_eq_true,
                ite_false, ite_true] <;> omega
          have hTarget := packet7C3CalibratedAntiperiodization_coord_eq_zero_of_not_phi
            G L K u htargetPhi
          have hrows' : (fun l => (basis _).coord u
              (nativePositionTorusTrackRow B G 1 L hT 0 V l)) = fun _ => 0 := funext hRows
          simpa only [packet7C3AntiperiodizeOrdinary, hrows', hTarget] using hasSum_zero
    exact hasSum_maskedRead_of_maskedCoordinates (packet7InitialRadius G) L 1
      (fun l => nativePositionTorusTrackRow B G 1 L hT 0 V l)
      (packet7C3AntiperiodizeOrdinary G L K) hCoords read hRead

/- The fixed-period seed equation supplied by the selected UV producer
transfers the generic coordinate equivalence to the physical plane track. -/
theorem ordinaryUVDepthOneRead_iff_retainedSymbols
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
    (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (hPin : V 0 = nativeCenteredZeroMeasure (nativeStepRatio
      (packet7C3SelectedChart P i) g 0)
      (g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant : ℂ))
      (selectedOrdinaryUVOrders P i)
      (fun ω : ℤˣ =>
        (volume.withDensityᵥ (shellInverseFourierInterpolation
          (fun q =>
            ((Real.sqrt (((packet7InitialRadius (packet7C3SelectedChart P i)) / 2)^3 *
              (packet7C3Parameters (packet7C3SelectedChart P i)).sqrtDisc) : ℂ)⁻¹)^2 *
              (((packet7InitialRadius (packet7C3SelectedChart P i)) / 2 : ℝ) : ℂ)^3 *
              nativeCenteredKineticSymbol (packet7C3Parameters (packet7C3SelectedChart P i)) 2 0
                (nativeStepRatio (packet7C3SelectedChart P i) g 0) ω q))).map
          nativeCenteredKineticPositions)) :
    ordinaryUVDepthOneRead P i g ↔
      FirstShellRetainedSymbols nativePositionOrdinaryTrackSeedLabels
        (packet7C3SelectedChart P i)
        (nativePositionPlaneTrack nativePositionOrdinaryTrackSeedLabels
          (packet7C3SelectedChart P i) g 1 0 V 1)
        (bulk (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i) g 1) := by
  classical
  let B := nativePositionOrdinaryTrackSeedLabels
  let G := packet7C3SelectedChart P i
  let Q := packet7C3Parameters G
  let V₀ : NativePositionWords B.2 :=
    Fin.cases (nativeCenteredZeroMeasure (nativeStepRatio G g 0)
      (g / (Q.discriminant : ℂ)) (selectedOrdinaryUVOrders P i)
      (fun ω : ℤˣ =>
        (volume.withDensityᵥ (shellInverseFourierInterpolation
          (fun q =>
            ((Real.sqrt ((packet7InitialRadius G / 2)^3 * Q.sqrtDisc) : ℂ)⁻¹)^2 *
              ((packet7InitialRadius G / 2 : ℝ) : ℂ)^3 *
              nativeCenteredKineticSymbol Q 2 0 (nativeStepRatio G g 0) ω q))).map
          nativeCenteredKineticPositions))
      (fun _ e => PEmpty.elim e)
  have hPin' : V 0 = V₀ 0 := by
    change V 0 = nativeCenteredZeroMeasure (nativeStepRatio G g 0)
      (g / (Q.discriminant : ℂ)) (selectedOrdinaryUVOrders P i)
      (fun ω : ℤˣ =>
        (volume.withDensityᵥ (shellInverseFourierInterpolation
          (fun q =>
            ((Real.sqrt ((packet7InitialRadius G / 2)^3 * Q.sqrtDisc) : ℂ)⁻¹)^2 *
              ((packet7InitialRadius G / 2 : ℝ) : ℂ)^3 *
              nativeCenteredKineticSymbol Q 2 0 (nativeStepRatio G g 0) ω q))).map
          nativeCenteredKineticPositions)
    exact hPin
  have hTrack (l : (nativePositionTrackLabels B 1).1 0) :
      (nativePositionPlaneTrack B G g 1 0 V 1) 0 l =
        (nativePositionPlaneTrack B G g 1 0 V₀ 1) 0 l := by
    have hRows := nativePositionShellRowsP_zero_congr B.2 nativePositionLocalWordLabels
      G g 0 V V₀ (nativePositionPrescribedContacts G g 1 1)
      (fun x => congrFun hPin' x)
    exact congrFun hRows l
  have hRet :
      FirstShellRetainedSymbols B G (nativePositionPlaneTrack B G g 1 0 V 1)
          (bulk G (selectedOrdinaryUVEndpoint P i) g 1) ↔
        FirstShellRetainedSymbols B G (nativePositionPlaneTrack B G g 1 0 V₀ 1)
          (bulk G (selectedOrdinaryUVEndpoint P i) g 1) := by
    unfold FirstShellRetainedSymbols
    constructor
    · intro h
      filter_upwards [h] with L h
      intro hT n u hn j p hj hMask
      letI : Fact (0 < packet7InitialRadius G / 2 * L) := ⟨hT⟩
      have hrow (l : (nativePositionTrackLabels B 1).1 0) :
          nativePositionTorusTrackRow B G 1 L hT 0
              (nativePositionPlaneTrack B G g 1 0 V 1) l =
            nativePositionTorusTrackRow B G 1 L hT 0
              (nativePositionPlaneTrack B G g 1 0 V₀ 1) l := by
        change nativeSuccessorPairedJetWord (packet7InitialRadius G) L
          (packet7InitialRadius G / 2 * L)
          (Real.sqrt ((packet7InitialRadius G / 2)^3 *
            (packet7C3Parameters G).sqrtDisc) : ℂ)⁻¹
          ((nativePositionTrackLabels B 1).2.colors 0 l)
          ((nativePositionTrackLabels B 1).2.directions 0 l)
          ((nativePositionPlaneTrack B G g 1 0 V 1) 0 l) =
          nativeSuccessorPairedJetWord (packet7InitialRadius G) L
            (packet7InitialRadius G / 2 * L)
            (Real.sqrt ((packet7InitialRadius G / 2)^3 *
              (packet7C3Parameters G).sqrtDisc) : ℂ)⁻¹
            ((nativePositionTrackLabels B 1).2.colors 0 l)
            ((nativePositionTrackLabels B 1).2.directions 0 l)
            ((nativePositionPlaneTrack B G g 1 0 V₀ 1) 0 l)
        exact congrArg (fun μ => nativeSuccessorPairedJetWord
          (packet7InitialRadius G) L (packet7InitialRadius G / 2 * L)
          (Real.sqrt ((packet7InitialRadius G / 2)^3 *
            (packet7C3Parameters G).sqrtDisc) : ℂ)⁻¹
          ((nativePositionTrackLabels B 1).2.colors 0 l)
          ((nativePositionTrackLabels B 1).2.directions 0 l) μ) (hTrack l)
      simpa only [hrow] using h hT n u hn j p hj hMask
    · intro h
      filter_upwards [h] with L h
      intro hT n u hn j p hj hMask
      letI : Fact (0 < packet7InitialRadius G / 2 * L) := ⟨hT⟩
      have hrow (l : (nativePositionTrackLabels B 1).1 0) :
          nativePositionTorusTrackRow B G 1 L hT 0
              (nativePositionPlaneTrack B G g 1 0 V 1) l =
            nativePositionTorusTrackRow B G 1 L hT 0
              (nativePositionPlaneTrack B G g 1 0 V₀ 1) l := by
        change nativeSuccessorPairedJetWord (packet7InitialRadius G) L
          (packet7InitialRadius G / 2 * L)
          (Real.sqrt ((packet7InitialRadius G / 2)^3 *
            (packet7C3Parameters G).sqrtDisc) : ℂ)⁻¹
          ((nativePositionTrackLabels B 1).2.colors 0 l)
          ((nativePositionTrackLabels B 1).2.directions 0 l)
          ((nativePositionPlaneTrack B G g 1 0 V 1) 0 l) =
          nativeSuccessorPairedJetWord (packet7InitialRadius G) L
            (packet7InitialRadius G / 2 * L)
            (Real.sqrt ((packet7InitialRadius G / 2)^3 *
              (packet7C3Parameters G).sqrtDisc) : ℂ)⁻¹
            ((nativePositionTrackLabels B 1).2.colors 0 l)
            ((nativePositionTrackLabels B 1).2.directions 0 l)
            ((nativePositionPlaneTrack B G g 1 0 V₀ 1) 0 l)
        exact congrArg (fun μ => nativeSuccessorPairedJetWord
          (packet7InitialRadius G) L (packet7InitialRadius G / 2 * L)
          (Real.sqrt ((packet7InitialRadius G / 2)^3 *
            (packet7C3Parameters G).sqrtDisc) : ℂ)⁻¹
          ((nativePositionTrackLabels B 1).2.colors 0 l)
          ((nativePositionTrackLabels B 1).2.directions 0 l) μ) (hTrack l)
      simpa only [hrow] using h hT n u hn j p hj hMask
  have hGeneric := firstShellRead_iff_retainedSymbols B G
    (nativePositionPlaneTrack B G g 1 0 V₀ 1)
    (bulk G (selectedOrdinaryUVEndpoint P i) g 1)
  have hBase : ordinaryUVDepthOneRead P i g ↔
      FirstShellRetainedSymbols B G (nativePositionPlaneTrack B G g 1 0 V₀ 1)
        (bulk G (selectedOrdinaryUVEndpoint P i) g 1) := by
    simpa [ordinaryUVDepthOneRead, B, G, Q, V₀,
      packet7C3AntiperiodizeOrdinary] using hGeneric
  exact hBase.trans hRet.symm

/- The UV seed producer pins the ordinary plane initial value. Under the
retained-coordinate identity, this determines the requested first-shell read. -/
theorem selectedFirstShellReduction_of_uv
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ d C κ₀ : ℝ, 0 < d ∧ 0 < C ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      let B := nativePositionOrdinaryTrackSeedLabels
      let G := packet7C3SelectedChart P i
      ∃ (U : ℝ → NativePositionWords B.2) (V : NativePositionWords B.2),
        Packet7W1SelectedOrdinarySeedData P i κ ρ C g U V ∧
        (ordinaryUVDepthOneRead P i g ↔ FirstShellRetainedSymbols B G
          (nativePositionPlaneTrack B G g 1 0 V 1) (bulk G (selectedOrdinaryUVEndpoint P i) g 1)) := by
  obtain ⟨d, C, κ₀, hd, hC, hκ₀, H⟩ :=
    selectedPositionOrdinaryTrackSeed_of_uv_cutoffLimits P ρ hρ
  refine ⟨d, C, κ₀, hd, hC, hκ₀, ?_⟩
  intro i g hg κ hκ hcap
  let B := nativePositionOrdinaryTrackSeedLabels
  let G := packet7C3SelectedChart P i
  obtain ⟨U, V, hpin, hread, hmassT, hmassP, hlim⟩ := H i g hg κ hκ hcap
  have hpinCanonical : V 0 = nativeCenteredZeroMeasure (nativeStepRatio G g 0)
      (g / ((packet7C3Parameters G).discriminant : ℂ)) (selectedOrdinaryUVOrders P i)
      (fun ω : ℤˣ =>
        (volume.withDensityᵥ (shellInverseFourierInterpolation
          (fun q => ((Real.sqrt ((packet7InitialRadius G / 2)^3 *
            (packet7C3Parameters G).sqrtDisc) : ℂ)⁻¹)^2 *
            ((packet7InitialRadius G / 2 : ℝ) : ℂ)^3 *
            nativeCenteredKineticSymbol (packet7C3Parameters G) 2 0
              (nativeStepRatio G g 0) ω q))).map nativeCenteredKineticPositions) := by
    simpa only [selectedOrdinaryUVOrders] using hpin.1
  have hpinExplicit := hpinCanonical
  change V 0 = nativeCenteredZeroMeasure
    (nativeStepRatio (packet7C3SelectedChart P i) g 0)
    (g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant : ℂ))
    (selectedOrdinaryUVOrders P i)
    (fun ω : ℤˣ =>
      (volume.withDensityᵥ (shellInverseFourierInterpolation
        (fun q => ((Real.sqrt ((packet7InitialRadius (packet7C3SelectedChart P i) / 2)^3 *
          (packet7C3Parameters (packet7C3SelectedChart P i)).sqrtDisc) : ℂ)⁻¹)^2 *
          ((packet7InitialRadius (packet7C3SelectedChart P i) / 2 : ℝ) : ℂ)^3 *
          nativeCenteredKineticSymbol (packet7C3Parameters (packet7C3SelectedChart P i)) 2 0
            (nativeStepRatio (packet7C3SelectedChart P i) g 0) ω q))).map
        nativeCenteredKineticPositions) at hpinExplicit
  exact ⟨U, V, ⟨hread, hmassT, hmassP, hlim⟩,
    (ordinaryUVDepthOneRead_iff_retainedSymbols P i g V hpinExplicit)⟩

/-- A common radius below the selected first-input witness inherits its
depth-one coefficient lift, with the same coupling and prefix guards. -/
theorem packet7W4_nativeCoefficientLift_of_selectedRadius
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b)
    (R₀ : ℝ)
    (hInput : ∀ g ε, 0 < ε → Packet7C3NativeCoefficientLiftAt.{0}
      (packet7C3SelectedChart P i) R₀ ε g 1)
    (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (hRadius : R ≤ R₀) :
    ∀ g : ℂ, Packet7C3NativeCoefficientLiftAt.{0}
      (packet7C3SelectedChart P i) R ε g 1 := by
  intro g
  refine ⟨hR, hε, ?_⟩
  intro hg hPrefix
  have hAt := hInput g ε hε
  change 0 < R₀ ∧ 0 < ε ∧ _ at hAt
  exact hAt.2.2 (Metric.ball_subset_ball hRadius hg) hPrefix

/-- The pinned ordinary UV producer supplies the depth-zero torus and plane
seeds with their receiving, mass, and comparison clauses. -/
theorem packet7W4_selectedOrdinarySeedData_of_uv
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ d C κ₀ : ℝ, 0 < d ∧ 0 < C ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ seedT : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2,
          ∃ seedP : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2,
            Packet7W1SelectedOrdinarySeedData P i κ ρ C g seedT seedP := by
  obtain ⟨d, C, κ₀, hd, hC, hκ₀, hSeed⟩ :=
    selectedPositionOrdinaryTrackSeed_of_uv P ρ hρ
  refine ⟨d, C, κ₀, hd, hC, hκ₀, ?_⟩
  intro i g hg κ hκ hκ₀
  obtain ⟨U, V, hRows, hTorusMass, hPlaneMass, hCompare⟩ :=
    hSeed i g hg κ hκ hκ₀
  refine ⟨U, V, ?_⟩
  unfold Packet7W1SelectedOrdinarySeedData
  exact ⟨hRows, hTorusMass, hPlaneMass, hCompare⟩

/-- The selected chart's Gevrey shell estimates give calculus constants
before the coupling and the actual initial source shell bound. -/
theorem packet7W4_selectedSourceShellBounds_of_smallRatios
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) :
    ∃ κ c₁ cΓ : ℝ, 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ g : ℂ,
        ‖packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0‖ ≤ 1 / 96 →
        SourceRGShellBounds (packet7C3SelectedChart P i) 0 κ c₁ cΓ
          (criticalComplexShells (packet7C3SelectedChart P i)
            (packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g) true 0) := by
  let G := packet7C3SelectedChart P i
  let M := 1 + ‖G.A.toContinuousLinearMap‖
  let I := 1 + ‖G.A.symm.toContinuousLinearMap‖
  let S := 1 + G.shell.dStar.val
  have hM : 0 < M := by dsimp [M]; positivity
  have hI : 0 < I := by dsimp [I]; positivity
  have hS : 0 < S := by dsimp [S]; linarith [G.shell.dStar.property]
  have hmap : ∀ _ : Unit, ‖G.A.toContinuousLinearMap‖ ≤ M := by
    intro _; dsimp [M]; linarith [norm_nonneg G.A.toContinuousLinearMap]
  have hinv : ∀ _ : Unit, ‖G.A.symm.toContinuousLinearMap‖ ≤ I := by
    intro _; dsimp [I]; linarith [norm_nonneg G.A.symm.toContinuousLinearMap]
  have hscale : ∀ _ : Unit, G.shell.dStar.val ≤ S := by
    intro _; dsimp [S]; linarith [G.shell.dStar.property]
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, hBounds⟩ :=
    coefficientRgComplexReferenceShellBounds_uniform_of_chart
      (fun _ : Unit => G) G.shell.chi G.shell.chi_gevreyTwo
      (fun _ => rfl) M I S hM hI hS hmap hinv hscale
  refine ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, ?_⟩
  intro g hRatio
  simpa [G] using hBounds () (packet7C3SelectedNativeRatios G g) 0 hRatio

/-- The selected initial kinetic ratio is at most `1/96` on a smaller
coupling disc, by continuity of the pinned UV restart ratio at zero. -/
theorem packet7W4_selectedInitialRatio_le_on_disc
    (G : AdaptedInfraredCutoffData) :
    ∃ r : ℝ, 0 < r ∧ ∀ g ∈ Metric.ball (0 : ℂ) r,
      ‖packet7C3SelectedNativeRatios G g 0‖ ≤ 1 / 96 := by
  let P := packet7C3Parameters G
  let c := packet7InitialRadius G
  let z (g : ℂ) := P.scalarRatio (limitLocalValues c
    (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g))
  obtain ⟨r₀, hr₀, hz₀, hzAnalytic, _⟩ :=
    packet7C3WardUVRestart_ratio_analytic_small_on_disc G
  have hzero : z 0 = 0 := by simpa [z, P, c] using hz₀
  have hcont : ContinuousAt z 0 :=
    (hzAnalytic 0 (Metric.mem_ball_self hr₀)).continuousAt
  have hball : Metric.ball (0 : ℂ) (1 / 96 : ℝ) ∈ 𝓝 (z 0) := by
    rw [hzero]
    exact Metric.ball_mem_nhds _ (by norm_num)
  obtain ⟨r, hr, hsmall⟩ := Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds hball)
  refine ⟨min r r₀, lt_min hr hr₀, ?_⟩
  intro g hg
  have hsmall' : z g ∈ Metric.ball (0 : ℂ) (1 / 96 : ℝ) :=
    hsmall (Metric.ball_subset_ball (min_le_left _ _) hg)
  have hratio : packet7C3SelectedNativeRatios G g 0 = z g := by
    dsimp [packet7C3SelectedNativeRatios, z, P, c]
    rw [gmt20NativePotential]
  rw [hratio]
  have hnorm : ‖z g‖ < 1 / 96 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hsmall'
  exact hnorm.le

/-- The selected source shell bounds hold throughout one positive coupling
disc, with all calculus constants fixed before the coupling. -/
theorem packet7W4_selectedSourceShellBounds_on_disc
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) :
    ∃ r κ c₁ cΓ : ℝ, 0 < r ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ g ∈ Metric.ball (0 : ℂ) r,
        SourceRGShellBounds (packet7C3SelectedChart P i) 0 κ c₁ cΓ
          (criticalComplexShells (packet7C3SelectedChart P i)
            (packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g) true 0) := by
  let G := packet7C3SelectedChart P i
  obtain ⟨r, hr, hratio⟩ := packet7W4_selectedInitialRatio_le_on_disc G
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, hShell⟩ :=
    packet7W4_selectedSourceShellBounds_of_smallRatios P i
  refine ⟨r, κ, c₁, cΓ, hr, hκ, hc₁, hcΓ, ?_⟩
  intro g hg
  exact hShell g (hratio g hg)

/-- Center the active marked torus contact and the prescribed plane atom
before feeding both outputs back into the W1 recursion. -/
theorem packet7W4_markedCenterRestore_of_shells
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
    (G : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    (hT : 0 < packet7InitialRadius G / 2 * L)
    [hTfact : Fact (0 < packet7InitialRadius G / 2 * L)]
    [hScaleFact : Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius G / 2 * L))]
    (incomingT incomingP : NativePositionWords labels) :
    Packet7W1SelectedMarkedCenterRestore labels G g j L hT incomingT incomingP
      (nativePositionShellRowsT_withContacts labels G g j L incomingT)
      (nativePositionShellRowsP labels nativePositionLocalWordLabels G g j incomingP
        (Fin.cases (nativePositionPrescribedContacts G g 1 (j+1) 0)
          (fun _ β => (packet7C3ComplexOutgoingDensity G g 0 1)⁻¹ *
            nativePositionPrescribedMarkedContacts G g 1 (j+1) β))) := by
  classical
  letI := hTfact
  letI := hScaleFact
  let b₀ := packet7C3ComplexOutgoingDensity G g 0 1
  let β : NativePositionLocalLabel 1 := nativePositionLocalPairColors true
  let ℓ : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 := .contact β
  let centeredContacts : ∀ m, NativePositionLocalLabel m → ℂ :=
    Fin.cases (nativePositionPrescribedContacts G g 1 (j+1) 0) (fun _ _ => 0)
  let fullContacts : ∀ m, NativePositionLocalLabel m → ℂ :=
    Fin.cases (nativePositionPrescribedContacts G g 1 (j+1) 0)
      (fun _ β => b₀⁻¹ * nativePositionPrescribedMarkedContacts G g 1 (j+1) β)
  let x := nativeCalibratedInsertion G g 1 L j
  let centeredT := nativePositionColumnRowsT labels G g 1 j L incomingT x
  let centeredP := nativePositionShellRowsP labels nativePositionLocalWordLabels G g j incomingP centeredContacts
  let outgoingT := nativePositionShellRowsT_withContacts labels G g j L incomingT
  let outgoingP := nativePositionShellRowsP labels nativePositionLocalWordLabels G g j incomingP fullContacts
  let α := nativePositionShellTaylorContacts labels (nativePositionShellGeometryT G g j L)
    (nativePositionTrimGeometryT (packet7InitialRadius G / 2 * L) ((2 : ℝ)^j)⁻¹
      (inv_pos.mpr (pow_pos zero_lt_two _))) (nativeDivisor G g j)
    (nativeDivisor G g (j+1)) incomingT 1 β
  let r := nativeOutgoingProbe G g 1 L (j+1) (nativeReceivingTransfer G g L j x) *
    nativeSourceUnitAtomAmplitude G g (j+1)
  have hcenter (i : NativePositionLocalLabel 1) : centeredContacts 1 i = 0 := by
    change (Fin.cases (motive := fun m => NativePositionLocalLabel m → ℂ)
      (nativePositionPrescribedContacts G g 1 (j+1) 0) (fun _ _ => 0)
      (Fin.succ 0)) i = 0
    rfl
  have hfull (i : NativePositionLocalLabel 1) :
      fullContacts 1 i = b₀⁻¹ * nativePositionPrescribedMarkedContacts G g 1 (j+1) i := by
    change (Fin.cases (motive := fun m => NativePositionLocalLabel m → ℂ)
      (nativePositionPrescribedContacts G g 1 (j+1) 0)
      (fun _ β => b₀⁻¹ * nativePositionPrescribedMarkedContacts G g 1 (j+1) β)
      (Fin.succ 0)) i = _
    rfl
  have hcontact : nativePositionColumnRowsT labels G g 1 j L incomingT x 1 (.contact β) =
      VectorMeasure.dirac 0 (α - nativePositionColumnContactSubtraction G g 1 j L x 1 β) := by
    simpa only [α] using nativePositionColumnRowsT_contact labels G g 1 j L incomingT x β
  have hsub : nativePositionColumnContactSubtraction G g 1 j L x 1 β = r := by
    change (if β = nativePositionLocalPairColors (decide ((1 : ℤˣ) = 1)) then r else 0) = r
    have hdec : decide ((1 : ℤˣ) = 1) = true := by decide
    rw [hdec]
    have hb : β = nativePositionLocalPairColors true := rfl
    rw [if_pos hb]
  have hOut : nativePositionShellRowsT_withContacts labels G g j L incomingT 1 (.contact β) =
      VectorMeasure.dirac 0 α := by
    change VectorMeasure.dirac 0
      (α - nativePositionKineticContacts G g (j+1) 1 β) = VectorMeasure.dirac 0 α
    have hkin : nativePositionKineticContacts G g (j+1) 1 β = 0 := by
      change (Fin.cases (motive := fun m => NativePositionLocalLabel m → ℂ)
        (fun l => _) (fun _ _ => 0) (Fin.succ 0)) β = 0
      rfl
    rw [hkin]
    simp
    rfl
  unfold Packet7W1SelectedMarkedCenterRestore
  dsimp only [b₀, β, ℓ, centeredT, centeredP, outgoingT, outgoingP]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcontact, hsub, hOut]
    apply VectorMeasure.ext
    intro E hE
    rw [VectorMeasure.add_apply]
    by_cases h0 : (0 : (Fin ((nativePositionShellWordLabels labels
        nativePositionLocalWordLabels).degree 1 (.contact (nativePositionLocalPairColors true))) ⊕
          Fin 1 → ℝ × ℝ)) ∈ E
    · simp [VectorMeasure.dirac_apply_of_mem hE h0]
      ring
    · simp [VectorMeasure.dirac_apply_of_notMem h0]
  · change VectorMeasure.dirac 0 (centeredContacts 1 β) +
      VectorMeasure.dirac 0 (b₀⁻¹ * nativePositionPrescribedMarkedContacts G g 1 (j+1) β) =
        VectorMeasure.dirac 0 (fullContacts 1 β)
    rw [hcenter, hfull]
    rw [VectorMeasure.dirac_zero, zero_add]
    rfl
  · intro l hl
    constructor
    · change nativePositionColumnRowsT labels G g 1 j L incomingT x 1 l =
        nativePositionShellRowsT_withContacts labels G g j L incomingT 1 l
      exact nativePositionColumnRowsT_eq_of_ne_active labels G g 1 j L incomingT x l hl
    · cases l with
      | carry i b => rfl
      | wick r p K hK b => rfl
      | contact i =>
        have hi : i ≠ β := by
          intro h
          apply hl
          subst i
          rfl
        have hdec : decide ((1 : ℤˣ) = 1) = true := by decide
        have hactive : i ≠ nativePositionLocalPairColors true := by
          simpa [β] using hi
        have hzero : nativePositionPrescribedMarkedContacts G g 1 (j+1) i = 0 := by
          unfold nativePositionPrescribedMarkedContacts
          rw [hdec, if_neg hactive]
        change VectorMeasure.dirac 0 (centeredContacts 1 i) =
          VectorMeasure.dirac 0 (fullContacts 1 i)
        rw [hcenter i, hfull i, hzero]
        simp [VectorMeasure.dirac_zero]

/- Under the current prefix guard, the actual torus and plane shell outputs
restore the marked center and its prescribed plane atom. -/
theorem packet7W4_markedCenterRestore_of_currentPrefix
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
    (G : AdaptedInfraredCutoffData) (R ε : ℝ) (g : ℂ) (j : ℕ) :
    Prefix G R ε g j →
    ∀ L (hT : 0 < packet7InitialRadius G / 2 * L),
      ∀ [Fact (0 < packet7InitialRadius G / 2 * L)]
        [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius G / 2 * L))],
      ∀ (incomingT incomingP : NativePositionWords labels),
      Packet7W1SelectedMarkedCenterRestore labels G g j L hT incomingT incomingP
        (nativePositionShellRowsT_withContacts labels G g j L incomingT)
        (nativePositionShellRowsP labels nativePositionLocalWordLabels G g j incomingP
          (Fin.cases (nativePositionPrescribedContacts G g 1 (j+1) 0)
            (fun _ β => (packet7C3ComplexOutgoingDensity G g 0 1)⁻¹ *
              nativePositionPrescribedMarkedContacts G g 1 (j+1) β))) := by
  intro _ L hT hPeriod hScaled incomingT incomingP
  exact packet7W4_markedCenterRestore_of_shells labels G g j L hT incomingT incomingP

/-- The shell-zero marked coefficient sum follows from the actual one-step
source and input bounds at the selected coupling. -/
theorem packet7W4_markedSums_zero_of_actualInputBounds
    (G : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint)
    (S : ℂ → ℤˣ → JetKernel G.shell.p) (g : ℂ) (w : ℤˣ)
    (κ ρ c₁ cΓ x₀ m₀ : ℝ)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) +
      4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hlambda : 0 ≤ c₁ / cΓ)
    (hShell : SourceRGShellBounds G 0 κ c₁ cΓ
      (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true 0))
    (hV : (∑' _ : Unit, (bulk G ν g 0).normAt κ ρ (infraredScale G.shell 0)) ≤
      ENNReal.ofReal x₀)
    (hM : (∑' _ : Unit,
      ((markedFlow G ν S g w 0).normalize (nativeDivisor G g 0)).normAt
        κ ρ (infraredScale G.shell 0)) ≤ ENNReal.ofReal m₀)
    (hx₀ : 0 ≤ x₀) (hm₀ : 0 ≤ m₀) (hsmall : (c₁ / cΓ) * x₀ ≤ 1) :
    MarkedSums G ν S g w 0 := by
  apply markedSums_of_selectedSourceShellBounds_and_actualInputMasses
    G ν S g w 0 κ ρ c₁ cΓ hreserve hκ hρ
    (fun _ => x₀) (fun _ => m₀) ?_ hlambda ?_ ?_ ?_ ?_
  · intro k hk
    have hk0 : k = 0 := by omega
    subst k
    exact ⟨hx₀, hm₀⟩
  · intro k hk
    have hk0 : k = 0 := by omega
    subst k
    exact hShell
  · intro k hk
    have hk0 : k = 0 := by omega
    subst k
    exact hV
  · intro k hk
    have hk0 : k = 0 := by omega
    subst k
    exact hM
  · intro k hk
    have hk0 : k = 0 := by omega
    subst k
    exact hsmall

end TiltedIsing.Impl.Reference.Packet7R1
