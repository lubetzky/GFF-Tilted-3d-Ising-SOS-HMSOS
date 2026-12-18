-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingOnSlopesDiagCount
public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3FirstStepMember
public import TiltedIsing.Impl.Transfer.LastModeF54SampledPhysicalFrameC3

/-! # Moving witness statements for the C.3 cutoff -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open Packet3
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach

noncomputable section

/-- The diagonal moving witness bundle with its fast family on the C.3 chart. -/
@[expose] def Packet6MovingCardsAtWitnessOnSlopesDiagC3 (F : Family) (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (K : Set NormalizedLiquidWeight) : Prop :=
  ∃ (c : ℝ) (hc : 0 < c), ∀ cap : ℝ, 0 < cap →
    ∃ (d : ℝ) (hd : 0 < d), d ≤ cap ∧
      ∃ (s₀ : {s : ℝ // 0 < s}) (fast : K → DressedDispersionSourceFastFamily)
        (z : ℝ → F.K → (w : K) → DressedSourceParameter (fast w).s₀.val (fast w).bStar)
        (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ)),
        (∀ w, (fast w).source.chart = (kasteleynDressedDispersionSourceDataC3 w.val.toLiquidHoneycombWeights).chart) ∧
        (∀ w, (fast w).s₀ = s₀) ∧
        (∀ w, firstStepFamilyMovingSupportConstant (fast w).source * s₀.val ≤ d) ∧
        (∀ (β : ℝ) (ξ : ℝ × ℝ) (hξ : ξ ∈ F.K) (w : K),
          Dsp β ξ w.val.toLiquidHoneycombWeights =
            rgDressedFourierDispersion (sourceFastSetup (fast w) (z β ⟨ξ, hξ⟩ w))) ∧
        let cut (w : K) :=
          generalFamilyPressureCutoff c d hc hd w.val.toLiquidHoneycombWeights
        Packet6CanonicalNormalizationLowerBoundPremiseOnDiagonal F K Dsp Δ ∧
          ∃ a C rate : ℝ, 0 < a ∧ 0 < C ∧ 0 < rate ∧
            Packet6OneInsertionMovingRgBoundPremiseOnSlopes F K fast cut z Δ a c ∧
            ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
              ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
                ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ D.parameterRange) (w : K)
                  (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
                  GeneralFamilyMovingWitnessAt F m β hβ ξ hξ T hT
                    w.val.toLiquidHoneycombWeights (cut w) (fast w) a c C rate

/-- The signed ultraviolet seed and causal sampled flow on the C.3 chart. -/
@[expose] def Packet6MovingMarkedSeedOnC3
    (sl : ℝ → RGAdmissible (ℝ × ℝ)) (H : ℝ)
    (W : Set NormalizedLiquidWeight)
    (F : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (cut : W → TorusFirstStepCutoff) (B : LastModeSampledFrameCalculus H)
    (MP : CoefficientRgMatchedFlowParameters) (uvRate amplitude Cuv : ℝ)
    (Ready : ∀ (β : ℝ), β ∈ (sl β).betaRange → ∀ ξ : ℝ × ℝ, ξ ∈ (sl β).parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop) : Prop :=
  ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (sl β).betaRange), ∃ N : ℕ,
      ∀ ξ (hξ : ξ ∈ (sl β).parameterRange) (w : W) (M : LastModeSampledNormalizationMember (F w)),
      Ready β hβ ξ hξ w M →
      let D := M.chart
      let P := (F w).physicalSetup M.param
      D.shell.dStar.val = s.val ∧ D.shell.chi = TiltedIsing.Impl.Reference.GMT17NativeShell.unitProfile ∧
      adaptedInfraredCutoff D 0 = physicalDispersionAdaptedCutoff P ∧
      (cut w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
      P.mu = kasteleynSymbol (cut w).cutoff.weights ∧
      (∀ k, physicalDispersionCutoff P k ≠ 0 →
        firstStepFamilyPeriodicExternal (cut w).cutoff.weights (cut w).profile.toFun
          (2 * (cut w).cutoff.d.val) k = 1) ∧
      M.interaction.PhysicalReal ∧
      (∃ RQI : RenormalizedQuasiparticleInteraction,
        RQI.fermiPoint = D.shell.p ∧
        (∀ q, momentumNorm (D.A q) ≤ 2 * infraredScale D.shell 0 → momentumNorm q ≤ RQI.radius) ∧
        RQI.radius ≤ jetEnlargedSamplingRadius D 0) ∧
      LastModeSampledTunedHistory M MP β ∧
      ∀ T (hT : T ∈ (sl β).tori), N ≤ T.scale → ∀ y, IsUnitTwist y →
        ∀ S : LastModeMovingCoordinates T y,
          (⟨S.family, S.member⟩ : Σ G : DressedDispersionSourceFastFamily,
            DressedSourceParameter G.s₀.val G.bStar) = ⟨(F w).toFast, M.param⟩ →
          LastModeSampledUltravioletReadout hT β ξ S (cut w) M MP B.flow B.vacuum uvRate amplitude Cuv

/-- The witness and stopped partition bounds at one selected member of a
prescribed weight, with the same dispersion and scalar in both readouts. -/
local instance packet6WitnessMovingC3CardsOrder : LinearOrder FieldOccurrence := inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

@[expose] def Packet6SelectedMemberPilotC3 (F : Family) (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (W : CoefficientRgCompactLiquidWeightSet) (i : W.weights) : Prop :=
  let w := pressureWeightCoordinates i.val
  let H := max 1 F.D.shapeConstant
  let sites : ℕ ≃ HexCoord := (Denumerable.eqv (ℤ × ℤ)).symm
  ∃ (c : {x : ℝ // 0 < x}) (B : LastModeSampledFrameCalculus H), ∀ cap > (0 : ℝ),
    ∃ (support : ℝ) (s : {x : ℝ // 0 < x}) (b : ℝ) (P : C3FirstStepMember W support s b)
      (MP : CoefficientRgMatchedFlowParameters), 0 < support ∧ P.d ≤ cap ∧ s.val ≤ 1 ∧
      MP.s₀ = s ∧ MP.bStar = b ∧ MP.c = c ∧
      let E : DressedDispersionSourceExactZeroFamily :=
        ⟨P.source i, s, b, P.hb, P.exactZeroScale i, P.exactZeroRadius i⟩
      let cut := generalFamilyPressureCutoff c.val P.d c.property P.d_pos i.val
      cut.cutoff.d.val = P.d ∧ B.SupportsC3 (fun _ : ({w} : Set _) => E) s ∧
      ∃ a C rate cl cu Cr Cu : ℝ, 0 < a ∧ 0 < C ∧ 0 < rate ∧ 0 < cl ∧ 0 < cu ∧
        B.flow.κ * Real.sqrt s.val ≤ a ∧ 2 * (B.flow.ρ * Real.sqrt s.val) ≤ c.val ∧
        ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ, ∀ (ξ : F.K) (hξ : ξ.val ∈ D.parameterRange),
        ∃ M : LastModeSampledNormalizationMember E, M.chart = P.O i M.param ∧
          LastModeRealizedSampledMemberAtC3 hβ hξ (P.K i) MP s.val sites M ∧
          LastModeSampledStoppedReadoutWithFrameAt hβ hξ w M N B.lo B.flow
            (coefficientRgMovingScale MP.Cd MP.cd β) Cr Cu ∧
          let z := M.param
          let Dk := rgDressedFourierDispersion (sourceFastSetup E.toFast z)
          let Δ := lastMode_sampledBulkScalar M.chart M.interaction M.history
            B.flow.ρ B.flow.cΓ M.ultravioletScalar
          ∀ T (hT : T ∈ D.tori), N ≤ T.scale →
            (∀ y, IsUnitTwist y → ∀ x (l : ℕ) (hl : 1 ≤ l),
              ∃ Q : WitnessMovingRetainedAlgebra T y E.toFast z,
                HasBalancedMovingInsertionRepresentative cut y E.toFast z a c.val x Q
                  (C * Real.exp (-rate * max (l : ℝ) (D.fatSize β))) ∧
                witnessMovingUnnormalizedInsertion D β ξ.val T hT i.val y E.toFast z Q =
                  witnessInsertionBerezin D (m.slice β) β hβ ξ.val hξ T hT x l hl i.val y) ∧
            ((∃ n t u : ℕ+, rgPeriodLattice T.basis = diagonalLattice n t u) →
              let Z := ∑' p : RGTorusPerfectEdgeMatching T,
                interactingWitnessCanonicalWeight (D.torusCoefficient β ξ.val T hT) i.val p
              let bulk := rgDeletedDeterminantNormalization T Dk Δ
              cl * bulk ≤ Z ∧ Z ≤ cu * bulk)

/-- Apply the diagonal witness count to the C.3 moving statements. -/
theorem packet6_canonicalWitnessCount_of_movingCardsAtWitnessOnSlopesDiagC3
    (F : Family) (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (K : Set NormalizedLiquidWeight) (hparity : HoneycombTorusParitySignInput)
    (hCards : Packet6MovingCardsAtWitnessOnSlopesDiagC3 F m K) :
    Packet6CanonicalWitnessCountOnSlopes F m K := by
  obtain ⟨c, hc, hdata⟩ := hCards
  obtain ⟨cap, hcap⟩ : ∃ cap : ℝ, 0 < cap := ⟨1, one_pos⟩
  obtain ⟨d, hd, -, s₀, fast, z, Dsp, Δ, -, -, -, hDsp, hNorm, a, C, rate, -, hC,
    hrate, hOne, hWit⟩ := hdata cap hcap
  exact packet6_canonicalWitnessCount_of_movingWitness_oneInsertion_normalizationOnDiag
    F m K c d hc hd fast z Dsp Δ hDsp a C rate hC hrate hparity hWit hOne hNorm

end

end TiltedIsing.Impl.RG.Weak51
