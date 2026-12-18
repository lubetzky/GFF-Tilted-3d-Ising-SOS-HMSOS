-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessCards
public import TiltedIsing.Impl.RG.WitnessCardsC3
public import TiltedIsing.Impl.Transfer.HmsosWitnessTailFromSector
public import TiltedIsing.Impl.RG.JointConvergenceCards
public import TiltedIsing.Impl.RG.WitnessP1Adapter
import TiltedIsing.Impl.RG.HeightCurrentGaussianLimit
import TiltedIsing.Impl.RG.CoefficientRgWeakEventMass
import Mathlib.Tactic

/-! # Assemblies over the selected slopes `F.K` -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach

noncomputable section

noncomputable local instance packet6P1AlgebraTopologicalRingOnSlopes (n : ℕ) :
    IsTopologicalRing (Grassmann.Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Grassmann.Algebra n) inferInstance

noncomputable local instance packet6P1AlgebraFiniteOnSlopes (n : ℕ) :
    FiniteDimensional ℂ (Grassmann.Algebra n) :=
  TiltedIsing.Impl.RG.FirstSourceGaussianBanach.externalFinite n

noncomputable local instance packet6P1AlgebraNormedRingOnSlopes (n : ℕ) :
    NormedRing (Grassmann.Algebra n) :=
  TiltedIsing.Impl.RG.FirstSourceGaussianBanach.externalRing n

noncomputable local instance packet6P1AlgebraNormedAlgebraOnSlopes (n : ℕ) :
    NormedAlgebra ℂ (Grassmann.Algebra n) :=
  TiltedIsing.Impl.RG.FirstSourceGaussianBanach.externalAlgebra n

noncomputable local instance packet6P1AlgebraNormedSpaceOnSlopes (n : ℕ) :
    NormedSpace ℂ (Grassmann.Algebra n) :=
  NormedAlgebra.toNormedSpace (𝕜 := ℂ) (𝕜' := Grassmann.Algebra n)

noncomputable local instance packet6P1AlgebraBoundedSMulOnSlopes (n : ℕ) :
    IsBoundedSMul ℂ (Grassmann.Algebra n) :=
  NormedSpace.toIsBoundedSMul

noncomputable local instance packet6P1AlgebraContinuousSMulOnSlopes (n : ℕ) :
    ContinuousSMul ℂ (Grassmann.Algebra n) :=
  IsBoundedSMul.continuousSMul

noncomputable local instance packet6P1BerezinOperatorNormOnSlopes :
    Norm (Grassmann.Algebra 2 →L[ℂ] ℂ) :=
  ContinuousLinearMap.hasOpNorm

/-- Family-uniform form of the `OneInsertionRgBound` statement
(`WitnessFirstIntegrationNorm.lean`), for the cutoff selected.
The positive constants and norm parameters are fixed before temperature;
the eventual estimate is uniform over the moving slices of `F`. -/
def Packet6OneInsertionRgBoundPremiseOnSlopes (F : Family) (K : Set NormalizedLiquidWeight)
    (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ))
    (cutOf : RgCutoffFamily (ℝ × ℝ)) (a c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
    let D := F.D.slice β
    ∀ _hβ : β ∈ D.betaRange, ∃ N : ℕ,
      ∀ (ξ : ℝ × ℝ), ξ ∈ F.K →
        ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ (T.scale : ℕ) →
          ∀ w ∈ K, ∀ y : Fin 3 → ℂ, IsUnitTwist y →
            ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (q : ℝ)
              (Q : Algebra (Fintype.card (TorusFirstTreesSlowModeIndex T
                (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y))),
              HasBalancedSingleInsertionRepresentative
                (cutOf β ξ T w.toLiquidHoneycombWeights y) y a c x Q q →
              ‖firstIntegratedInsertionBerezin D β ξ T hT
                  (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y Q‖ ≤
                C * q * rgDeletedDeterminantNormalization T
                  (Dsp β ξ w.toLiquidHoneycombWeights) (Δ β ξ w.toLiquidHoneycombWeights)

/-- The `OneInsertionRgBound` statement for every positive spatial
norm parameter, with the scale `c` and cutoff family fixed once. Each bound
constant is chosen before temperature and is uniform over the family slices. -/
def Packet6OneInsertionRgPremiseOnSlopes (F : Family) (K : Set NormalizedLiquidWeight)
    (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ))
    (cutOf : RgCutoffFamily (ℝ × ℝ)) (c : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → Packet6OneInsertionRgBoundPremiseOnSlopes F K Dsp Δ cutOf a c

/-- Uniform named hinputs for every positive spatial exponent `a`; constants
may depend on `a`, but precede temperature, parameter, torus, weight, twist,
anchor, and insertion. -/
def Packet6WitnessP1ActualInputsForEveryPositiveAOnSlopes
    (F : Family) (K : Set NormalizedLiquidWeight)
    (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ))
    (cutOf : RgCutoffFamily (ℝ × ℝ)) (c : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a →
    ∃ (ρ M Cdet Cmark Cflow κ : ℝ),
      0 < Cdet ∧ 0 ≤ Cmark ∧ 0 ≤ κ ∧
      ∀ᶠ β : ℝ in atTop,
        let D := F.D.slice β
        ∀ _hβ : β ∈ D.betaRange, ∃ N : ℕ,
          ∀ (ξ : ℝ × ℝ), ξ ∈ F.K →
            ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ (T.scale : ℕ) →
              ∀ w ∈ K, ∀ (y : Fin 3 → ℂ), IsUnitTwist y →
                ∃ data : WitnessLastModeZeroSource T y
                  (Dsp β ξ w.toLiquidHoneycombWeights)
                  (Δ β ξ w.toLiquidHoneycombWeights)
                  (firstIntegratedInsertionBerezin D β ξ T hT
                    (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y 1) ρ,
                ∃ (A : ℕ → ℂ →L[ℂ] ℂ) (η : ℝ),
                  Packet6WitnessP1ActualInputCards ℂ D Dsp Δ cutOf a c ρ M Cdet
                    Cmark Cflow κ β ξ T hT w y data A η

/-- Adapter from the named input statements to the exact family statement. This
keeps the `∀ a > 0` quantifier and selects the cutoff family fixed by the
 first-integration statement. -/
theorem packet6_witnessP1_of_actualInputCardsOnSlopes
    (F : Family) (K : Set NormalizedLiquidWeight)
    (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ))
    (c dcap : ℝ) (hc : 0 < c) (hdcap : 0 < dcap)
    (hinputs : Packet6WitnessP1ActualInputsForEveryPositiveAOnSlopes F K Dsp Δ
      (witnessFirstStepQuantitativeCutoffFamily c dcap hc hdcap) c) :
    Packet6OneInsertionRgPremiseOnSlopes F K Dsp Δ
      (witnessFirstStepQuantitativeCutoffFamily c dcap hc hdcap) c := by
  intro a ha
  obtain ⟨ρ, M, Cdet, Cmark, Cflow, κ, hCdet, hCmark, hκ, hactual⟩ := hinputs a ha
  let B := Cdet * Real.exp ρ * ‖(berezin 2).toContinuousLinearMap‖ *
    Real.exp M * ((1 + witnessLastModeBasisMass) * Cmark)
  have hB : 0 ≤ B := by
    have hmass : 0 ≤ witnessLastModeBasisMass :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hberezin : 0 ≤ ‖(berezin 2).toContinuousLinearMap‖ :=
      ContinuousLinearMap.opNorm_nonneg _
    have hfactor : 0 ≤ (1 + witnessLastModeBasisMass) * Cmark :=
      mul_nonneg (by linarith) hCmark
    dsimp only [B]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg hCdet.le (Real.exp_nonneg _)) hberezin)
        (Real.exp_nonneg _)) hfactor
  refine ⟨B + 1, by positivity, ?_⟩
  filter_upwards [hactual] with β hβ
  intro D hβmem
  obtain ⟨N, hN⟩ := hβ hβmem
  refine ⟨N, ?_⟩
  intro ξ hx T hT hNT w hw y hy x q Q hQ
  obtain ⟨data, A, η, inputs⟩ := hN ξ hx T hT hNT w hw y hy
  obtain ⟨Γ, force, scalar, hFlow⟩ := inputs.endpointFlow x q Q hQ
  have hq : 0 ≤ q := by
    obtain ⟨d, out, k, _, _, hn⟩ := hQ
    have hnonneg : 0 ≤ singleInsertionNorm out a c x k := by
      unfold singleInsertionNorm
      positivity
    exact hnonneg.trans hn
  have hbound := oneInsertionCoefficient_le_of_endpointFlow_and_torusLastMode
    data A Γ force scalar η Cflow q κ Cmark Cdet M hq hκ hCmark hCdet
    inputs.action inputs.determinant hFlow (fun _ => inputs.lastMode x q Q hQ)
  have hM := (rgDeletedDeterminantNormalization_pos T
    (Dsp β ξ w.toLiquidHoneycombWeights) (Δ β ξ w.toLiquidHoneycombWeights)).le
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) hq) hM)

/-- Canonical expected witness-count decay on the diagonal tori used by
`WitnessTail`, for slopes in `F.K`. Constants precede temperature; the
estimate is uniform over the selected slopes, eligible diagonal tori,
compact-set weights, roots and sizes. -/
def Packet6CanonicalWitnessCountOnSlopes (F : Family) (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (K : Set NormalizedLiquidWeight) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
    ∀ _hβ : β ∈ (F.D.slice β).betaRange, ∃ N : ℕ,
      ∀ (ξ : ℝ × ℝ), ξ ∈ F.K →
        ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
          ∀ (T : RGTorusShape) (hT : T ∈ (F.D.slice β).tori),
            T.scale = n → rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂ →
              ∀ w ∈ K, ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis))
                (s : ℕ), 1 ≤ s →
                  interactingWitnessCanonicalExpectation
                    ((F.D.slice β).torusCoefficient β ξ T hT)
                    w.toLiquidHoneycombWeights ((m.slice β).marked β ξ T hT)
                    x s ≤ C * Real.exp (-c * max (s : ℝ) ((F.D.slice β).fatSize β))

/-- W-4a. Apply `OneInsertionRgBound` to the balanced spatial representative
provided by W-3′, use the canonical lower bound, then apply the four-character numerator identity and divide by the canonical partition sum.

`hOne` is stated for every positive spatial exponent so it can be applied at
the exponent chosen by the first-integration theorem. Each instance
still has its RG constant fixed before temperature. -/
theorem packet6_canonicalWitnessCount_of_firstIntegration_oneInsertion_normalizationOnSlopes
    (F : Family) (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ))
    (c dcap : ℝ) (hc : 0 < c) (hdcap : 0 < dcap)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (hOne : Packet6OneInsertionRgPremiseOnSlopes F K Dsp Δ
      (witnessFirstStepQuantitativeCutoffFamily (Ξ := ℝ × ℝ) c dcap hc hdcap) c)
    (hNorm : Packet6CanonicalNormalizationLowerBoundPremise F K Dsp Δ) :
    Packet6CanonicalWitnessCountOnSlopes F m K := by
  let cutOf := witnessFirstStepQuantitativeCutoffFamily (Ξ := ℝ × ℝ) c dcap hc hdcap
  obtain ⟨a, Cfirst, c₁, ha, hCfirst, hc₁, hevFirst⟩ :=
    packet6_generalFamilyIndexedMarkedFirstIntegration_of_externalInputs F m K hK
      hparity hexistence c dcap hc hdcap
  obtain ⟨Cone, hCone, hevOne⟩ := hOne a ha
  obtain ⟨c₂, hc₂, hevNorm⟩ := hNorm
  refine ⟨4 * (Cone * Cfirst) / c₂, c₁, by positivity, hc₁, ?_⟩
  filter_upwards [hevFirst, hevOne, hevNorm] with β hFirstβ hOneβ hNormβ
  dsimp only at hFirstβ hOneβ hNormβ
  intro hβ
  obtain ⟨Nfirst, hNfirst⟩ := hFirstβ hβ
  obtain ⟨None, hNone⟩ := hOneβ hβ
  obtain ⟨Nnorm, hNnorm⟩ := hNormβ hβ
  refine ⟨max Nfirst (max None Nnorm), ?_⟩
  intro ξ hx n Θ₁ Θ₂ hn T hT hscale hL w hw x s hs
  have hξ := coefficientRgSlopeMemSlice F.range hx β
  have hscaleAll : max Nfirst (max None Nnorm) ≤ (T.scale : ℕ) := by
    rw [hscale]
    exact hn
  have hNfirstT : Nfirst ≤ (T.scale : ℕ) :=
    (le_max_left _ _).trans hscaleAll
  have hNoneT : None ≤ (T.scale : ℕ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hscaleAll)
  have hNnormT : Nnorm ≤ (T.scale : ℕ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hscaleAll)
  let D := F.D.slice β
  let marked := m.slice β
  have hrec : RgFourCharacterReconstruction T w.toLiquidHoneycombWeights :=
    rgFourCharacterReconstruction_of_diagonal hparity n Θ₁ Θ₂ hL w.toLiquidHoneycombWeights
  obtain ⟨y, coeff, hy, hcoeff, hrec⟩ := hrec
  have hden := hNnorm ξ hξ T hT hNnormT w hw
  have hMpos : 0 < rgDeletedDeterminantNormalization T
      (Dsp β ξ w.toLiquidHoneycombWeights) (Δ β ξ w.toLiquidHoneycombWeights) :=
    rgDeletedDeterminantNormalization_pos T (Dsp β ξ w.toLiquidHoneycombWeights)
      (Δ β ξ w.toLiquidHoneycombWeights)
  have hbound : ∀ (j : Fin 4) (x : QuotientHexVertex (rgPeriodLattice T.basis))
      (s : ℕ) (hs : 1 ≤ s),
      ‖witnessInsertionBerezin D marked β hβ ξ hξ T hT x s hs
          w.toLiquidHoneycombWeights (y j)‖ ≤
        Cone * Cfirst * Real.exp (-c₁ * max (s : ℝ) (D.fatSize β)) *
          rgDeletedDeterminantNormalization T (Dsp β ξ w.toLiquidHoneycombWeights)
            (Δ β ξ w.toLiquidHoneycombWeights) := by
    intro j x' s' hs'
    have hyj := hy j
    let cut := cutOf β ξ T w.toLiquidHoneycombWeights (y j)
    obtain ⟨hwcut, _, _, hsep⟩ := witnessFirstStepQuantitativeCutoffFamily_spec
      c dcap hc hdcap β ξ T w.toLiquidHoneycombWeights (y j)
    let q := Cfirst * Real.exp (-c₁ * max (s' : ℝ) (D.fatSize β))
    let Q := witnessFirstIntegrationQ D marked β hβ ξ hξ T hT x' s' hs' cut.cutoff (y j)
    have hrep : HasBalancedSingleInsertionRepresentative cut (y j) a c x' Q q := by
      obtain ⟨d, hout⟩ := exists_quotientHexVertex_equiv T
      let out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis) := Classical.choice hout
      obtain ⟨hzeroExternal, hnorm⟩ := hNfirst ξ hξ T hT hNfirstT w hw (y j) hyj d out
      have hsep' : 6 * cut.cutoff.d.1 <
          ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖ := by
        change cut.cutoff.weights = w.toLiquidHoneycombWeights at hwcut
        rw [hwcut]
        simpa only [cut, cutOf] using hsep
      have hQeq := witnessFirstIntegrationQ_eq_unitSpatialOutput D marked β hβ ξ hξ T hT
        x' s' hs' cut (y j) c hc.ne' out
        hsep' hzeroExternal
      refine ⟨d, out, witnessUnitSpatialKernel D marked β hβ ξ hξ T hT x' s' hs'
        cut (y j) c out, hQeq.symm, ?_, ?_⟩
      · exact witnessUnitSpatialKernel_colourBalanced D marked β hβ ξ hξ T hT x' s' hs'
          cut (y j) c out
      · simpa [q] using hnorm x' s' hs'
    obtain ⟨d, hout⟩ := exists_quotientHexVertex_equiv T
    let out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis) := Classical.choice hout
    have hzeroExternal := (hNfirst ξ hξ T hT hNfirstT w hw (y j) hyj d out).1
    have hsep' : 6 * cut.cutoff.d.1 <
        ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖ := by
      change cut.cutoff.weights = w.toLiquidHoneycombWeights at hwcut
      rw [hwcut]
      simpa only [cut, cutOf] using hsep
    have hzero : IsUnit (witnessZeroSourceOutput D β ξ T hT cut.cutoff (y j)) := by
      rw [witnessZeroSourceOutput_eq_map D β ξ hT cut (y j) c hc.ne' out hsep']
      exact hzeroExternal.map (ExteriorAlgebra.map (torusFirstStepSpatialOutputToRetained cut
        (y j) (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1) out))
    have hone := hNone ξ hx T hT hNoneT w hw (y j) hyj x' q Q hrep
    have hzeroIdentity := witnessInsertionBerezin_eq_firstIntegratedInsertionBerezin
      D marked β hβ ξ hξ T hT x' s' hs' cut.cutoff (y j) hyj hzero
    rw [hwcut] at hzeroIdentity
    rw [hzeroIdentity]
    simpa [q, mul_assoc, mul_left_comm, mul_comm] using hone
  exact canonicalExpectation_le_of_twistData D marked β hβ ξ hξ T hT
    w.toLiquidHoneycombWeights (Cone * Cfirst) c₁ c₂
    (rgDeletedDeterminantNormalization T (Dsp β ξ w.toLiquidHoneycombWeights)
      (Δ β ξ w.toLiquidHoneycombWeights)) hc₂ hMpos hden y coeff hcoeff hrec hbound x s hs

local instance packet6WitnessTailMatchingFintypeOnSlopes (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

private def packet6NormalizedWeightOnSlopes (w : LiquidHoneycombWeights) : NormalizedLiquidWeight :=
  ⟨(w.a, w.b, w.c), w.a_pos, w.b_pos, w.c_pos, w.a_lt, w.b_lt, w.c_lt, w.max_eq_one⟩

private theorem packet6NormalizedWeight_toLiquidOnSlopes (w : LiquidHoneycombWeights) :
    (packet6NormalizedWeightOnSlopes w).toLiquidHoneycombWeights = w := by
  cases w
  rfl

private theorem packet6NormalizedWeightSet_compactOnSlopes
    (W : CoefficientRgCompactLiquidWeightSet) :
    IsCompact (packet6NormalizedWeightOnSlopes '' W.weights) := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  rw [Set.image_image]
  let coords (z : Fin 3 → ℝ) : ℝ × ℝ × ℝ := (z 0, z 1, z 2)
  have hc : Continuous coords :=
    (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))
  convert W.coordinates_compact.image hc using 1
  rw [Set.image_image]
  rfl

private theorem packet6SlopeDensityMap_continuousOnSlopes
    (F : Family) (hK : CompactPositiveSlopes F.K) :
    Continuous (fun θ : F.K => coefficientRgOpenDensityOfSlopes θ.1.1 θ.1.2
      (hK.2 θ.1 θ.2)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have h₁ : Continuous (fun θ : F.K => θ.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have h₂ : Continuous (fun θ : F.K => θ.1.2) :=
    continuous_snd.comp continuous_subtype_val
  have hd : Continuous (fun θ : F.K => 1 + θ.1.1 + θ.1.2) :=
    (continuous_const.add h₁).add h₂
  have hn (θ : F.K) : 1 + θ.1.1 + θ.1.2 ≠ 0 := by
    have hp := hK.2 θ.1 θ.2
    exact ne_of_gt (by linarith [hp.1, hp.2])
  fin_cases i
  · change Continuous (fun θ : F.K => θ.1.1 / (1 + θ.1.1 + θ.1.2))
    exact h₁.div hd hn
  · change Continuous (fun θ : F.K => θ.1.2 / (1 + θ.1.1 + θ.1.2))
    exact h₂.div hd hn
  · change Continuous (fun θ : F.K => 1 / (1 + θ.1.1 + θ.1.2))
    exact continuous_const.div hd hn

private theorem packet6TuningRate_tendsto_zeroOnSlopes
    (C₀ c₀ C₁ : ℝ) (hc₀ : 0 < c₀) :
    Tendsto (fun β : ℝ => C₁ * coefficientRgMovingScale C₀ c₀ β)
      atTop (𝓝 0) := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).const_mul_atTop hc₀)).const_mul
      (C₁ * C₀)
  simpa [coefficientRgMovingScale, Function.comp_def, neg_mul, mul_assoc, mul_left_comm,
    mul_comm] using h

/-- Conditional assembly statement for the supplied-mark conclusion.
For each compact weight set, the first input packages the separate
one-insertion bound and canonical normalization lower bound. The other
analytic inputs are fixed-zero tuning and central-sector lower bound;
the parity and free-law inputs discharge the theorem.
The standing source inputs `Admissible F` and `F.marks = some m` are fixed
parameters. -/
def Packet6WitnessTailConditionalAssemblyOnSlopes (F : Family)
    (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (_hF : Admissible F) (_hm : F.marks = some m) : Prop :=
  (∀ K : Set NormalizedLiquidWeight, IsCompact K →
    ∃ (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ))
      (c dcap : ℝ) (hc : 0 < c) (hdcap : 0 < dcap),
        Packet6OneInsertionRgPremiseOnSlopes F K Dsp Δ
          (witnessFirstStepQuantitativeCutoffFamily c dcap hc hdcap) c ∧
        Packet6CanonicalNormalizationLowerBoundPremise F K Dsp Δ) →
    Packet6FixedZeroTuningPremise F →
      Packet6InteractingCentralSectorPremise F →
        HoneycombTorusParitySignInput → FreeLiquidLawExistenceInput → WitnessTail F m

/-- Conditional assembly with the C.3 tuning and central-sector
statements. The one-insertion bound is versioned to slopes in `F.K`; the canonical normalization bound retains its existing scope. -/
def Packet6WitnessTailConditionalAssemblyC3OnSlopes (F : Family)
    (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (_hF : Admissible F) (_hm : F.marks = some m) : Prop :=
  (∀ K : Set NormalizedLiquidWeight, IsCompact K →
    ∃ (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ))
      (c dcap : ℝ) (hc : 0 < c) (hdcap : 0 < dcap),
        Packet6OneInsertionRgPremiseOnSlopes F K Dsp Δ
          (witnessFirstStepQuantitativeCutoffFamily c dcap hc hdcap) c ∧
        Packet6CanonicalNormalizationLowerBoundPremise F K Dsp Δ) →
    Packet6FixedZeroTuningPremiseC3 F →
      Packet6InteractingCentralSectorPremiseC3 F →
        HoneycombTorusParitySignInput → FreeLiquidLawExistenceInput → WitnessTail F m

/-- W-4b. The conditioned supplied-mark tail follows from the corrected one-insertion
and canonical normalization statements, the exact family fixed-zero tuning and central-sector statements,
and the honeycomb-parity and free-liquid inputs. -/
theorem packet6_witnessTail_of_correctedCardsOnSlopes
    (F : Family) (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (hF : Admissible F) (_hm : F.marks = some m)
    (hCards : ∀ K : Set NormalizedLiquidWeight, IsCompact K →
      ∃ (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ))
        (c dcap : ℝ) (hc : 0 < c) (hdcap : 0 < dcap),
          Packet6OneInsertionRgPremiseOnSlopes F K Dsp Δ
            (witnessFirstStepQuantitativeCutoffFamily c dcap hc hdcap) c ∧
          Packet6CanonicalNormalizationLowerBoundPremise F K Dsp Δ)
    (hTuning : Packet6FixedZeroTuningPremise F)
    (hCentral : Packet6InteractingCentralSectorPremise F)
    (hparity : HoneycombTorusParitySignInput)
    (hexistence : FreeLiquidLawExistenceInput) : WitnessTail F m := by
  let hSlope := hF.1
  obtain ⟨W, r, hr, hWnear⟩ := coefficientRgCompactLiquidWeightSet_near_slopes F.K hSlope
  let Wnorm : Set NormalizedLiquidWeight := packet6NormalizedWeightOnSlopes '' W.weights
  have hWnorm : IsCompact Wnorm := packet6NormalizedWeightSet_compactOnSlopes W
  obtain ⟨Dsp, Δ, c, dcap, hc, hdcap, hOne, hNorm⟩ := hCards Wnorm hWnorm
  have hcan := packet6_canonicalWitnessCount_of_firstIntegration_oneInsertion_normalizationOnSlopes
    F m Wnorm hWnorm Dsp Δ c dcap hc hdcap hparity hexistence hOne hNorm
  obtain ⟨Ctail, ctail, hCtail, hctail, hevCan⟩ := hcan

  let ρmap := fun θ : F.K => coefficientRgOpenDensityOfSlopes θ.1.1 θ.1.2
    (hSlope.2 θ.1 θ.2)
  have hρmap : Continuous ρmap := packet6SlopeDensityMap_continuousOnSlopes F hSlope
  let Kρ : Set OpenDensitySimplex := Set.range ρmap
  have hKρ : IsCompact Kρ := by
    letI packet6FamilyCompact : CompactSpace F.K := isCompact_iff_compactSpace.mp hSlope.1
    exact isCompact_range hρmap
  obtain ⟨m₀, hm₀, V, hV, hKV, hmargin⟩ :=
    coefficientRgFreeWeightRatios_uniform_of_isCompact Kρ hKρ

  obtain ⟨MP, C₀, c₀, C₁, βTune, hC₀, hc₀, hC₁, hβTune, htune⟩ := hTuning Kρ hKρ
  obtain ⟨cStar, βCentral, hcStar, hβCentral, hcentralAll⟩ :=
    hCentral Kρ hKρ MP C₀ c₀ C₁ hC₀ hc₀ hC₁
  obtain ⟨rE, CE, hrE, hCE, hcentral⟩ := hcentralAll ∅

  let δ := min m₀ (m₀ * (r / 2))
  have hδ : 0 < δ := lt_min hm₀ (mul_pos hm₀ (half_pos hr))
  have hrate := packet6TuningRate_tendsto_zeroOnSlopes C₀ c₀ C₁ hc₀
  have hevLt : ∀ᶠ β : ℝ in atTop,
      C₁ * coefficientRgMovingScale C₀ c₀ β < δ :=
    (tendsto_order.mp hrate).2 δ hδ
  have hevSmall : ∀ᶠ β : ℝ in atTop,
      C₁ * coefficientRgMovingScale C₀ c₀ β ≤ δ :=
    hevLt.mono fun _ h => h.le

  refine ⟨Ctail / cStar, ctail, div_pos hCtail hcStar, hctail, ?_⟩
  filter_upwards [hevCan, eventually_ge_atTop βTune, eventually_ge_atTop βCentral,
    hevSmall] with β hCanβ hβTuneNow hβCentralNow hsmall
  intro hb
  obtain ⟨N, hN⟩ := hCanβ hb
  refine ⟨N, ?_⟩
  intro n a b hn hx hd
  let D := F.D.slice β
  let T := coefficientRgSelectedDiagonalTorus D n a b hd
  let hT := coefficientRgSelectedDiagonalTorus_mem D n a b hd
  let hL := coefficientRgSelectedDiagonalTorus_lattice D n a b hd
  let ξ : ℝ × ℝ := (((a : ℕ) : ℝ) / (n : ℕ), ((b : ℕ) : ℝ) / (n : ℕ))
  let hξ : ξ ∈ D.parameterRange := coefficientRgSlopeMemSlice F.range hx β
  let hξF : ξ ∈ F.D.parameterRange := F.range hx
  let θ : F.K := ⟨ξ, hx⟩
  let ρ : OpenDensitySimplex := ρmap θ
  have hρK : ρ ∈ Kρ := ⟨θ, rfl⟩
  let counts := coefficientRgDiagonalCounts n a b
  have hk := coefficientRgDiagonalSector_nonempty n a b hL
  have hcoords : ∀ i : Fin 3,
      ρ.1 i = (counts i : ℝ) / coefficientRgCanonicalVolume T := by
    intro i
    rw [coefficientRgCanonicalVolume_eq_torusArea T n a b hL]
    change coefficientRgDensity ξ.1 ξ.2 i = _
    exact (coefficientRgDiagonalCount_div_volume n a b i).symm
  obtain ⟨w, P, hTuned⟩ := htune β hβTuneNow hb ξ hξF ρ hρK
  have hzero : (0 : ℝ × ℝ) ∈ momentumSquare := by
    change ((-Real.pi ≤ 0 ∧ 0 ≤ Real.pi) ∧ (-Real.pi ≤ 0 ∧ 0 ≤ Real.pi))
    simp [Real.pi_nonneg]
  have hratioBound : coefficientRgLiquidWeightRatioDistance w ρ ≤ δ := by
    have hpoint := hTuned.2.2 0 (by norm_num) 0 hzero
    have hpoint' : coefficientRgLiquidWeightRatioDistance w ρ ≤
        C₁ * coefficientRgMovingScale C₀ c₀ β :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans hpoint
    exact hpoint'.trans hsmall
  have hmargin := hmargin ρ (hKV hρK)
  have hlogBound : ‖coefficientRgLogLiquidCoordinates w -
      coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ)‖ ≤ r := by
    have hratioSmall : coefficientRgLiquidWeightRatioDistance w ρ ≤ m₀ :=
      hratioBound.trans (min_le_left _ _)
    have hlog := coefficientRgLogLiquidCoordinates_sub_le_of_ratioDistance w ρ hm₀
      hmargin.1 hmargin.2 hratioSmall
    have hdiv : δ / m₀ ≤ r / 2 := by
      apply (div_le_iff₀ hm₀).2
      dsimp [δ]
      simp [mul_assoc, mul_left_comm, mul_comm]
    calc
      ‖coefficientRgLogLiquidCoordinates w -
          coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ)‖ ≤
          2 * (coefficientRgLiquidWeightRatioDistance w ρ / m₀) := hlog
      _ ≤ 2 * (δ / m₀) := by
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hratioBound hm₀.le) (by norm_num)
      _ ≤ r := by linarith
  have hwW : w ∈ W.weights := (hWnear θ) w hlogBound
  let wn := packet6NormalizedWeightOnSlopes w
  have hwn : wn ∈ Wnorm := ⟨w, hwW, rfl⟩
  have hwnLiquid : wn.toLiquidHoneycombWeights = w := packet6NormalizedWeight_toLiquidOnSlopes w
  refine ⟨hk, ?_⟩
  intro z s hs
  have hcanonical := hN ξ hx n a b hn T hT
    (coefficientRgSelectedDiagonalTorus_scale D n a b hd) hL wn hwn z s hs
  rw [hwnLiquid] at hcanonical
  obtain ⟨hne, ν, response, _hLaw, hMass, _hRadius, _hSource⟩ :=
    hcentral β hβCentralNow hb ξ hξF T hT counts hk ρ hρK hcoords w P hTuned
  have hCounts : counts = physicalTorusOrientationCounts n a b := by
    funext i
    fin_cases i <;> rfl
  have hMassPhysical : cStar ≤ coefficientRgPMFEventMass
      (coefficientRgCanonicalLaw D hb hξ T hT w hne)
        (fun M => rgTorusPerfectMatchingOrientationCounts M = physicalTorusOrientationCounts n a b) := by
    simpa only [counts, hCounts] using hMass
  have hMassEq := hmsosWitnessCanonicalEventMass_eq_sectorMass D hb hξ T hT w hne
    (physicalTorusOrientationCounts n a b)
  have hsectorMass : cStar ≤ interactingWitnessCanonicalSectorMass
      (D.torusCoefficient β ξ T hT) w (physicalTorusOrientationCounts n a b) := by
    rw [← hMassEq]
    exact hMassPhysical
  have hFpos : ∀ M : RGTorusPerfectEdgeMatching T,
      0 < rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) M.1 :=
    fun M => D.torusWeight_positive β hb ξ hξ T hT M
  let marked := m.slice β
  have hle : ∀ M : RGTorusPerfectEdgeMatching T,
      interactingWitnessIndicator
          (interactingWitnessEvent (marked.marked β ξ T hT) z s M.1) ≤
        interactingWitnessCount (marked.marked β ξ T hT) z s M.1 := by
    intro M
    exact interactingWitness_event_le_count_of_envelopeBounds D marked
      w β hb ξ hξ T hT (D.fatSize β)
      (marked.marked_size β hb ξ hξ T hT) z s hs M.1
  have hsector := interactingWitnessSectorProbability_le_of_sectorMass
    (D.torusCoefficient β ξ T hT) hFpos w (physicalTorusOrientationCounts n a b)
    (marked.marked β ξ T hT) z s hle cStar hcStar hsectorMass
  have hsectorCanonical : interactingWitnessSectorProbability
      (D.torusCoefficient β ξ T hT) counts (marked.marked β ξ T hT) z s ≤
        interactingWitnessCanonicalExpectation (D.torusCoefficient β ξ T hT) w
          (marked.marked β ξ T hT) z s / cStar := by
    simpa only [hCounts] using hsector
  have hpmf := coefficientRgSectorEventMass_eq_witnessProbability_of_envelopeBounds
    D hb hξ T hT counts hk marked z s
  calc
    coefficientRgPMFEventMass (coefficientRgSectorLaw D hb hξ T hT
      counts hk)
        (fun M => coefficientRgEnvelopeMarkedTailEvent marked hb hξ T hT z s M) =
      interactingWitnessSectorProbability (D.torusCoefficient β ξ T hT)
        counts (marked.marked β ξ T hT) z s := by
          exact hpmf
    _ ≤ interactingWitnessCanonicalExpectation (D.torusCoefficient β ξ T hT) w
        (marked.marked β ξ T hT) z s / cStar := hsectorCanonical
    _ ≤ (Ctail * Real.exp (-ctail * max (s : ℝ) (D.fatSize β))) / cStar :=
          div_le_div_of_nonneg_right hcanonical hcStar.le
    _ = Ctail / cStar * Real.exp (-ctail * max (s : ℝ) (D.fatSize β)) := by ring

/-- W-4b. The conditioned supplied-mark tail follows from the corrected one-insertion
and canonical normalization statements, the exact family fixed-zero tuning and central-sector statements,
and the honeycomb-parity and free-liquid inputs. -/
theorem packet6_witnessTail_of_correctedCardsC3OnSlopes
    (F : Family) (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (hF : Admissible F) (_hm : F.marks = some m)
    (hCards : ∀ K : Set NormalizedLiquidWeight, IsCompact K →
      ∃ (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ))
        (c dcap : ℝ) (hc : 0 < c) (hdcap : 0 < dcap),
          Packet6OneInsertionRgPremiseOnSlopes F K Dsp Δ
            (witnessFirstStepQuantitativeCutoffFamily c dcap hc hdcap) c ∧
          Packet6CanonicalNormalizationLowerBoundPremise F K Dsp Δ)
    (hTuning : Packet6FixedZeroTuningPremiseC3 F)
    (hCentral : Packet6InteractingCentralSectorPremiseC3 F)
    (hparity : HoneycombTorusParitySignInput)
    (hexistence : FreeLiquidLawExistenceInput) : WitnessTail F m := by
  let hSlope := hF.1
  obtain ⟨W, r, hr, hWnear⟩ := coefficientRgCompactLiquidWeightSet_near_slopes F.K hSlope
  let Wnorm : Set NormalizedLiquidWeight := packet6NormalizedWeightOnSlopes '' W.weights
  have hWnorm : IsCompact Wnorm := packet6NormalizedWeightSet_compactOnSlopes W
  obtain ⟨Dsp, Δ, c, dcap, hc, hdcap, hOne, hNorm⟩ := hCards Wnorm hWnorm
  have hcan := packet6_canonicalWitnessCount_of_firstIntegration_oneInsertion_normalizationOnSlopes
    F m Wnorm hWnorm Dsp Δ c dcap hc hdcap hparity hexistence hOne hNorm
  obtain ⟨Ctail, ctail, hCtail, hctail, hevCan⟩ := hcan

  let ρmap := fun θ : F.K => coefficientRgOpenDensityOfSlopes θ.1.1 θ.1.2
    (hSlope.2 θ.1 θ.2)
  have hρmap : Continuous ρmap := packet6SlopeDensityMap_continuousOnSlopes F hSlope
  let Kρ : Set OpenDensitySimplex := Set.range ρmap
  have hKρ : IsCompact Kρ := by
    letI packet6FamilyCompact : CompactSpace F.K := isCompact_iff_compactSpace.mp hSlope.1
    exact isCompact_range hρmap
  obtain ⟨m₀, hm₀, V, hV, hKV, hmargin⟩ :=
    coefficientRgFreeWeightRatios_uniform_of_isCompact Kρ hKρ

  obtain ⟨MP, C₀, c₀, C₁, βTune, hC₀, hc₀, hC₁, hβTune, htune⟩ := hTuning Kρ hKρ
  obtain ⟨cStar, βCentral, hcStar, hβCentral, hcentralAll⟩ :=
    hCentral Kρ hKρ MP C₀ c₀ C₁ hC₀ hc₀ hC₁
  obtain ⟨rE, CE, hrE, hCE, hcentral⟩ := hcentralAll ∅

  let δ := min m₀ (m₀ * (r / 2))
  have hδ : 0 < δ := lt_min hm₀ (mul_pos hm₀ (half_pos hr))
  have hrate := packet6TuningRate_tendsto_zeroOnSlopes C₀ c₀ C₁ hc₀
  have hevLt : ∀ᶠ β : ℝ in atTop,
      C₁ * coefficientRgMovingScale C₀ c₀ β < δ :=
    (tendsto_order.mp hrate).2 δ hδ
  have hevSmall : ∀ᶠ β : ℝ in atTop,
      C₁ * coefficientRgMovingScale C₀ c₀ β ≤ δ :=
    hevLt.mono fun _ h => h.le

  refine ⟨Ctail / cStar, ctail, div_pos hCtail hcStar, hctail, ?_⟩
  filter_upwards [hevCan, eventually_ge_atTop βTune, eventually_ge_atTop βCentral,
    hevSmall] with β hCanβ hβTuneNow hβCentralNow hsmall
  intro hb
  obtain ⟨Ncan, hCanAt⟩ := hCanβ hb
  obtain ⟨N₀, hcentralβ⟩ := hcentral β hβCentralNow hb
  refine ⟨max Ncan N₀, ?_⟩
  intro n a b hn hx hd
  let D := F.D.slice β
  let T := coefficientRgSelectedDiagonalTorus D n a b hd
  let hT := coefficientRgSelectedDiagonalTorus_mem D n a b hd
  let hL := coefficientRgSelectedDiagonalTorus_lattice D n a b hd
  let ξ : ℝ × ℝ := (((a : ℕ) : ℝ) / (n : ℕ), ((b : ℕ) : ℝ) / (n : ℕ))
  let hξF : ξ ∈ F.D.parameterRange := F.range hx
  let hξ : ξ ∈ D.parameterRange := coefficientRgMemSliceParameterRange F.D hξF β
  let θ : F.K := ⟨ξ, hx⟩
  let ρ : OpenDensitySimplex := ρmap θ
  have hρK : ρ ∈ Kρ := ⟨θ, rfl⟩
  let counts := coefficientRgDiagonalCounts n a b
  have hk := coefficientRgDiagonalSector_nonempty n a b hL
  have hNcan : Ncan ≤ n :=
    (Nat.le_max_left Ncan N₀).trans hn
  have hN₀ : N₀ ≤ n :=
    (Nat.le_max_right Ncan N₀).trans hn
  have hN₀T : N₀ ≤ (T.scale : ℕ) := by
    rw [coefficientRgSelectedDiagonalTorus_scale D n a b hd]
    exact hN₀
  have hcoords : ∀ i : Fin 3,
      ρ.1 i = (counts i : ℝ) / coefficientRgCanonicalVolume T := by
    intro i
    rw [coefficientRgCanonicalVolume_eq_torusArea T n a b hL]
    change coefficientRgDensity ξ.1 ξ.2 i = _
    exact (coefficientRgDiagonalCount_div_volume n a b i).symm
  obtain ⟨w, P, hTuned⟩ := htune β hβTuneNow hb ξ hξF ρ hρK
  have hzero : (0 : ℝ × ℝ) ∈ momentumSquare := by
    change ((-Real.pi ≤ 0 ∧ 0 ≤ Real.pi) ∧ (-Real.pi ≤ 0 ∧ 0 ≤ Real.pi))
    simp [Real.pi_nonneg]
  have hratioBound : coefficientRgLiquidWeightRatioDistance w ρ ≤ δ := by
    have hpoint := hTuned.2.2 0 (by norm_num) 0 hzero
    have hpoint' : coefficientRgLiquidWeightRatioDistance w ρ ≤
        C₁ * coefficientRgMovingScale C₀ c₀ β :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans hpoint
    exact hpoint'.trans hsmall
  have hmargin := hmargin ρ (hKV hρK)
  have hlogBound : ‖coefficientRgLogLiquidCoordinates w -
      coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ)‖ ≤ r := by
    have hratioSmall : coefficientRgLiquidWeightRatioDistance w ρ ≤ m₀ :=
      hratioBound.trans (min_le_left _ _)
    have hlog := coefficientRgLogLiquidCoordinates_sub_le_of_ratioDistance w ρ hm₀
      hmargin.1 hmargin.2 hratioSmall
    have hdiv : δ / m₀ ≤ r / 2 := by
      apply (div_le_iff₀ hm₀).2
      dsimp [δ]
      simp [mul_assoc, mul_left_comm, mul_comm]
    calc
      ‖coefficientRgLogLiquidCoordinates w -
          coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ)‖ ≤
          2 * (coefficientRgLiquidWeightRatioDistance w ρ / m₀) := hlog
      _ ≤ 2 * (δ / m₀) := by
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hratioBound hm₀.le) (by norm_num)
      _ ≤ r := by linarith
  have hwW : w ∈ W.weights := (hWnear θ) w hlogBound
  let wn := packet6NormalizedWeightOnSlopes w
  have hwn : wn ∈ Wnorm := ⟨w, hwW, rfl⟩
  have hwnLiquid : wn.toLiquidHoneycombWeights = w := packet6NormalizedWeight_toLiquidOnSlopes w
  refine ⟨hk, ?_⟩
  intro z s hs
  have hcanonical := hCanAt ξ hx n a b hNcan T hT
    (coefficientRgSelectedDiagonalTorus_scale D n a b hd) hL wn hwn z s hs
  rw [hwnLiquid] at hcanonical
  obtain ⟨hne, ν, response, _hLaw, hMass, _hRadius, _hSource⟩ :=
    hcentralβ ξ hξF T hT hN₀T counts hk ρ hρK hcoords w P hTuned
  have hCounts : counts = physicalTorusOrientationCounts n a b := by
    funext i
    fin_cases i <;> rfl
  have hSliceProofEq :
      coefficientRgMemSliceParameterRange F.D hξF β = hξ := by
    exact Subsingleton.elim _ _
  have hCanonicalLawEq :
      coefficientRgCanonicalLaw D hb
        (coefficientRgMemSliceParameterRange F.D hξF β) T hT w hne =
      coefficientRgCanonicalLaw D hb hξ T hT w hne := by
    rw [← hSliceProofEq]
  have hMassGeSubtype :
      @coefficientRgPMFEventMass _ (Subtype.fintype IsRGTorusPerfectEdgeMatching)
        (coefficientRgCanonicalLaw D hb
          (coefficientRgMemSliceParameterRange F.D hξF β) T hT w hne)
        (fun M => rgTorusPerfectMatchingOrientationCounts M = counts) _ ≥ cStar := by
    simpa only [D] using hMass
  have hMassPhysicalSubtype : cStar ≤
      @coefficientRgPMFEventMass _ (Subtype.fintype IsRGTorusPerfectEdgeMatching)
        (coefficientRgCanonicalLaw D hb hξ T hT w hne)
        (fun M => rgTorusPerfectMatchingOrientationCounts M = physicalTorusOrientationCounts n a b) _ := by
    rw [← hCanonicalLawEq]
    exact ge_iff_le.mp (by simpa only [counts, hCounts] using hMassGeSubtype)
  have hMassPhysical : cStar ≤ coefficientRgPMFEventMass
      (coefficientRgCanonicalLaw D hb hξ T hT w hne)
        (fun M => rgTorusPerfectMatchingOrientationCounts M = physicalTorusOrientationCounts n a b) := by
    exact le_of_eventMass_le_of_event_eq hMassPhysicalSubtype rfl le_rfl
  have hMassEq := hmsosWitnessCanonicalEventMass_eq_sectorMass D hb hξ T hT w hne
    (physicalTorusOrientationCounts n a b)
  have hsectorMass : cStar ≤ interactingWitnessCanonicalSectorMass
      (D.torusCoefficient β ξ T hT) w (physicalTorusOrientationCounts n a b) := by
    exact le_of_eventMass_le_of_event_eq hMassPhysical rfl (by rw [hMassEq])
  have hFpos : ∀ M : RGTorusPerfectEdgeMatching T,
      0 < rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) M.1 :=
    fun M => D.torusWeight_positive β hb ξ hξ T hT M
  let marked := m.slice β
  have hle : ∀ M : RGTorusPerfectEdgeMatching T,
      interactingWitnessIndicator
          (interactingWitnessEvent (marked.marked β ξ T hT) z s M.1) ≤
        interactingWitnessCount (marked.marked β ξ T hT) z s M.1 := by
    intro M
    exact interactingWitness_event_le_count_of_envelopeBounds D marked
      w β hb ξ hξ T hT (D.fatSize β)
      (marked.marked_size β hb ξ hξ T hT) z s hs M.1
  have hsector := interactingWitnessSectorProbability_le_of_sectorMass
    (D.torusCoefficient β ξ T hT) hFpos w (physicalTorusOrientationCounts n a b)
    (marked.marked β ξ T hT) z s hle cStar hcStar hsectorMass
  have hsectorCanonical : interactingWitnessSectorProbability
      (D.torusCoefficient β ξ T hT) counts (marked.marked β ξ T hT) z s ≤
        interactingWitnessCanonicalExpectation (D.torusCoefficient β ξ T hT) w
          (marked.marked β ξ T hT) z s / cStar := by
    simpa only [hCounts] using hsector
  have hpmf := coefficientRgSectorEventMass_eq_witnessProbability_of_envelopeBounds
    D hb hξ T hT counts hk marked z s
  calc
    coefficientRgPMFEventMass (coefficientRgSectorLaw D hb hξ T hT
      counts hk)
        (fun M => coefficientRgEnvelopeMarkedTailEvent marked hb hξ T hT z s M) =
      interactingWitnessSectorProbability (D.torusCoefficient β ξ T hT)
        counts (marked.marked β ξ T hT) z s := by
          exact hpmf
    _ ≤ interactingWitnessCanonicalExpectation (D.torusCoefficient β ξ T hT) w
        (marked.marked β ξ T hT) z s / cStar := hsectorCanonical
    _ ≤ (Ctail * Real.exp (-ctail * max (s : ℝ) (D.fatSize β))) / cStar :=
          div_le_div_of_nonneg_right hcanonical hcStar.le
    _ = Ctail / cStar * Real.exp (-ctail * max (s : ℝ) (D.fatSize β)) := by ring

/-- Assemble the sector limit, height limit, and supplied-mark tail from the same-law
8, and 9 and the corrected statements with the honeycomb-parity and free-liquid inputs. -/
theorem packet10_conclusions_of_jointLawCards_and_witnessCardsOnSlopes
    (F : Family) (hF : Admissible F)
    (hJoint : Packet10JointLawCards F hF)
    (hCards : ∀ K : Set NormalizedLiquidWeight, IsCompact K →
      ∃ (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ))
        (c dcap : ℝ) (hc : 0 < c) (hdcap : 0 < dcap),
          Packet6OneInsertionRgPremiseOnSlopes F K Dsp Δ
            (witnessFirstStepQuantitativeCutoffFamily c dcap hc hdcap) c ∧
          Packet6CanonicalNormalizationLowerBoundPremise F K Dsp Δ)
    (hTuning : Packet6FixedZeroTuningPremise F)
    (hCentral : Packet6InteractingCentralSectorPremise F)
    (hparity : HoneycombTorusParitySignInput)
    (hexistence : FreeLiquidLawExistenceInput) : Conclusions F := by
  refine ⟨?_, fun m hm =>
    packet6_witnessTail_of_correctedCardsOnSlopes F m hF hm hCards hTuning hCentral hparity hexistence⟩
  intro x y hx
  obtain ⟨β₀, _, hCold⟩ := hJoint
  filter_upwards [hF.2.2.1, eventually_ge_atTop β₀] with β hb hβ
  obtain ⟨ν, hSector, hMixing, AD, hP8, hP9⟩ := hCold β hβ hb x y hx
  have hSecond : HmsosDiagonalHeightSecondMoment ν := by
    obtain ⟨_, _, _, _, _, hSecond⟩ := hP8
    exact hSecond
  obtain ⟨aStar, Ld, hParams, hGFF⟩ :=
    packet10_hasGFFScalingLimit_of_heightCovariance_and_edgeCumulants ν AD hP8 hP9
  have hDet : LinearMap.det AD.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hSigma : 0 < Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|) :=
    Real.sqrt_pos.2 (div_pos hParams.1 (abs_pos.2 hDet))
  exact ⟨hb, ν, hSector, hMixing, hSecond, _, hSigma, Ld, hGFF⟩

/-- Assemble the sector limit, height limit, and supplied-mark tail from the same-law
8, and 9 and the C.3 statements with the honeycomb-parity and free-liquid inputs. -/
theorem packet10_conclusions_of_jointLawCards_and_witnessCardsC3OnSlopes
    (F : Family) (hF : Admissible F)
    (hJoint : Packet10JointLawCards F hF)
    (hCards : ∀ K : Set NormalizedLiquidWeight, IsCompact K →
      ∃ (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ))
        (c dcap : ℝ) (hc : 0 < c) (hdcap : 0 < dcap),
          Packet6OneInsertionRgPremiseOnSlopes F K Dsp Δ
            (witnessFirstStepQuantitativeCutoffFamily c dcap hc hdcap) c ∧
          Packet6CanonicalNormalizationLowerBoundPremise F K Dsp Δ)
    (hTuning : Packet6FixedZeroTuningPremiseC3 F)
    (hCentral : Packet6InteractingCentralSectorPremiseC3 F)
    (hparity : HoneycombTorusParitySignInput)
    (hexistence : FreeLiquidLawExistenceInput) : Conclusions F := by
  refine ⟨?_, fun m hm =>
    packet6_witnessTail_of_correctedCardsC3OnSlopes F m hF hm hCards hTuning hCentral hparity hexistence⟩
  intro x y hx
  obtain ⟨β₀, _, hCold⟩ := hJoint
  filter_upwards [hF.2.2.1, eventually_ge_atTop β₀] with β hb hβ
  obtain ⟨ν, hSector, hMixing, AD, hP8, hP9⟩ := hCold β hβ hb x y hx
  have hSecond : HmsosDiagonalHeightSecondMoment ν := by
    obtain ⟨_, _, _, _, _, hSecond⟩ := hP8
    exact hSecond
  obtain ⟨aStar, Ld, hParams, hGFF⟩ :=
    packet10_hasGFFScalingLimit_of_heightCovariance_and_edgeCumulants ν AD hP8 hP9
  have hDet : LinearMap.det AD.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hSigma : 0 < Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|) :=
    Real.sqrt_pos.2 (div_pos hParams.1 (abs_pos.2 hDet))
  exact ⟨hb, ν, hSector, hMixing, hSecond, _, hSigma, Ld, hGFF⟩
end
end TiltedIsing.Impl.RG.Weak51

