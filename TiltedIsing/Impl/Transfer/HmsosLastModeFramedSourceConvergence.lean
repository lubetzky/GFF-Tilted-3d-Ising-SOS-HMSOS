-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosLastModeFramedNormalization
public import TiltedIsing.Impl.Transfer.LastModeF54SampledSourceUniformConvergence
import TiltedIsing.Impl.Transfer.LastModeF54SampledSourceRadius
import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationFastRows
import TiltedIsing.Impl.Transfer.WitnessMovingCompactFastUniform
import TiltedIsing.Impl.Transfer.WitnessFirstStepUniformExterior
import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantKasteleyn
import Mathlib.Tactic

/-! # Ultraviolet convergence at the certified sampled stop -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Grassmann Filter
open scoped Classical ENNReal Topology FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The sourced ultraviolet logarithm converges on the selected first step
with a disc common over its weights, torus sizes and twists. The convergence
test can use a smaller external radius on the same covariance, and changing
the external variables transports convergence to the frame's activity
(Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledSourceConvergence_atFirstStep
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
    (B : LastModeSampledFrameCalculus ((FH K hK).slice 0).shapeConstant)
    (MP : CoefficientRgMatchedFlowParameters)
    (S : HmsosSampledNormalizationFirstStep W
      (hmsosSampledNormalizationFrameCutoffCap hexistence hparity K hK W hW
        MP.c extExponent extBound hExtBound B).val extExponent extBound) :
    ∃ (r : ℝ) (Mdegree : ℕ → ℝ≥0∞), 0 < r ∧ (∀ b, Mdegree b ≠ ⊤) ∧
      ∀ᶠ β : ℝ in atTop, ∀ _hb : β ∈ ((FH K hK).slice β).betaRange, ∃ N : ℕ,
        ∀ ξ (_hξ : ξ ∈ (FH K hK).parameterRange) (v : W)
          (T : RGTorusShape) (hT : T ∈ ((FH K hK).slice β).tori), N ≤ T.scale →
        ∀ (y : Fin 3 → ℂ), IsUnitTwist y → ∀ (stop : LastModeMovingCoordinates T y),
          stop.family = (S.exactZero v).toFast →
          ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
            (E : Finset FirstSourceEdge) (A : CoefficientRgFiniteSource E), ‖A‖ ≤ r / (E.card + 1) →
            let V := lastModeSampledSourceSpatialInput ((FH K hK).slice β) β ξ hT (S.cut v) y MP.c.val out
              (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (torusFirstStepProjectSources T E A)
            let C := witnessMovingPhysicalSiteCovariance T stop.family stop.member y
            let V₀ := lastModeSampledSourceSpatialInput ((FH K hK).slice β) β ξ hT (S.cut v) y MP.c.val out
              (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) 0
            let log X := firstSourceOrdinaryLogCoefficient
              (firstSourceExternalMomentSeries (externalCovarianceFunctional C) X)
            (∀ U, Summable (fun j => ‖(monomialBasis d).coord U (log V j)‖)) ∧
            ∀ b : ℕ,
              (∑ U ∈ (Finset.univ : Finset (Finset (Fin (2 * d)))).filter (fun U => U.card ≤ b),
                ENNReal.ofReal ‖(monomialBasis d).coord U ((∑' j, log V j) - (∑' j, log V₀ j))‖) ≤
                Mdegree b * E.card := by
  let D := (FH K hK).slice 0
  let G := hmsosSampledNormalizationFrameGuards hexistence hparity K hK W hW
    MP.c extExponent extBound hExtBound B S
  let p := G.pressure.val
  have hp : 0 < p := G.pressure.property
  obtain ⟨M, b, hM, hb, hexterior⟩ :=
    witnessFirstStep_planarExterior_uniform firstParametersProfile.gevrey firstParametersProfile.support
  let d := S.constants.scale
  have hd : 0 < d := S.constants.scale_pos
  let cost := Real.exp 1 * (3 * Real.exp 1 * M) * Real.sqrt d
  have hcost : 0 < cost := by dsimp only [cost]; positivity
  let t := min MP.c.val ((p / 32) / cost)
  have ht : 0 < t := lt_min MP.c.property (div_pos (by positivity) hcost)
  have hmargin : t * Real.exp 1 * (3 * Real.exp 1 * M) * Real.sqrt d ≤ p / 32 := by
    rw [mul_assoc, mul_assoc, ← mul_assoc (Real.exp 1)]
    change t * cost ≤ p / 32
    exact (le_div_iff₀ hcost).mp (min_le_right _ _)
  have hs (v : W) : (S.exactZero v).s₀.val = S.s.val := congrArg Subtype.val (S.s_eq v)
  obtain ⟨Cfast, _, _, hCfast, _, _, hfast, _⟩ :=
    witnessMovingFastAndWeightedMass_uniform W hW (fun v => (S.exactZero v).toFast)
      S.s.val 3 1 S.s.property (by norm_num) one_pos (fun v => (hs v).ge) S.chart_eq
      (fun v n k => by
        have hn : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
        simpa only [one_pow, mul_one] using
          (lastMode_kasteleynSymbol_iteratedFDeriv_le_three v.val.toLiquidHoneycombWeights n k).trans
            (by nlinarith only [hn, sq_nonneg ((n.factorial : ℝ) - 1)]))
  obtain ⟨r, Msource, hr, hMsource, hlog⟩ := lastMode_sampledSourceLog_uniform_of_cutoffInterval D hexistence hparity
    W (id : W → W) (fun v => (S.exactZero v).toFast) S.cut d d t hd ht.le
    (fun v => ⟨(S.cut_eq v).1, (S.cut_eq v).2.1, (S.cut_eq v).2.2.ge, (S.cut_eq v).2.2.le⟩)
    p M b hp hM hb G.pressure_le (fun w _ => hexterior w.toLiquidHoneycombWeights) hmargin
    Cfast S.constants.rowExponent S.constants.rowMass hCfast S.constants.rowExponent_pos
    S.constants.rowMass_pos (fun v z k _ => hfast v z k) S.fastRows
  let Mdegree (b : ℕ) := ENNReal.ofReal ((MP.c.val / t) ^ b) * Msource
  refine ⟨r, Mdegree, hr, fun _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMsource, ?_⟩
  filter_upwards [hlog] with β hlog hβ
  obtain ⟨N, hlog⟩ := hlog hβ
  refine ⟨N, ?_⟩
  intro ξ hξ v T hT hN y hy stop hfamily degree out E A hA
  have hmu : (sourceFastSetup stop.family stop.member).mu =
      kasteleynSymbol (S.cut v).cutoff.weights := by
    rw [(S.cut_eq v).1]
    have hchart : stop.family.source.chart = kasteleynFamilyChart v.val.toLiquidHoneycombWeights :=
      (congrArg (fun F : DressedDispersionSourceFastFamily => F.source.chart) hfamily).trans
        (S.chart_eq v)
    funext q
    change stop.family.source.chart.D.μ (physicalPlaneToComplex q) = _
    simpa only [hchart, kasteleynFamilyChart] using
      kasteleynBareDispersion_plane v.val.toLiquidHoneycombWeights q
  have hbase := hlog ξ hξ T hT hN v y hy stop hfamily hmu out E A hA
  have h0 := (hlog ξ hξ T hT hN v y hy stop hfamily hmu out E (0 : CoefficientRgFiniteSource E)
    (by simpa only [norm_zero] using div_nonneg hr.le (by positivity : 0 ≤ (E.card : ℝ) + 1))).1
  have hproj0 : torusFirstStepProjectSources T E (0 : CoefficientRgFiniteSource E) = 0 := by
    funext e
    simp [torusFirstStepProjectSources]
  rw [hproj0] at h0
  let F := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let a := torusFirstStepProjectSources T E A
  refine ⟨stop.sourceLog_summable_of_radius β ξ hT (S.cut v) MP.c.val t ht.ne' out F a hbase.1, ?_⟩
  intro b
  have hbound := stop.sourceLog_increment_mass_le_of_radius β ξ hT (S.cut v) MP.c.val t ht
    (min_le_left _ _) out F a b ⟨hbase.1, h0⟩
  refine hbound.trans ?_
  dsimp only [Mdegree]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hbase.2 bot_le

/-- Common convergence radius and size cutoff for the sourced ultraviolet
series at the same framed stop used by the certified zero-source
normalization (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosLastModeFramedSourceConvergence_of_tupleCertificate
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (Q : Set OpenDensitySimplex)
    (MP : CoefficientRgMatchedFlowParameters) (C₀ c₀ C₁ : ℝ)
    (hcert : HmsosLastModeTupleCertificate K hK Q MP C₀ c₀ C₁) :
    ∃ (W : Set NormalizedLiquidWeight) (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
      (hW : IsCompact W) (B : LastModeSampledFrameCalculus ((FH K hK).slice 0).shapeConstant)
      (S : HmsosSampledNormalizationFirstStep W
        (hmsosSampledNormalizationFrameCutoffCap hexistence hparity K hK W hW
          MP.c extExponent extBound hExtBound B).val extExponent extBound)
      (Cr Cu cl cu r : ℝ) (Mdegree : ℕ → ℝ≥0∞),
      MP.s₀ = S.s ∧ MP.bStar = S.b.val ∧ 0 ≤ Cr ∧ 0 ≤ Cu ∧ 0 < cl ∧ 0 < cu ∧ 0 < r ∧
      (∀ b, Mdegree b ≠ ⊤) ∧
      ∀ᶠ β : ℝ in atTop, ∀ hb : β ∈ ((FH K hK).slice β).betaRange, ∃ N : ℕ,
        ∀ ξ (hξ : ξ ∈ (FH K hK).parameterRange) (ρ : OpenDensitySimplex), ρ ∈ Q →
        ∀ (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup),
          let hξβ := coefficientRgMemSliceParameterRange (FH K hK) hξ β
          CoefficientRgTunedOutput ((FH K hK).slice β) β hb ξ hξβ
            MP ρ (max C₀ MP.Cd) (min c₀ MP.cd) C₁ w P →
          ∃ (v : W) (m : LastModeSampledNormalizationMember (S.exactZero v)),
            v.val.toLiquidHoneycombWeights = w ∧
            LastModeRealizedSampledMemberAt hb hξ (S.family v) MP S.s.val S.sites m ∧
            (∀ k ∈ momentumSquare, physicalDressedDispersion P k =
              physicalDressedDispersion ((S.exactZero v).physicalSetup m.param) k) ∧
            ∃ read : LastModeSampledStoppedReadoutWithFrameAt hb hξβ v.val m N B.lo B.flow
              (coefficientRgMovingScale MP.Cd MP.cd β) Cr Cu,
            ∀ T (hT : T ∈ ((FH K hK).slice β).tori) (hN : N ≤ T.scale),
              let D := rgDressedFourierDispersion ((S.exactZero v).physicalSetup m.param)
              let Δ := lastMode_sampledBulkScalar m.chart m.interaction m.history
                B.flow.ρ B.flow.cΓ m.ultravioletScalar
              let M := hmsosCanonicalSourceNormalization T D Δ
              let Z := ∑' σ : RGTorusPerfectEdgeMatching T,
                interactingWitnessCanonicalWeight (((FH K hK).slice β).torusCoefficient β ξ T hT) w σ
              (cl * M ≤ Z ∧ Z ≤ cu * M) ∧
              ∀ y (hy : IsUnitTwist y),
                let stop := (read.2.2 T hT hN y hy).choose
                ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
                  (E : Finset FirstSourceEdge) (A : CoefficientRgFiniteSource E), ‖A‖ ≤ r / (E.card + 1) →
                  let V := lastModeSampledSourceSpatialInput ((FH K hK).slice β) β ξ hT
                    (S.cut v) y MP.c.val out (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))
                    (torusFirstStepProjectSources T E A)
                  let C := witnessMovingPhysicalSiteCovariance T stop.family stop.member y
                  let V₀ := lastModeSampledSourceSpatialInput ((FH K hK).slice β) β ξ hT
                    (S.cut v) y MP.c.val out (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) 0
                  let log X := firstSourceOrdinaryLogCoefficient
                    (firstSourceExternalMomentSeries (externalCovarianceFunctional C) X)
                  (∀ U, Summable (fun j => ‖(monomialBasis d).coord U (log V j)‖)) ∧
                  ∀ b : ℕ,
                    (∑ U ∈ (Finset.univ : Finset (Finset (Fin (2 * d)))).filter (fun U => U.card ≤ b),
                      ENNReal.ofReal ‖(monomialBasis d).coord U ((∑' j, log V j) - (∑' j, log V₀ j))‖) ≤
                      Mdegree b * E.card := by
  obtain ⟨W, extExponent, extBound, hExtBound, hW, B, S, Cr, Cu, cl, cu,
    hs, hbStar, hCr, hCu, hcl, hcu, hframe⟩ :=
    hmsosLastModeFramedNormalization_of_tupleCertificate hexistence hparity K hK Q MP C₀ c₀ C₁ hcert
  obtain ⟨r, Mdegree, hr, hMdegree, hconverges⟩ := hmsosSampledSourceConvergence_atFirstStep hexistence hparity
    K hK W hW extExponent extBound hExtBound B MP S
  refine ⟨W, extExponent, extBound, hExtBound, hW, B, S, Cr, Cu, cl, cu, r, Mdegree,
    hs, hbStar, hCr, hCu, hcl, hcu, hr, hMdegree, ?_⟩
  filter_upwards [hframe, hconverges] with β hframe hconverges hb
  obtain ⟨Nf, hframe⟩ := hframe hb
  obtain ⟨Ns, hconverges⟩ := hconverges hb
  refine ⟨max Nf Ns, ?_⟩
  intro ξ hξ ρ hρ w P hξβ ht
  obtain ⟨v, m, hw, hm, hD, hread, hnorm⟩ := hframe ξ hξ ρ hρ w P ht
  have read : LastModeSampledStoppedReadoutWithFrameAt hb hξβ v.val m (max Nf Ns) B.lo B.flow
      (coefficientRgMovingScale MP.Cd MP.cd β) Cr Cu :=
    ⟨hread.1, hread.2.1, fun T hT hN => hread.2.2 T hT ((le_max_left _ _).trans hN)⟩
  refine ⟨v, m, hw, hm, hD, read,
    fun T hT hN => ⟨hnorm T hT ((le_max_left _ _).trans hN), ?_⟩⟩
  intro y hy stop d out E A hA
  have hfamily : stop.family = (S.exactZero v).toFast :=
    congrArg Sigma.fst (read.2.2 T hT hN y hy).choose_spec.1
  exact hconverges ξ hξ v T hT ((le_max_right _ _).trans hN) y hy stop hfamily out E A hA

end TiltedIsing.Impl.Transfer
