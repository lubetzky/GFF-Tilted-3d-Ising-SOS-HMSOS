-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPhysicalDisc
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedExceptionalColourTail
public import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationProducer
import TiltedIsing.Impl.RG.TorusFirstTreesPlanarSplit
import TiltedIsing.Impl.Transfer.WitnessMovingCompactFastUniform
import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationFastRows
import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantKasteleyn
import Mathlib.Tactic

/-! # Physical exceptional tails at a compact sampled first step -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal FirstSourceGaussianBanach

/-- The comparison probe spends just the frame's degree reserve when
the exterior representative is one. No lower bound on the cutoff is
needed for this calculation. -/
theorem hmsosSampledUVPhysicalProbe_degreeGuard
    {d s ρ r : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hFrame : 2 * ρ * Real.sqrt s ≤ 1) :
    (2 * (ρ * Real.sqrt s) / ‖r‖) *
      Real.sqrt |(r / Real.sqrt d) * (r * Real.sqrt d)| ≤ 1 := by
  have hprod : (r / Real.sqrt d) * (r * Real.sqrt d) = r ^ 2 := by
    field_simp [(Real.sqrt_pos.mpr hd).ne']
  rw [hprod, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq hr.le, Real.norm_of_nonneg hr.le,
    div_mul_cancel₀ _ hr.ne']
  linarith only [hFrame]

/-- The physical exterior budget gives the exceptional torus tail on a
support-uniform amplitude disc. A support-dependent cutoff embeds the
source edges and absorbs the size prefactor. The degree condition on
the actual tuple depends on the geometric mean of its two weights.
The same physical chart certifies all connected UV orders
(Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVExceptionalTorus_weightedMass_le_of_compactFirstStep
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {W : Set NormalizedLiquidWeight} (hW : IsCompact W) {cap extExponent extBound : ℝ}
    (F : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (p M a c cutoff : ℝ) (hp : 0 < p) (hM : 0 < M) (ha : 0 < a) (hc : 0 ≤ c) (hcutoff : 0 < cutoff)
    (hPressure : ∀ v ∈ W, p ≤ freeDimerPressure v.toLiquidHoneycombWeights)
    (hExterior : ∀ (w : NormalizedLiquidWeight), w ∈ W → ∀ (r : ℝ), 0 < r → r ≤ 1 →
      ∀ (j : Fin 2) (b : ℝ), b ≤ a * Real.sqrt r / 2 →
      Summable (fun x => firstIntegrationSpatialWeight b x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j x‖) ∧
      firstIntegrationExternalWeightedL1 b
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j) ≤
        M * r ^ (j : ℕ))
    (hMargin : c * Real.exp 1 * (3 * Real.exp 1 * M) * Real.sqrt F.constants.scale ≤ p / 32) :
    ∃ ρ b : ℝ, 0 < ρ ∧ 0 < b ∧
      ∀ᶠ β in atTop, ∀ hβ : β ∈ D.betaRange, ∀ E : Finset CoefficientRgEdge, ∃ N : ℕ,
      ∀ (ξ : Ξ), ξ ∈ D.parameterRange → ∀ (v : W)
        (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
        ∀ (y : Fin 3 → ℂ), IsUnitTwist y → ∀ (S : LastModeMovingCoordinates T y),
        S.family = (F.exactZero v).toFast →
        (sourceFastSetup S.family S.member).mu = kasteleynSymbol (F.cut v).cutoff.weights →
        ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
          (A : CoefficientRgFiniteSource E), ‖A‖ ≤ ρ →
        let cut := F.cut v
        let marks := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
        let Aₜ := torusFirstStepProjectSources T E A
        let V := lastModeSampledSourceSpatialInput D β ξ hT cut y c out marks Aₜ
        let cov := witnessMovingPhysicalSiteCovariance T S.family S.member y
        let log := firstSourceOrdinaryLogCoefficient
          (firstSourceExternalMomentSeries (externalCovarianceFunctional cov) V)
        (∀ U, Summable (fun j => ‖(monomialBasis d).coord U (log j)‖)) ∧
        (∀ U, Summable (fun i : HmsosSampledUVTorusTuple T E =>
          ‖(hmsosSampledUVTupleSource i.2 Aₜ - hmsosSampledUVTupleSource i.2 0) *
            hmsosSampledUVProjectedTorusTupleCoefficient D β ξ hT cut.cutoff.weights cut
              S.family S.member y out U (c / Real.sqrt cut.cutoff.d.val) (c * Real.sqrt cut.cutoff.d.val) i‖)) ∧
        ∀ (outputs : Finset (Finset (Fin (2 * d)))) (q rB rW cD : ℝ),
          0 ≤ q → q * Real.sqrt |rB * rW| ≤ c → 0 ≤ cD →
          cD * Real.sqrt (2 * D.shapeConstant) ≤ 2 * b →
        let exceptional := (hmsosSampledUVRegularTorusSet T E cutoff)ᶜ
        let row (i : HmsosSampledUVTorusTuple T E) U :=
          (hmsosSampledUVTupleSource i.2 Aₜ - hmsosSampledUVTupleSource i.2 0) *
            hmsosSampledUVProjectedTorusTupleCoefficient D β ξ hT cut.cutoff.weights cut
              S.family S.member y out U rB rW i
        (∑ U ∈ outputs, ENNReal.ofReal (hmsosSampledUVSourceOutputWeight out q cD U) *
          ∑' i : exceptional, ENNReal.ofReal ‖row i.val U‖) ≤
            ENNReal.ofReal (Real.exp (-b * Real.sqrt (T.scale : ℝ))) := by
  have hs (v : W) : (F.exactZero v).s₀.val = F.s.val := congrArg Subtype.val (F.s_eq v)
  obtain ⟨Cfast, _, _, hCfast, _, _, hfast, _⟩ :=
    witnessMovingFastAndWeightedMass_uniform W hW (fun v => (F.exactZero v).toFast)
      F.s.val 3 1 F.s.property (by norm_num) one_pos (fun v => (hs v).ge) F.chart_eq
      (fun v n k => by
        have hn : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
        simpa only [one_pow, mul_one] using
          (lastMode_kasteleynSymbol_iteratedFDeriv_le_three v.val.toLiquidHoneycombWeights n k).trans
            (by nlinarith only [hn, sq_nonneg ((n.factorial : ℝ) - 1)]))
  obtain ⟨ρ, η, B, hρ, hη, hB, hlog⟩ := lastMode_sampledSourceLog_and_sizeTail_of_cutoffInterval D
    hexistence hparity W (id : W → W) (fun v => (F.exactZero v).toFast) F.cut
    F.constants.scale F.constants.scale c F.constants.scale_pos hc
    (fun v => ⟨(F.cut_eq v).1, (F.cut_eq v).2.1, (F.cut_eq v).2.2.ge, (F.cut_eq v).2.2.le⟩)
    p M a hp hM ha hPressure hExterior hMargin Cfast F.constants.rowExponent F.constants.rowMass
    hCfast F.constants.rowExponent_pos F.constants.rowMass_pos (fun v z k _ => hfast v z k) F.fastRows
  let b := η * cutoff / 2
  have hb : 0 < b := by dsimp only [b]; positivity
  refine ⟨ρ, b, hρ, hb, ?_⟩
  filter_upwards [hlog] with β hlog
  intro hβ E
  obtain ⟨N₀, hlog⟩ := hlog hβ
  obtain ⟨N₁, hN₁⟩ := hmsosSampledUVProjectSources_norm_le_of_large D E
  let B₀ : ℝ := 4 * B.toReal * E.card
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge ((B₀ / b) ^ 2)
  refine ⟨max N₀ (max N₁ N₂), ?_⟩
  intro ξ hξ v T hT hN y hy S hFamily hMu d out A hA cut marks Aₜ V cov log
  have hAt (e : RGTorusEdgeOrbit T) : ‖Aₜ e‖ ≤ ρ :=
    (hN₁ T hT ((le_max_left N₁ N₂).trans ((le_max_right N₀ _).trans hN)) A e).trans hA
  have hsupp (e : RGTorusEdgeOrbit T) (he : e ∉ marks) : Aₜ e = 0 := by
    unfold Aₜ torusFirstStepProjectSources
    apply Finset.sum_eq_zero
    intro x _
    exact ite_eq_right (fun hx => he (Finset.mem_image.mpr ⟨x.val, x.property, hx⟩))
  obtain ⟨hsum, htail⟩ := hlog ξ hξ T hT ((le_max_left N₀ _).trans hN) v y hy S
    hFamily hMu out marks Aₜ hAt hsupp
  refine ⟨hsum, ?_, ?_⟩
  · intro U
    have hAll := htail (fun _ => True) 0 (fun i _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    simp only [ite_true, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] at hAll
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hB (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _))) (le_trans ?_ hAll)
    simp only [← ofReal_norm]
    refine ENNReal.tsum_le_tsum fun i => Finset.single_le_sum
      (f := fun U => ENNReal.ofReal ‖(hmsosSampledUVTupleSource i.2 Aₜ - hmsosSampledUVTupleSource i.2 0) *
        hmsosSampledUVProjectedTorusTupleCoefficient D β ξ hT cut.cutoff.weights cut S.family S.member
          y out U (c / Real.sqrt cut.cutoff.d.val) (c * Real.sqrt cut.cutoff.d.val) i‖)
      (fun _ _ => bot_le) (Finset.mem_univ U)
  intro outputs q rB rW cD hq hDegree hcD hReserve exceptional row
  have hsize : (B₀ / b) ^ 2 ≤ (T.scale : ℝ) := hN₂.trans
    (by exact_mod_cast (le_max_right N₁ N₂).trans ((le_max_right N₀ _).trans hN))
  apply hmsosSampledUVExceptionalTorus_weightedMass_le_of_colourProduct β ξ hT S cut
    out E A cutoff outputs hq hc hDegree hcD hb hB₀ hReserve hsize
  have hlarge (i : HmsosSampledUVTorusTuple T E) (hi : i ∈ exceptional) :
      2 * (cutoff * (T.scale : ℝ)) ≤ ∑ j, ((torusFirstTreesInputSupport (i.2 j)).card : ℝ) := by
    apply torusFirstTrees_inputSupport_sum_ge_of_pattern i
    change ¬ (∀ j P, i.2 j = Sum.inl P → (rgTorusPatternSize P : ℝ) < cutoff * (T.scale : ℝ)) at hi
    push Not at hi
    exact hi
  have hTail := htail (fun i => i ∈ exceptional) (2 * (cutoff * (T.scale : ℝ))) hlarge
  have hcard : (rgTorusEdgeFamilySupport marks).card ≤ 2 * E.card := by
    calc
      _ ≤ marks.card * 2 := Finset.card_biUnion_le_card_mul _ _ _ (fun e _ => Finset.card_le_two)
      _ ≤ E.card * 2 := Nat.mul_le_mul_right 2 Finset.card_image_le
      _ = _ := Nat.mul_comm _ _
  have hBmark : B * (2 * ((rgTorusEdgeFamilySupport marks).card : ℝ≥0∞)) ≤ ENNReal.ofReal B₀ := by
    have hcard' : ((rgTorusEdgeFamilySupport marks).card : ℝ≥0∞) ≤ 2 * (E.card : ℝ≥0∞) := by
      exact_mod_cast hcard
    calc
      _ ≤ B * (2 * (2 * (E.card : ℝ≥0∞))) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hcard')
      _ = ENNReal.ofReal B₀ := by
        rw [show B₀ = (B.toReal * 4) * (E.card : ℝ) by dsimp only [B₀]; ring,
          ENNReal.ofReal_mul (by positivity : 0 ≤ B.toReal * 4),
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hB, ENNReal.ofReal_natCast]
        norm_num
        rw [← mul_assoc (2 : ℝ≥0∞), show (2 : ℝ≥0∞) * 2 = 4 by norm_num, mul_assoc]
  have hN' : 1 ≤ (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hsqrt : Real.sqrt (T.scale : ℝ) ≤ (T.scale : ℝ) :=
    (Real.sqrt_le_left (zero_le_one.trans hN')).mpr
      (by rw [pow_two]; exact le_mul_of_one_le_left (by positivity) hN')
  refine (le_of_eq (tsum_congr fun i => ?_)).trans
    (hTail.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) hBmark))
  · by_cases hi : i ∈ exceptional
    · exact (ite_eq_left hi).trans (ite_eq_left hi).symm
    · exact (ite_eq_right hi).trans (ite_eq_right hi).symm
  · rw [show -η * (2 * (cutoff * (T.scale : ℝ))) = -(2 * η * cutoff) * (T.scale : ℝ) by ring,
      show 4 * b = 2 * η * cutoff by dsimp only [b]; ring]
    exact mul_le_mul_of_nonpos_left hsqrt (neg_nonpos.mpr (by positivity))

end TiltedIsing.Impl.Transfer
