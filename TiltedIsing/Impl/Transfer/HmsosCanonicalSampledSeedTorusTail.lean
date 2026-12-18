-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletTorusTail
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletChartRoots
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSummability
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletTail
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesColourCoordinates
import Mathlib.Tactic

/-! # The large-input ultraviolet tail over all retained site coordinates -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The physical chart majorant controls the entire signed torus row
at once. Scaling the exterior generators gives the weight
`q ^ U.card` in the original site coefficient. The quantity on the right
uses the same single connected factorial and combined chart activities
as the rooted estimate (Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVWeightedTupleSum_le_of_chartBudgets
    {Ξ : Type} [TopologicalSpace Ξ] {C : FirstStepFamilyConstants}
    (w : LiquidHoneycombWeights)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar)
    (hμ : (sourceFastSetup F z).mu = kasteleynSymbol w)
    (M u : ℝ) (hM : 0 < M) (hu : 0 < u)
    (hfast : ∀ k ∈ physicalMomentumFundamentalSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup F z) k‖ ≤ M)
    (G : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ G.betaRange) (ξ : Ξ) (hξ : ξ ∈ G.parameterRange)
    (cert : RGCoefficientSplitCertificate G β hβ ξ hξ)
    (T : RGTorusShape) (hT : T ∈ G.tori) (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy : ∀ j, ‖y j‖ = 1)
    (chart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (hdet : ∀ P, ((chart P).patchMatrix w y).det ≠ 0)
    (q : ℝ) (hq : 0 ≤ q) (hqw : 3 * q ≤ Real.sqrt C.scale)
    (hqb : 3 * q ≤ 1 / Real.sqrt C.scale)
    (Q₀ : ℝ) (hQ₀ : 0 ≤ Q₀)
    (hfree : ∀ (e : RGTorusEdgeOrbit T) (a : ℂ),
      hmsosSampledUVOrdinaryActivity (rgTorusPatternSize (torusFirstTreesFreeSourcePattern e))
        1 M C.scale u 0 (rgBerezinEdgeCoefficient T w y e * (Complex.exp a - 1)) ≤
        Q₀ * ‖rgBerezinEdgeCoefficient T w y e * (Complex.exp a - 1)‖)
    {S : Finset (RGTorusEdgeOrbit T)} (A : RGTorusEdgeOrbit T → ℂ)
    (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T S)) :
    let P := sourceFastSetup F z
    let k x v := 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) 0
      (hmsosSampledUVFastValue T y P) x v
    let thin Q := ENNReal.ofReal (hmsosSampledUVOrdinaryActivity
      (rgTorusPatternSize Q) 1 M C.scale u 0 (rgTorusLabelledThinCoefficient G β hβ ξ hξ hT cert w y Q))
    let fat Q := ENNReal.ofReal (hmsosSampledUVFatActivity (chart Q).selected
      1 M C.scale u 0 (rgTorusLabelledFatCoefficient G β hβ ξ hξ hT cert w y Q)
      ((chart Q).patchMatrix w y).det)
    let activity := torusFirstTreesCombinedActivity (F := S) w y A
      (fun Q => ENNReal.ofReal ‖rgTorusPatternSourceMultiplier Q A‖ * (thin Q + fat Q))
      (ENNReal.ofReal Q₀)
    (∑ U : Finset (Fin (2 * torusFirstStepSiteCount T)),
      ENNReal.ofReal (q ^ U.card * (‖hmsosSampledUVTupleSource i.2 A‖ *
        ‖hmsosSampledUVTupleCoefficient G β ξ T hT w y P i U‖))) ≤
      firstTreePatternTupleWeight torusFirstTreesInputSupport activity k i.2 /
        ((i.1 + 1).factorial : ℝ≥0∞) := by
  intro P k thin fat activity
  let n := torusFirstStepSiteCount T
  let idₙ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := LinearMap.id
  let L : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := (q : ℂ) • idₙ
  let cov := hmsosSampledUVSiteCovariance T y P
  let base v := torusFirstTreesInputBaseScalar G β ξ hT w y (i.2 v)
  let source v := torusFirstTreesInputSourceFactor A (i.2 v)
  let atom v := hmsosSampledUVAtom (i.2 v)
  let X v := ExteriorAlgebra.map (idₙ.prod idₙ) (base v • atom v)
  let Y v := ExteriorAlgebra.map (idₙ.prod L) ((base v * source v) • atom v)
  let fac : ℂ := ((i.1 + 1).factorial : ℂ)⁻¹
  have hY (v : Fin (i.1 + 1)) :
      Y v = source v • ExteriorAlgebra.map (idₙ.prodMap L) (X v) := by
    dsimp only [Y, X]
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    rw [map_smul, map_smul, smul_smul, mul_comm (base v)]
    rfl
  have hL : L = gaussianDiagonalScale (fun _ => (q : ℂ)) := by
    ext x j
    rfl
  have hread (U : Finset (Fin (2 * n))) :
      fac • (monomialBasis n).coord U (gaussianCovarianceJointCumulant cov Y) =
        ((q : ℂ) ^ U.card * hmsosSampledUVTupleSource i.2 A) *
          hmsosSampledUVTupleCoefficient G β ξ T hT w y P i U := by
    rw [funext hY, firstTreeCovarianceCumulant_smul_inputs,
      torusFirstStep_fastCumulant_naturality_of_external cov L X,
      map_smul, hL, initialEndpoint_diagonal_coordinate, Finset.prod_const]
    unfold hmsosSampledUVTupleCoefficient hmsosSampledUVTupleSource
    rw [map_smul]
    change fac * ((∏ v, source v) * ((q : ℂ) ^ U.card *
      (monomialBasis n).coord U (gaussianCovarianceJointCumulant cov X))) =
        ((q : ℂ) ^ U.card * ∏ v, source v) *
          (fac * (monomialBasis n).coord U (gaussianCovarianceJointCumulant cov X))
    ring
  have hnorm (U : Finset (Fin (2 * n))) :
      ENNReal.ofReal (q ^ U.card * (‖hmsosSampledUVTupleSource i.2 A‖ *
        ‖hmsosSampledUVTupleCoefficient G β ξ T hT w y P i U‖)) =
      ENNReal.ofReal ‖(monomialBasis n).coord U (gaussianCovarianceJointCumulant cov Y)‖ /
        ((i.1 + 1).factorial : ℝ≥0∞) := by
    have hfac : 0 < ((i.1 + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have h := congrArg norm (hread U)
    simp only [norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq,
      fac, norm_inv, Complex.norm_natCast] at h
    rw [← mul_assoc, ← h, ← div_eq_inv_mul,
      ENNReal.ofReal_div_of_pos hfac, ENNReal.ofReal_natCast]
  simp_rw [hnorm]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  simpa only [div_eq_mul_inv] using sampledUVScaledTuple_sum_le_of_chartBudgets w F z hμ M u hM hu hfast
    G β hβ ξ hξ cert T hT y hy₀ hy chart hdet q hq hqw hqb Q₀ hQ₀ hfree A i.1 i.2

/-- The size reserve pays for exceptional tuples after summing their
weighted signed contributions over all exterior supports. Centering
supplies a physical source root even in positive exterior degree
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVWeightedSizeTail_le_of_rootedReserve
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (S : Finset (RGTorusEdgeOrbit T)) (R : RGTorusEdgeOrbit T → ℝ)
    (q : ℝ) (hq : 0 ≤ q)
    (activity : TorusFirstTreesInput T S → ℝ≥0∞)
    (k : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (hk : ∀ x z, k x z = k z x) (η : ℝ) (hη : 0 ≤ η) (δ : ℝ≥0∞)
    (hroot : ∀ x, firstTreePatternSeries torusFirstTreesInputSupport
      (fun p => ENNReal.ofReal (Real.exp (η * (torusFirstTreesInputSupport p).card)) *
        activity p) k x ≤ δ)
    (htuple : ∀ (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T S)),
      (∑ U, ENNReal.ofReal (q ^ U.card *
        (‖hmsosSampledUVTupleSource i.2 (fun e => (R e : ℂ))‖ *
          ‖hmsosSampledUVTupleCoefficient F β ξ T hT w y P i U‖))) ≤
      firstTreePatternTupleWeight torusFirstTreesInputSupport activity k i.2 /
        ((i.1 + 1).factorial : ℝ≥0∞))
    (large : FirstTreeInputTupleIndex (TorusFirstTreesInput T S) → Prop) (m : ℝ)
    (hlarge : ∀ i, large i → m ≤ ∑ v, ((torusFirstTreesInputSupport (i.2 v)).card : ℝ))
    (A : RGTorusEdgeOrbit T → ℂ) (hA : ∀ e ∉ S, A e = 0) (hR : ∀ e, ‖A e‖ ≤ R e) :
    (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T S),
      if large i then ∑ U, ENNReal.ofReal (q ^ U.card *
        ‖(hmsosSampledUVTupleSource i.2 A - hmsosSampledUVTupleSource i.2 0) *
          hmsosSampledUVTupleCoefficient F β ξ T hT w y P i U‖) else 0) ≤
      ENNReal.ofReal (Real.exp (-η * m)) *
        (δ * ((rgTorusEdgeFamilySupport S).card : ℝ≥0∞)) := by
  let leg (x : QuotientHexVertex (rgPeriodLattice T.basis)) : ℝ≥0∞ :=
    if x ∈ rgTorusEdgeFamilySupport S then 1 else 0
  rw [← sampledUV_sourceLeg_tsum S]
  refine le_trans ?_ (torusFirstTrees_sizeTail_le_of_reservedRooted
    torusFirstTreesInputSupport activity k hk leg η m hη δ hroot)
  rw [ENNReal.tsum_sigma']
  refine ENNReal.tsum_le_tsum fun r => ?_
  simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun p => ?_
  split_ifs with hp hs
  · by_cases hm : hmsosSampledUVTupleSource p A = hmsosSampledUVTupleSource p 0
    · simp [hm]
    have hleg := sampledUV_one_le_sourceLeg p A hA hm
    have hsat := (hmsosSampledUVTupleSource_sub_zero_norm_le p A R hR).trans
      (sub_le_self _ (norm_nonneg _))
    calc
      _ ≤ ∑ U, ENNReal.ofReal (q ^ U.card *
          (‖hmsosSampledUVTupleSource p (fun e => (R e : ℂ))‖ *
            ‖hmsosSampledUVTupleCoefficient F β ξ T hT w y P ⟨r,p⟩ U‖)) := by
        apply Finset.sum_le_sum
        intro U _
        rw [norm_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsat (norm_nonneg _)) (pow_nonneg hq _))
      _ ≤ firstTreePatternTupleWeight torusFirstTreesInputSupport activity k p /
          ((r + 1).factorial : ℝ≥0∞) := htuple ⟨r,p⟩
      _ ≤ _ := by
        rw [div_eq_mul_inv, mul_right_comm _ _ ((↑(r + 1).factorial : ℝ≥0∞)⁻¹)]
        exact le_mul_of_one_le_right' (show 1 ≤ ∑ v, ∑ x ∈
          torusFirstTreesInputSupport (p v), leg x from hleg)
  · exact (hs (hlarge ⟨r,p⟩ hp)).elim
  · exact bot_le
  · exact bot_le

/-- The exceptional torus ultraviolet tail on the physical source disc
has a common rate after summing all retained site coordinates. The
exterior degree weight is a positive power of a fixed scale-dependent
constant. Restricting to degree two or four therefore costs only a
constant at the common first-step scale. The support enters the size
cutoff and the source disc (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVWeightedExceptionalTorus_le_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (W : CoefficientRgCompactLiquidWeightSet) (M a : ℝ) (hM : 0 < M) (ha : 0 < a) :
    ∃ dmax > 0, ∀ (C : FirstStepFamilyConstants) (dmin : ℝ), 0 < dmin →
      ∃ c ρ q : ℝ, 0 < c ∧ 0 < ρ ∧ 0 < q ∧
      ∀ᶠ β : ℝ in atTop, let G := F.slice β
      ∀ (hβ : β ∈ G.betaRange) (E : Finset CoefficientRgEdge), ∃ N : ℕ,
      ∀ (ξ : Ξ) (hξ : ξ ∈ G.parameterRange)
        (_cert : RGCoefficientSplitCertificate G β hβ ξ hξ)
        (w : LiquidHoneycombWeights), w ∈ W.weights →
      dmin ≤ C.scale → C.scale ≤ dmax →
      ∀ (T : RGTorusShape) (hT : T ∈ G.tori), N ≤ (T.scale : ℕ) →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → (∀ i, ‖y i‖ = 1) →
      ∀ {ι : Type*} (K : FirstStepFamilyData ι C) (m : ι)
        (fast : DressedDispersionSourceFastFamily)
        (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar),
        (∀ x, K.covariance.kernel m x = dressedSourceFastSpatialMatrixElement fast z x) →
        (sourceFastSetup fast z).mu = kasteleynSymbol w →
        (∀ k ∈ physicalMomentumFundamentalSquare,
          ‖movingFastCovarianceSymbol (sourceFastSetup fast z) k‖ ≤ M) →
      ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ ρ / ((E.card : ℝ) + 1) →
      let P := sourceFastSetup fast z
      let Aₜ := torusFirstStepProjectSources T E A
      (∑' i : HmsosSampledUVTorusTuple T E,
        if i ∈ (hmsosSampledUVRegularTorusSet T E a)ᶜ then
          ∑ U, ENNReal.ofReal (q ^ U.card *
            ‖(hmsosSampledUVTupleSource i.2 Aₜ - hmsosSampledUVTupleSource i.2 0) *
              hmsosSampledUVTupleCoefficient G β ξ T hT w y P i U‖)
        else 0) ≤ ENNReal.ofReal (Real.exp (-c * Real.sqrt (T.scale : ℝ))) := by
  obtain ⟨dmax, u, hdmax, hu, hchart⟩ :=
    hmsosSampledUVChartRoots_of_externalInputs F hparity hexistence W 1 M zero_le_one
  refine ⟨dmax, hdmax, ?_⟩
  intro C dmin hdmin
  obtain ⟨smax, η, hsmax, hη, _, _, hchart⟩ := hchart C
  obtain ⟨H, ρ, _, hρ, hchart⟩ := hchart dmin hdmin
  let q := min (Real.sqrt C.scale) (1 / Real.sqrt C.scale) / 3
  have hd : 0 < Real.sqrt C.scale := Real.sqrt_pos.2 C.scale_pos
  have hq : 0 < q := div_pos (lt_min hd (one_div_pos.mpr hd)) (by norm_num)
  have hq₃ : 3 * q = min (Real.sqrt C.scale) (1 / Real.sqrt C.scale) := by
    dsimp only [q]
    ring
  have hqw := hq₃.le.trans (min_le_left _ _)
  have hqb := hq₃.le.trans (min_le_right _ _)
  refine ⟨η * a, ρ, q, mul_pos hη ha, hρ, hq, ?_⟩
  filter_upwards [hchart] with β hchart
  intro G hβ E
  obtain ⟨N₀, hchart⟩ := hchart hβ
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((2 * (E.card : ℝ) / (η * a)) ^ 2)
  refine ⟨max N₀ N₁, ?_⟩
  intro ξ hξ cert w hw hdlo hdhi T hT hN y hy₀ hy ι K m fast z hcov hμ hfast A hA P Aₜ
  obtain ⟨chart, hdet, hfree, hbudget⟩ := hchart ξ hξ cert w hw 1 0 hdlo hdhi
    zero_le_one le_rfl le_rfl hsmax.le T hT ((le_max_left _ _).trans hN) y hy₀ hy K m fast z hcov
  let S := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let radius := ρ / ((E.card : ℝ) + 1)
  let R := torusFirstStepProjectSources T E (fun _ => (radius : ℂ))
  have hr : 0 ≤ radius := div_nonneg hρ.le (by positivity)
  have hR : ∀ e, ‖R e‖ ≤ ρ := by
    apply hmsosSampledUVProjectSources_norm_le T E ρ hρ.le _
    rw [pi_norm_le_iff_of_nonneg hr]
    exact fun _ => by simp [Complex.norm_real, Real.norm_of_nonneg hr]
  obtain ⟨hsymm, hroot⟩ := hbudget S R hR
  let R₀ (e : RGTorusEdgeOrbit T) :=
    ∑ x : E, if rgPlanarEdgeOrbit T (torusFirstStepSourceEdge x.val) = e then radius else 0
  have hprofile : (fun e => (R₀ e : ℂ)) = R := by
    funext e
    unfold R₀ R torusFirstStepProjectSources
    push_cast
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> rfl
  have hAₜ (e : RGTorusEdgeOrbit T) : ‖Aₜ e‖ ≤ R₀ e := by
    unfold Aₜ torusFirstStepProjectSources R₀
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    split_ifs
    · exact (norm_le_pi_norm A x).trans hA
    · simp
  let large := (hmsosSampledUVRegularTorusSet T E a)ᶜ
  have hlarge (i : HmsosSampledUVTorusTuple T E) (hi : i ∈ large) :
      2 * (a * (T.scale : ℝ)) ≤ ∑ v, ((torusFirstTreesInputSupport (i.2 v)).card : ℝ) := by
    apply torusFirstTrees_inputSupport_sum_ge_of_pattern i
    change ¬ (∀ v Q, i.2 v = Sum.inl Q → (rgTorusPatternSize Q : ℝ) < a * (T.scale : ℝ)) at hi
    push Not at hi
    exact hi
  simp only [mul_zero] at hsymm hroot
  have htuple (i : HmsosSampledUVTorusTuple T E) :=
    hmsosSampledUVWeightedTupleSum_le_of_chartBudgets w fast z hμ M u hM hu hfast
      G β hβ ξ hξ cert T hT y hy₀ hy chart hdet q hq.le hqw hqb (H ^ 2) (sq_nonneg H)
      hfree R i
  have htail := hmsosSampledUVWeightedSizeTail_le_of_rootedReserve G β ξ T hT w y P S R₀ q hq.le
    _ _ hsymm η hη.le 1 hroot (fun i => by simpa only [hprofile] using htuple i)
    (fun i => i ∈ large) (2 * (a * (T.scale : ℝ))) hlarge Aₜ
    (sampledUV_projectedSupport E A) hAₜ
  refine le_trans ?_ (htail.trans ?_)
  · apply le_of_eq
    apply tsum_congr
    intro i
    by_cases hi : i ∈ large
    · exact (ite_eq_left hi).trans (ite_eq_left hi).symm
    · exact (ite_eq_right hi).trans (ite_eq_right hi).symm
  have hcard : (rgTorusEdgeFamilySupport S).card ≤ 2 * E.card := by
    calc
      (rgTorusEdgeFamilySupport S).card ≤ S.card * 2 :=
        Finset.card_biUnion_le_card_mul S _ 2 (fun _ _ => Finset.card_le_two)
      _ ≤ E.card * 2 := Nat.mul_le_mul_right 2 Finset.card_image_le
      _ = 2 * E.card := Nat.mul_comm _ _
  have hN₂ : 1 ≤ (T.scale : ℝ) := by exact_mod_cast T.scale.property
  have hsqrt : Real.sqrt (T.scale : ℝ) ≤ (T.scale : ℝ) :=
    (Real.sqrt_le_left (by positivity)).2 (by
      rw [pow_two]
      exact le_mul_of_one_le_left (by positivity) hN₂)
  calc
    _ ≤ ENNReal.ofReal ((2 * (E.card : ℝ)) * Real.exp (-η * (2 * (a * (T.scale : ℝ))))) := by
      rw [one_mul, mul_comm (2 * (E.card : ℝ)), ENNReal.ofReal_mul (Real.exp_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ bot_le
      rw [show 2 * (E.card : ℝ) = ((2 * E.card : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast]
      exact_mod_cast hcard
    _ ≤ ENNReal.ofReal ((2 * (E.card : ℝ)) * Real.exp (-(2 * (η * a)) * Real.sqrt (T.scale : ℝ))) := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      rw [show -η * (2 * (a * (T.scale : ℝ))) = -(2 * (η * a)) * (T.scale : ℝ) by ring]
      exact mul_le_mul_of_nonpos_left hsqrt (neg_nonpos.mpr (by positivity))
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (hmsosSampledUVRate_absorb_of_size (mul_pos hη ha) (by positivity) (by positivity)
        (hN₁.trans (by exact_mod_cast (le_max_right N₀ N₁).trans hN)))

end TiltedIsing.Impl.Transfer

end
