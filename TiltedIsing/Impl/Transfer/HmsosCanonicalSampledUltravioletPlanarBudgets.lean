-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletPlanarMixed
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarUniform
import TiltedIsing.Impl.RG.FirstStepFamilyFreeUniform
import TiltedIsing.Impl.RG.FirstSourcesCanonicalCriterion
import Mathlib.Tactic

/-! # Uniform physical planar ultraviolet tails -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal Topology

private theorem sampledUVPlanarRootRatio_le_one {G v δ : ℝ}
    (hG : 0 ≤ G) (hv : 0 < v) (hδ : 0 ≤ δ) (hδsmall : δ ≤ 1 / 4)
    (hgap : δ * (16 * (G + 1)) ≤ v) :
    ENNReal.ofReal δ / (1 - 4 * (ENNReal.ofReal G * ENNReal.ofReal δ / ENNReal.ofReal v)) ≤ 1 := by
  have hsmall : 4 * (G * δ / v) ≤ 1 / 2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hv).mpr
    nlinarith [hgap, hδ]
  have hsmall' : 4 * (ENNReal.ofReal G * ENNReal.ofReal δ / ENNReal.ofReal v) ≤ (2 : ℝ≥0∞)⁻¹ := by
    have h := ENNReal.ofReal_le_ofReal hsmall
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos hv, ENNReal.ofReal_mul hG,
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    norm_num at h ⊢
    exact h
  have hden : (2 : ℝ≥0∞)⁻¹ ≤ 1 - 4 * (ENNReal.ofReal G * ENNReal.ofReal δ / ENNReal.ofReal v) := by
    calc
      _ = (1 : ℝ≥0∞) - 2⁻¹ := by norm_num
      _ ≤ _ := tsub_le_tsub_left hsmall' 1
  have hδ' : ENNReal.ofReal δ ≤ (2 : ℝ≥0∞)⁻¹ := by
    have hle : δ ≤ (1 : ℝ) / 2 := hδsmall.trans (by norm_num)
    simpa [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)] using ENNReal.ofReal_le_ofReal hle
  refine (ENNReal.div_le_div hδ' hden).trans_eq ?_
  rw [div_eq_mul_inv, inv_inv]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

set_option backward.isDefEq.respectTransparency false in
/-- The true planar mixed scalar is absolutely summable at the moving
fast member, with uniformly small omitted and colliding masses. A pressure floor fixes
the packing, rates and disc before temperature and the weight.
The support cardinality enters the lower torus size threshold.
The separate free vertex uses the ordinary two-slot Gram cost
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPlanarSummabilityAndTails_of_externalInputs
    [LinearOrder FieldOccurrence] (F : RGAdmissible (ℝ × ℝ))
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (p cutoff : ℝ) (hp : 0 < p) (hcutoff : 0 < cutoff) (C : FirstStepFamilyConstants) :
    ∃ (L : ℕ+) (packing : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (c r : ℝ),
      0 < c ∧ 0 < r ∧ ∀ᶠ β in atTop,
      ∀ (hβ : β ∈ F.betaRange) (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange)
        (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
        {ι : Type} (D : FirstStepFamilyData ι C), p ≤ freeDimerPressure D.weights →
      ∀ (member : ι) (sites : ℕ ≃ HexCoord) (E : Finset CoefficientRgEdge)
        (T : RGTorusShape) (_hT : T ∈ F.tori), (2 * (E.card : ℝ) / c) ^ 2 ≤ (T.scale : ℝ) →
      ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ r / ((E.card : ℝ) + 1) →
      let val := hmsosMovingFirstStepSourceSummand Q D L (packing D.weights) sites member E A ∅
      let rate := ENNReal.ofReal (Real.exp (-c * Real.sqrt (T.scale : ℝ)))
      Summable (fun i => ‖val i‖) ∧
      (∑' i : {i : hmsosSampledUVEmbeddedPlanarSet T E //
          i.val ∉ hmsosSampledUVSmallPlanarSet T E cutoff}, ENNReal.ofReal ‖val i.val.val‖) ≤ rate ∧
      (∑' i : ↥((hmsosSampledUVEmbeddedPlanarSet T E)ᶜ), ENNReal.ofReal ‖val i.val‖) ≤ rate := by
  have hsmall : firstStepFamilyExternalCostConstant C 0 * Real.sqrt C.scale ≤ p / 32 := by
    simpa [firstStepFamilyExternalCostConstant] using div_nonneg hp.le (by norm_num : (0 : ℝ) ≤ 32)
  obtain ⟨u, η₀, ε₀, hu, hη₀, hε₀, hmargin⟩ :=
    firstStepFamily_parameters_of_smallScale C p 0 hp hsmall
  obtain ⟨ε, R, L, hgain⟩ := planarVacuum_uniformFatGain hexistence
    (freeLiquidEntropyPressure_discharge_of_paritySignInput hparity) η₀ hη₀
  choose packed hgain using hgain
  obtain ⟨a, ha, haedge, hares, _⟩ := firstTreeSpatialExponent_exists C.rowExponent (p / 4)
    C.rowExponent_pos (by positivity)
  let c := min (a * cutoff) (a / (2 * Real.sqrt (6 * F.shapeConstant)))
  have hc : 0 < c := lt_min (mul_pos ha hcutoff) (div_pos ha (by positivity [F.shapeConstant_pos]))
  let thinConstant := firstStepFamilyThinConstant C 0 u
  let G := 8 * C.rowMass
  let v := p / 32
  let δ := min (1 / 4) (v / (16 * (G + 1)))
  let H := 12 * Real.exp (2 * (v + a)) * thinConstant ^ 2
  let r := min (min a 1) (δ / (2 * (H + 1)))
  have hv : 0 < v := by dsimp only [v]; positivity
  have hG : 0 < G := by dsimp only [G]; positivity [C.rowMass_pos]
  have hδ : 0 < δ := lt_min (by norm_num) (by dsimp only [v]; positivity)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hr : 0 < r := lt_min (lt_min ha one_pos) (by positivity)
  have hra : r ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hr₁ : r ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hHr : H * r ≤ δ / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (H + 1))).mp
      (min_le_right (min a 1) (δ / (2 * (H + 1))))
    nlinarith [hr.le]
  have hε : ∀ᶠ β in atTop, F.epsilon β < min ε.val ε₀ :=
    (tendsto_order.1 F.epsilon_tendsto_zero).2 _ (lt_min ε.property hε₀)
  have hR : ∀ᶠ β in atTop, 2 * R.val ≤ F.fatRadius β :=
    (tendsto_atTop.1 F.fatRadius_tendsto_top) _
  have hinteraction := firstTreeInputSupportActivity_small F (thinConstant * Real.exp (6 * a))
    (p / 2) (half_pos hp) (δ / 4) (by positivity)
  refine ⟨L, packed, c, r, hc, hr, ?_⟩
  filter_upwards [hε, hR, hinteraction] with β hε hR hinteraction
  intro hβ ξ hξ Q ι D hpw member sites E T hT hsize
  let M := packed D.weights
  obtain ⟨V, U, hgram, _⟩ := firstStepFamily_uniformGram D.covariance D.weights u hu member
  let twist : Fin 3 → ℂ := fun _ => 1
  have htwist : ∀ j, ‖twist j‖ = 1 := by simp [twist]
  have hfat (P : RGPlanarPattern) (hactive : Q.planarFatPart P ≠ 0) :
      (selectedPatchMatrix (firstTreeCanonicalInputData L M (P,true)).2.2 D.weights).det ≠ 0 ∧
      firstStepFamilyPaddedPatchEnvelope D member (firstTreeCanonicalInputData L M (P,true)).2.2 0
        (firstTreeCanonicalInputCoefficient Q D.weights twist (P,true)) V U ≤
          Real.exp ((-p / 2) * rgPlanarPatternSize P) := by
    obtain ⟨Q₀, hQ₀⟩ := rgPlanarLabelledCoefficient_bounds F β hβ ξ hξ
    have hcoeff := (hQ₀ D.weights twist htwist P).2
    rw [← (firstTreeSplitCertificate_planar_eq Q Q₀ P).2] at hcoeff
    have hF := firstNodePattern_isFat_of_fat F β hβ ξ hξ P
      (Q.planar_fat_support P hactive) ε R (hε.le.trans (min_le_left _ _)) (by linarith)
    obtain ⟨n, t, S, heq, hn, hdet, hcount⟩ := hgain D.weights (firstNodePattern P) hF
    have hsize : n = rgPlanarPatternSize P := hn.trans (firstNodePattern_card P)
    have hcount' : (Fintype.card S.dual.Residual : ℝ) ≤ η₀ * (2 * n) := by
      rw [← hn] at hcount
      nlinarith [mul_nonneg hη₀.le (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
    have hdet' : Real.exp ((p - η₀) * n) ≤ ‖(selectedPatchMatrix S D.weights).det‖ := by
      rw [← hn] at hdet
      exact (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (sub_le_sub_right hpw _) (Nat.cast_nonneg n))).trans hdet
    have hnonzero : (selectedPatchMatrix S D.weights).det ≠ 0 :=
      norm_pos_iff.mp ((Real.exp_pos _).trans_le hdet')
    have hcanonical : (selectedPatchMatrix (firstTreeCanonicalInputData L M (P,true)).2.2
        D.weights).det ≠ 0 := by
      let det := fun data : Σ n t, SelectedPatchSupport n t => (selectedPatchMatrix data.2.2 D.weights).det
      change det ⟨n, t, S⟩ ≠ 0 at hnonzero
      rw [heq] at hnonzero
      exact hnonzero
    refine ⟨hcanonical, ?_⟩
    apply firstStepFamilyCanonicalFatEnvelope_of_packed_bound Q L M D member twist 0 p V U P
    refine ⟨n, t, S, heq, hsize, ?_⟩
    have hb := firstStepFamilyPaddedPatchEnvelope_le_of_gram_and_gain D 0 le_rfl u hu member V U hgram
      n t S p η₀ (F.epsilon β) (firstTreeCanonicalInputCoefficient Q D.weights twist (P,true))
      hcount' (by
        simpa only [firstTreeCanonicalInputCoefficient, ite_true, rgPlanarPatternSupportFinset_card,
          ← hsize, Nat.cast_mul, Nat.cast_ofNat] using hcoeff) hdet'
    exact hb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (hmargin η₀ (F.epsilon β) hη₀.le le_rfl (hε.le.trans (min_le_right _ _))) (by positivity)))
  have hdet (r : FirstTreeCanonicalInput) (hr : firstTreeCanonicalInputCoefficient Q D.weights twist r ≠ 0) :
      (selectedPatchMatrix (firstTreeCanonicalInputData L M r).2.2 D.weights).det ≠ 0 := by
    rcases r with ⟨P, label⟩
    cases label
    · rw [firstTreeCanonicalInputData_thin_matrix]; simp
    · apply (hfat P ?_).1
      intro h
      exact hr (by simp [firstTreeCanonicalInputCoefficient, h])
  have hthin (P : RGPlanarPattern) :
      firstStepFamilyCanonicalNodeActivity Q L M D member twist a 0 V U (P,false) ≤
        firstTreeThinPatternActivity F β (thinConstant * Real.exp (6 * a)) P := by
    apply firstStepFamilyCanonicalThinActivity_le_of_envelope Q L M D member twist a 0 thinConstant V U P
    simpa only [mul_zero, thinConstant] using
      firstStepFamilyCanonicalThinEnvelope D F L M 0 u le_rfl hu member V U hgram β hβ ξ hξ Q twist htwist P
  have hfat' (P : RGPlanarPattern) :
      firstStepFamilyCanonicalNodeActivity Q L M D member twist a 0 V U (P,true) ≤
        firstTreeFatPatternActivity F β ξ (p / 2) P := by
    apply firstStepFamilyCanonicalFatActivity_le_of_envelope Q L M D member twist a 0 p V U hares P
    intro hactive
    simpa only [mul_zero] using (hfat P hactive).2
  let ρ := r / ((E.card : ℝ) + 1)
  have hρ : 0 ≤ ρ := div_nonneg hr.le (by positivity)
  have hρr : ρ ≤ r := div_le_self hr.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  let support := hmsosSampledUVPlanarInputSupport (E := E)
  let base : FirstSourceFiniteInput E → ℝ≥0∞ := Sum.elim
    (fun q => ENNReal.ofReal (Real.exp (r * rgPlanarPatternSize q.1) *
      firstStepFamilyPaddedPatchEnvelope D member (firstTreeCanonicalInputData L M q).2.2 0
        (firstTreeCanonicalInputCoefficient Q D.weights twist q) V U))
    (fun _ => ENNReal.ofReal (2 * r * thinConstant ^ 2))
  let activity q := ENNReal.ofReal (Real.exp (a * (support q).card)) * (2 * base q)
  let edge x y := firstStepFamilyEndpointEdges D (2 * a)
    (firstTreePatchVertexEquiv x) (firstTreePatchVertexEquiv y)
  let paint (A : CoefficientRgFiniteSource E) (e : HexVertex × HexVertex) : ℂ :=
    ∑ j : E, if torusFirstStepSourceEdge j.val = e then A j else 0
  have hpaint (A : CoefficientRgFiniteSource E) (hA : ‖A‖ ≤ ρ) (e) : ‖paint A e‖ ≤ r := by
    calc
      _ ≤ ∑ _ : E, ρ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
        split_ifs
        · exact (norm_le_pi_norm A j).trans hA
        · simpa using hρ)
      _ = (E.card : ℝ) * ρ := by simp [nsmul_eq_mul]
      _ ≤ ((E.card : ℝ) + 1) * ρ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hρ
      _ = r := by dsimp only [ρ]; rw [mul_comm, div_mul_cancel₀ _ (by positivity)]
  have hdetSource (A : CoefficientRgFiniteSource E) (_hA : ‖A‖ ≤ ρ)
      (q : FirstSourceFiniteInput E) (hq : hmsosSampledUVPlanarInputCoefficient Q D.weights E A q ≠ 0) :
      (selectedPatchMatrix (firstSourceCombinedData L M (firstSourceFiniteInputMap E q)).2.2 D.weights).det ≠ 0 :=
    firstSourceCombinedCoefficient_active_det Q L M D.weights twist (paint A) E
      (fun e => if h : e ∈ E then A ⟨e, h⟩ else 0) hdet _ hq
  have hbase (A : CoefficientRgFiniteSource E) (hA : ‖A‖ ≤ ρ) (q : FirstSourceFiniteInput E) :
      ENNReal.ofReal (firstStepFamilyPaddedPatchEnvelope D member
        (firstSourceCombinedData L M (firstSourceFiniteInputMap E q)).2.2 0
        (hmsosSampledUVPlanarInputCoefficient Q D.weights E A q) V U) ≤ base q := by
    cases q with
    | inl q =>
      let ν := rgPlanarPatternSourceMultiplier q.1 (paint A)
      let z := firstTreeCanonicalInputCoefficient Q D.weights twist q
      let S := (firstTreeCanonicalInputData L M q).2.2
      let cost := firstStepFamilyPaddedPatchEnvelope D member S 0 z V U
      have hcost : 0 ≤ cost :=
        firstStepFamilyPaddedPatchEnvelope_nonneg D member S 0 le_rfl z V U
      have hν : ‖ν‖ ≤ Real.exp (r * rgPlanarPatternSize q.1) := by
        unfold ν rgPlanarPatternSourceMultiplier
        rw [norm_prod, ← rgPlanarPatternEdges_card q.1]
        calc
          _ ≤ ∏ _ ∈ rgPlanarPatternEdges q.1, Real.exp r := by
            apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            intro e _
            exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hpaint A hA e))
          _ = _ := by rw [Finset.prod_const, ← Real.exp_nat_mul, mul_comm r]
      change ENNReal.ofReal (firstStepFamilyPaddedPatchEnvelope D member S 0 (ν * z) V U) ≤
        ENNReal.ofReal (Real.exp (r * rgPlanarPatternSize q.1) * cost)
      have he : firstStepFamilyPaddedPatchEnvelope D member S 0 (ν * z) V U = ‖ν‖ * cost := by
        simp only [cost, firstStepFamilyPaddedPatchEnvelope, mul_div_assoc, norm_mul, mul_assoc]
      rw [he]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hν hcost)
    | inr e =>
      let Af (j : FirstSourceEdge) := if h : j ∈ E then A ⟨j,h⟩ else 0
      let z := firstSourceFreeCoefficient D.weights twist Af e.val
      have hz : ‖z‖ ≤ 2 * r :=
        firstSourceFreeCoefficient_norm_le D.weights twist htwist Af r hr₁ e.val (by
          simpa only [Af, dite_eq_left e.property] using ((norm_le_pi_norm A e).trans hA).trans hρr)
      have hfree := firstStepFamilySourceFreePatch_envelope_le D member 0 (3 * C.ordinaryMass) u
        le_rfl V U hgram e.val z
      change ENNReal.ofReal (firstStepFamilyPaddedPatchEnvelope D member (firstSourceFreePatch e.val) 0
        (hmsosSampledUVPlanarInputCoefficient Q D.weights E A (.inr e)) V U) ≤ _
      rw [show hmsosSampledUVPlanarInputCoefficient Q D.weights E A (.inr e) = z by
        simp [hmsosSampledUVPlanarInputCoefficient, firstSourceFiniteInputMap, firstSourceCombinedCoefficient,
          e.property, z, Af, twist]]
      apply ENNReal.ofReal_le_ofReal
      exact hfree.trans (mul_le_mul hz (firstStepFamilySourceFreeCost_le D member 0 u le_rfl hu)
        (firstStepFamilySourceFreeCost_nonneg D member 0 (3 * C.ordinaryMass) u le_rfl) (by positivity))
  letI decEqPhysicalVertex : DecidableEq HexVertex := Classical.decEq _
  let canonical := firstStepFamilyCanonicalNodeActivity Q L M D member twist a 0 V U
  let maj := firstTreeInputPatternActivity F β (thinConstant * Real.exp (6 * a)) ξ (p / 2)
  let weight := TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (V := HexVertex)
  have hcanonical (q : FirstTreeCanonicalInput) :
      activity (.inl q) ≤ 2 * canonical q := by
    let d := (rgPlanarPatternSize q.1 : ℝ)
    let K := firstStepFamilyPaddedPatchEnvelope D member (firstTreeCanonicalInputData L M q).2.2 0
      (firstTreeCanonicalInputCoefficient Q D.weights twist q) V U
    have hK := firstStepFamilyPaddedPatchEnvelope_nonneg D member
      (firstTreeCanonicalInputData L M q).2.2 0 le_rfl (firstTreeCanonicalInputCoefficient Q D.weights twist q) V U
    have hn : (support (Sum.inl q)).card = 2 * rgPlanarPatternSize q.1 :=
      rgPlanarPatternSupportFinset_card q.1
    change ENNReal.ofReal (Real.exp (a * (support (.inl q)).card)) *
      (2 * ENNReal.ofReal (Real.exp (r * d) * K)) ≤ 2 * canonical q
    rw [hn, mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ bot_le
    unfold canonical firstStepFamilyCanonicalNodeActivity
    simp only [mul_zero]
    apply ENNReal.ofReal_le_ofReal
    change Real.exp (a * ((2 * rgPlanarPatternSize q.1 : ℕ) : ℝ)) * (Real.exp (r * d) * K) ≤
      K * Real.exp (12 * a * d)
    rw [← mul_assoc, ← Real.exp_add, mul_comm K]
    apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hK
    push_cast
    change a * (2 * d) + r * d ≤ 12 * a * d
    have hd : 0 ≤ d := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hra hd, mul_nonneg ha.le hd]
  have hinteraction (x : HexVertex) :
      (∑' q : FirstTreeCanonicalInput, if x ∈ support (.inl q) then
        activity (.inl q) * weight (support (.inl q)) else 0) ≤ ENNReal.ofReal (δ / 2) := by
    have hraw := hinteraction hβ ξ hξ x
    have he : p / 2 / 16 = v := by dsimp only [v]; ring
    rw [he, ← firstTreeInputPatternActivity_pushforward, firstTreeSupportActivity_rooted_sum] at hraw
    have hlocal (q : FirstTreeCanonicalInput) : canonical q ≤
        (if q.2 then firstTreeFatPatternActivity F β ξ (p / 2) q.1
        else firstTreeThinPatternActivity F β (thinConstant * Real.exp (6 * a)) q.1) := by
      rcases q with ⟨P, b⟩
      cases b
      · exact hthin P
      · exact hfat' P
    calc
      _ ≤ ∑' q : FirstTreeCanonicalInput, 2 *
          (if x ∈ rgPlanarPatternSupportFinset q.1 then
            (if q.2 then firstTreeFatPatternActivity F β ξ (p / 2) q.1
              else firstTreeThinPatternActivity F β (thinConstant * Real.exp (6 * a)) q.1) *
              weight (rgPlanarPatternSupportFinset q.1) else 0) := by
        apply ENNReal.tsum_le_tsum
        intro q
        change (if x ∈ rgPlanarPatternSupportFinset q.1 then
          activity (.inl q) * weight (rgPlanarPatternSupportFinset q.1) else 0) ≤ _
        by_cases hx : x ∈ rgPlanarPatternSupportFinset q.1
        · rw [ite_eq_left hx, ite_eq_left hx, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right ((hcanonical q).trans (mul_le_mul_of_nonneg_left (hlocal q) bot_le)) bot_le
        · simp only [ite_eq_right hx, mul_zero, le_refl]
      _ = 2 * ∑' P : RGPlanarPattern, if x ∈ rgPlanarPatternSupportFinset P then
          maj P * weight (rgPlanarPatternSupportFinset P) else 0 := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        rw [ENNReal.tsum_prod']
        apply tsum_congr
        intro P
        rw [tsum_fintype, Fintype.sum_bool]
        simp only [maj, firstTreeInputPatternActivity, Bool.false_eq_true, ite_false, ite_true, add_mul]
        by_cases hx : x ∈ rgPlanarPatternSupportFinset P <;>
          simp only [hx, ite_true, ite_false, zero_add, add_comm]
      _ ≤ 2 * ENNReal.ofReal (δ / 4) := mul_le_mul_of_nonneg_left hraw bot_le
      _ = _ := by
        rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
  have hfree (x : HexVertex) :
      (∑' e : E, if x ∈ support (.inr e) then
        activity (.inr e) * weight (support (.inr e)) else 0) ≤ ENNReal.ofReal (δ / 2) := by
    let Fₑ := E.filter fun e => x ∈ firstSourceFreeSupport e
    let cost := Real.exp (2 * a) * (4 * r * thinConstant ^ 2) * Real.exp (2 * v)
    have he (e : E) : activity (.inr e) * weight (support (.inr e)) = ENNReal.ofReal cost := by
      dsimp only [activity, support, hmsosSampledUVPlanarInputSupport, base, weight, Sum.elim_inr, cost]
      rw [firstTreeExpWeight_ofReal v hv.le, firstSourceFreeSupport_card]
      simp only [Nat.cast_ofNat]
      rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring_nf
    calc
      _ = ∑ e ∈ E, if x ∈ firstSourceFreeSupport e then ENNReal.ofReal cost else 0 := by
        rw [tsum_fintype]
        have hmem (e : E) : x ∈ support (.inr e) ↔ x ∈ firstSourceFreeSupport e.val := Iff.rfl
        simp only [he, hmem]
        exact Finset.sum_attach E (fun e => if x ∈ firstSourceFreeSupport e then ENNReal.ofReal cost else 0)
      _ = (Fₑ.card : ℝ≥0∞) * ENNReal.ofReal cost := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (H * r) := by
        have hcard : Fₑ.card ≤ 3 := by
          convert firstSourceFreeSupport_incident_card E x using 1
          apply congrArg Finset.card
          ext e
          simp only [Fₑ, Finset.mem_filter]
        have hcard' : (Fₑ.card : ℝ≥0∞) ≤ 3 := by exact_mod_cast hcard
        refine (mul_le_mul_of_nonneg_right hcard' bot_le).trans_eq ?_
        rw [← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        unfold cost H
        rw [show 2 * (v + a) = 2 * v + 2 * a by ring, Real.exp_add]
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal hHr
  have hweighted (x : HexVertex) :
      (∑' q : FirstSourceFiniteInput E, if x ∈ support q then activity q * weight (support q) else 0)
        ≤ ENNReal.ofReal δ := by
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    exact (add_le_add (hinteraction x) (hfree x)).trans_eq (by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring)
  have hrow (x : HexVertex) : (∑' y, edge x y) ≤ ENNReal.ofReal G :=
    (firstTreePatchVertexEquiv.tsum_eq
      (fun y => firstStepFamilyEndpointEdges D (2 * a) (firstTreePatchVertexEquiv x) y)).le.trans
      (firstStepFamilyEndpointEdges_row_le D (2 * a) haedge (firstTreePatchVertexEquiv x))
  have hδsmall : δ ≤ 1 / 4 := min_le_left _ _
  have hgap : δ * (16 * (G + 1)) ≤ v :=
    (le_div_iff₀ (by positivity : 0 < 16 * (G + 1))).mp (min_le_right _ _)
  have hroot (x : HexVertex) : firstTreePatternSeries support activity edge x ≤ 1 :=
    (firstTreePatternSeries_bound support activity edge v hv (ENNReal.ofReal G)
      (ENNReal.ofReal δ) hrow hweighted x).trans
        (sampledUVPlanarRootRatio_le_one hG.le hv hδ.le hδsmall hgap)
  have hsize' : ((1 : ℝ) * (2 * (E.card : ℝ)) / c) ^ 2 ≤ (T.scale : ℝ) := by
    simpa only [one_mul] using hsize
  exact hmsosSampledUVPlanarSummabilityAndTails_of_gram_and_rootedReserve Q hT D L M sites member E
    ρ a cutoff c 1 hρ ha hcutoff hc zero_le_one hsize'
    (min_le_left _ _) (min_le_right _ _) (3 * C.ordinaryMass) u V U hgram base hdetSource hbase
    (by simpa only [ENNReal.ofReal_one] using hroot)

end TiltedIsing.Impl.Transfer

end
