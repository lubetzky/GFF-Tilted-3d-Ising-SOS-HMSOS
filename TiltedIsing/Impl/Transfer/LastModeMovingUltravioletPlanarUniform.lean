-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarTail
import TiltedIsing.Impl.RG.FirstStepFamilyDomination
import TiltedIsing.Impl.RG.FirstIntegrationAnchoredFatGain
import TiltedIsing.Impl.RG.TorusEntropyPatchesNode
import TiltedIsing.Impl.RG.BulkFirstStepRates
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarChart
import TiltedIsing.Impl.Transfer.WitnessFirstStepCompactPressure
import Mathlib.Tactic

/-! # Compact-uniform planar ultraviolet vacuum estimate -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Grassmann Filter
open scoped Classical ENNReal Topology

/-- The anchored planar packing scale and determinant reserve are uniform
over liquid weights (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem planarVacuum_uniformFatGain
    (hexistence : FreeLiquidLawExistenceInput) (hpressure : FreeLiquidEntropyPressureInput)
    (η : ℝ) (hη : 0 < η) :
    ∃ ε R : {r : ℝ // 0 < r}, ∃ L : ℕ+, ∀ w : LiquidHoneycombWeights,
      ∃ T : Dimers.PlaneHoneycombMatching,
      ∀ P : SelectedPatchPattern, IsFat (coveredRegion (P.tiles : Set _)) ε R →
        ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
          (⟨n,t,S⟩ : Σ n t, SelectedPatchSupport n t) = firstIntegrationCanonicalData L P T ∧
          n = P.edges.card ∧
          Real.exp ((freeDimerPressure w - η) * P.edges.card) ≤ ‖(selectedPatchMatrix S w).det‖ ∧
          (Fintype.card S.dual.Residual : ℝ) ≤ η * P.edges.card := by
  let pmax := Real.log 2
  let γ := min η (η / (pmax + 1))
  have hmax : 0 ≤ pmax := Real.log_nonneg (by norm_num)
  have hγ : 0 < γ := lt_min hη (div_pos hη (by positivity))
  have hγη : γ ≤ η := min_le_left _ _
  have hγp : γ * (pmax + 1) ≤ η :=
    (le_div_iff₀ (by positivity : 0 < pmax + 1)).mp (min_le_right _ _)
  obtain ⟨L₀, hL₀⟩ := firstIntegrationGridData_estimates_of_externalInputs hexistence hpressure
    (η / 2) (by positivity)
  obtain ⟨l, hl⟩ := exists_nat_gt (max (L₀ : ℝ) (32 / η))
  have hlpos : 0 < l := by
    have hp := lt_of_le_of_lt (le_max_right (L₀ : ℝ) (32 / η)) hl
    have hpos : (0 : ℝ) < l := lt_trans (div_pos (by norm_num) hη) hp
    exact_mod_cast hpos
  let L : ℕ+ := ⟨l, hlpos⟩
  have hL : (0 : ℝ) < L := by exact_mod_cast L.pos
  have hLge : L₀ ≤ L := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hl).le
  have hLη : 32 ≤ η * (L : ℝ) := by
    have h := (div_lt_iff₀ hη).mp (lt_of_le_of_lt (le_max_right (L₀ : ℝ) (32 / η)) hl)
    change 32 ≤ η * (l : ℝ)
    nlinarith
  obtain ⟨ε, R, hcov⟩ := firstIntegration_grid_coverage_parameters γ hγ L
  refine ⟨ε, R, L, ?_⟩
  intro w
  obtain ⟨T, hT⟩ := hL₀ L hLge w
  refine ⟨T, ?_⟩
  intro P₀ hfat₀
  let P := firstIntegrationRecenter P₀
  let o : HexCoord := 0
  have hfat : IsFat (coveredRegion (P.tiles : Set _)) ε R :=
    firstIntegrationPattern_translate_fat P₀ (-firstIntegrationSupportOrigin P₀) ε R hfat₀
  let p := freeDimerPressure w
  have hp : 0 ≤ p := (fatPatternPositivePressure w).2.le
  have hpl : p ≤ pmax := freeDimerPressure_le_log_two w
  let V := selectedPatchAmbientVertices P.black P.white
  let Q := selectedPatchCompleteGrid L o V
  let a : ℝ := (L : ℝ) ^ 2 * Q.card
  let d : ℝ := P.edges.card - a
  have hgrid := hcov P o hfat
  rw [selectedPatchPattern_triangleSupport] at hgrid
  have hdef := firstIntegration_grid_deficit_identity L P o
  change ((V \ Q.biUnion (selectedPatchGridSquare L o)).card : ℝ) = 2 * d at hdef
  change ((V \ Q.biUnion (selectedPatchGridSquare L o)).card : ℝ) ≤ γ * P.edges.card at hgrid
  have hd : 0 ≤ d := by
    have h : (0 : ℝ) ≤ (V \ Q.biUnion (selectedPatchGridSquare L o)).card := Nat.cast_nonneg _
    linarith
  have hmiss : d ≤ γ / 2 * P.edges.card := by linarith
  have ha : a ≤ P.edges.card := by dsimp [d] at hd; linarith
  have hcost : p * d ≤ η / 2 * P.edges.card := by
    have h₁ := mul_le_mul_of_nonneg_left hmiss hp
    have h₂ := mul_le_mul_of_nonneg_right hγp (Nat.cast_nonneg P.edges.card : (0 : ℝ) ≤ P.edges.card)
    have h₃ := mul_le_mul_of_nonneg_right hpl hγ.le
    have h₄ := mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg P.edges.card : (0 : ℝ) ≤ P.edges.card)
    have h₅ := mul_nonneg hγ.le (Nat.cast_nonneg P.edges.card : (0 : ℝ) ≤ P.edges.card)
    nlinarith
  have hexponent : (p - η) * P.edges.card ≤ (p - η / 2) * a := by
    have hδ := mul_le_mul_of_nonneg_left ha (show 0 ≤ η / 2 by positivity)
    dsimp [d] at hcost
    nlinarith
  have hb : 16 * (L : ℝ) * Q.card ≤ η / 2 * P.edges.card := by
    have hm := mul_le_mul_of_nonneg_right hLη
      (mul_nonneg hL.le (Nat.cast_nonneg Q.card : (0 : ℝ) ≤ Q.card))
    have hn := mul_le_mul_of_nonneg_left ha hη.le
    dsimp [a] at hn
    nlinarith
  obtain ⟨n, t, S, hcanonical, hn, _, _, _, hdet, _, hrwhite⟩ := hT o P.black P.white
    ((selectedPatchPattern_black_card P).trans (selectedPatchPattern_white_card P).symm)
  have hg : Real.exp ((freeDimerPressure w - η) * P.edges.card) ≤ ‖(selectedPatchMatrix S w).det‖ := by
    apply (Real.exp_le_exp.mpr hexponent).trans
    simpa only [p, a, Q, V, mul_assoc] using hdet
  have hres : (Fintype.card S.dual.Residual : ℝ) ≤ η * P.edges.card := by
    rw [selectedPatchPattern_black_card] at hrwhite
    change (Fintype.card S.dual.Residual : ℝ) ≤ P.edges.card - a + 16 * (L : ℝ) * Q.card at hrwhite
    have hm := mul_le_mul_of_nonneg_right hγη (Nat.cast_nonneg P.edges.card : (0 : ℝ) ≤ P.edges.card)
    dsimp [d] at hmiss
    nlinarith
  let origin := firstIntegrationSupportOrigin P₀
  have hc : P.edges.card = P₀.edges.card := firstIntegrationPattern_translate_card P₀ (-origin)
  refine ⟨n, t, S.translate origin, ?_, hn.trans ((selectedPatchPattern_black_card P).trans hc), ?_, ?_⟩
  · change firstIntegrationDataTranslate origin ⟨n, t, S⟩ = _
    rw [hcanonical]
    rfl
  · simpa only [selectedPatchMatrix_translate, hc] using hg
  · simpa only [firstIntegrationSupport_dual_translate, selectedPatch_residual_card_translate, hc]
      using hres

/-- A row bound gives one rooted pattern-series rate for every edge kernel
with that bound. -/
theorem planarVacuum_patternSeries_rate_uniform
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (K pressure : ℝ) (hP : 0 < pressure)
    (G : ℝ) (hG : 0 < G) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      β ∈ F.betaRange → ∀ ξ : Ξ, ξ ∈ F.parameterRange →
      ∀ (k : HexVertex → HexVertex → ℝ≥0∞), (∀ x, (∑' y, k x y) ≤ ENNReal.ofReal G) →
      ∀ x : HexVertex,
        firstTreePatternSeries
          (fun P => (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv)
          (firstTreeInputPatternActivity F β K ξ pressure) k x ≤
          ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2/5))) := by
  obtain ⟨C,c,hC,hc,hinput⟩ := firstTreeInputSupportActivity_rate F K pressure hP
  let u := pressure/16
  let δ (β : ℝ) := C * Real.exp (-c * Real.rpow β (2/5))
  have hu : 0 < u := by dsimp [u]; positivity
  have hsmall : ∀ᶠ β : ℝ in atTop, δ β < u/(8*(G+1)) :=
    (firstBulkRate_tendsto_zero C c hc).eventually
      (gt_mem_nhds (show 0 < u/(8*(G+1)) by positivity))
  refine ⟨2*C,c,by positivity,hc,?_⟩
  filter_upwards [hinput,hsmall] with β hb hβsmall
  intro hβ ξ hξ k hrow x
  let k' := fun x y => k (firstTreePatchVertexEquiv x) (firstTreePatchVertexEquiv y)
  have hrow' (x : HexVertex) : (∑' y, k' x y) ≤ ENNReal.ofReal G := by
    exact (firstTreePatchVertexEquiv.tsum_eq (fun y => k (firstTreePatchVertexEquiv x) y)).le.trans
      (hrow (firstTreePatchVertexEquiv x))
  rw [firstTreePatternSeries_image, firstTreePatternSeries_eq_supportSeries,
    firstTreeInputPatternActivity_pushforward]
  have hd : 0 ≤ δ β := by dsimp [δ]; positivity
  have hδ : 4*(G*δ β/u) ≤ 1/2 := by
    have hprod := (lt_div_iff₀ (show 0 < 8*(G+1) by positivity)).mp hβsmall
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hu).mpr
    nlinarith
  have hq : 4*(ENNReal.ofReal G*ENNReal.ofReal (δ β)/ENNReal.ofReal u) ≤ (2 : ℝ≥0∞)⁻¹ := by
    have he := ENNReal.ofReal_le_ofReal hδ
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_div_of_pos hu,
      ENNReal.ofReal_mul hG.le, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)] at he
    norm_num at he ⊢
    exact he
  unfold firstTreeLabelledSupportSeries
  calc
    _ ≤ ∑' r : ℕ, ENNReal.ofReal (δ β)*
        (4*(ENNReal.ofReal G*ENNReal.ofReal (δ β)/ENNReal.ofReal u))^r :=
      ENNReal.tsum_le_tsum (fun r => firstTreeLabelledSupportOrder_bound r _ _ u hu _ _
        hrow' (hb hβ ξ hξ) (firstTreePatchVertexEquiv.symm x))
    _ ≤ ∑' r : ℕ, ENNReal.ofReal (δ β)*((2 : ℝ≥0∞)⁻¹)^r :=
      ENNReal.tsum_le_tsum (fun r => mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (a := 4*(ENNReal.ofReal G*ENNReal.ofReal (δ β)/ENNReal.ofReal u))
        (b := (2 : ℝ≥0∞)⁻¹) (by positivity) hq r) bot_le)
    _ = 2 * ENNReal.ofReal (δ β) := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_comm]
    _ = _ := by
      rw [← show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp [δ]
      rw [mul_assoc]

/-- The actual rooted moving planar ultraviolet vacuum has a common temperature
rate and size reserve. At a fixed numerical first-step class the pressure floor
allows the same Gram parameter, packing scale, and temperature threshold across
weights. Patch-choice independence gives the estimate for any enumeration
used to express the same density (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingPlanarVacuum_uniform_of_pressureFloor
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (p : ℝ) (hp : 0 < p) (C : FirstStepFamilyConstants) :
    ∃ B rate η : ℝ,
      0 < B ∧ 0 < rate ∧ 0 < η ∧ ∀ᶠ β : ℝ in atTop,
        ∀ hβ : β ∈ A.betaRange, ∀ ξ (hξ : ξ ∈ A.parameterRange),
          ∀ (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
            {ι : Type*} (D : FirstStepFamilyData ι C), p ≤ freeDimerPressure D.weights →
            ∀ (member : ι) (x : HexCoord) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching),
            let term := lastMode_movingPlanarVacuumRootTerm Q L M D member x
            Summable (fun i => ‖term i‖) ∧
              ‖∑' i, term i‖ ≤ B * Real.exp (-rate * Real.rpow β (2 / 5)) ∧
              ∀ H : ℝ, (∑' i, if H ≤ ∑ j, (2 * (rgPlanarPatternSize (i.2 j).1 : ℝ)) then
                ENNReal.ofReal ‖term i‖ else 0) ≤
                  ENNReal.ofReal (Real.exp (-η * H) * (B * Real.exp (-rate * Real.rpow β (2 / 5)))) := by
  have hsmall : firstStepFamilyExternalCostConstant C 0 * Real.sqrt C.scale ≤ p / 32 := by
    simpa [firstStepFamilyExternalCostConstant] using div_nonneg hp.le (by norm_num : (0 : ℝ) ≤ 32)
  obtain ⟨u, η₀, ε₀, hu, hη₀, hε₀, hmargin⟩ :=
    firstStepFamily_parameters_of_smallScale C p 0 hp hsmall
  obtain ⟨ε, R, L, hgain⟩ := planarVacuum_uniformFatGain hexistence
    (freeLiquidEntropyPressure_discharge_of_paritySignInput hparity) η₀ hη₀
  choose packed hgain using hgain
  obtain ⟨a, ha, haedge, hares, _⟩ := firstTreeSpatialExponent_exists C.rowExponent (p / 4)
    C.rowExponent_pos (by positivity)
  let thinConstant := firstStepFamilyThinConstant C 0 u
  obtain ⟨B, rate, hB, hrate, hbound⟩ :=
    planarVacuum_patternSeries_rate_uniform A (thinConstant * Real.exp (6 * a)) (p / 2)
      (half_pos hp) (8 * C.rowMass) (by positivity [C.rowMass_pos])
  have ha' : 0 ≤ a / 2 := by positivity
  have hη : 0 < 3 * a := by positivity
  have hε : ∀ᶠ β in atTop, A.epsilon β < min ε.val ε₀ :=
    (tendsto_order.1 A.epsilon_tendsto_zero).2 _ (lt_min ε.property hε₀)
  have hR : ∀ᶠ β in atTop, 2 * R.val ≤ A.fatRadius β :=
    (tendsto_atTop.1 A.fatRadius_tendsto_top) _
  refine ⟨2 * B, rate, 3 * a, by positivity, hrate, hη, ?_⟩
  filter_upwards [hε, hR, hbound] with β hε hR hbound
  intro hβ ξ hξ Q ι D hpw member x L' M' term
  let T := packed D.weights
  have hterm (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
      term i = lastMode_movingPlanarVacuumRootTerm Q L T D member x i :=
    lastMode_movingPlanarVacuumRootTerm_eq_of_patchChoice Q L' L M' T D member x i
  simp_rw [hterm]
  let k := firstStepFamilyEndpointEdges D (2 * a)
  obtain ⟨V, U, hgram, _⟩ := firstStepFamily_uniformGram D.covariance D.weights u hu member
  let twist : Fin 3 → ℂ := fun _ => 1
  have htwist : ∀ r, ‖twist r‖ = 1 := by simp [twist]
  have hfat (P : RGPlanarPattern) (hactive : Q.planarFatPart P ≠ 0) :
      (selectedPatchMatrix (firstTreeCanonicalInputData L T (P,true)).2.2 D.weights).det ≠ 0 ∧
      firstStepFamilyPaddedPatchEnvelope D member (firstTreeCanonicalInputData L T (P,true)).2.2 0
        (firstTreeCanonicalInputCoefficient Q D.weights twist (P,true)) V U ≤
          Real.exp ((-p / 2) * rgPlanarPatternSize P) := by
    obtain ⟨Q₀, hQ₀⟩ := rgPlanarLabelledCoefficient_bounds A β hβ ξ hξ
    have hcoeff := (hQ₀ D.weights twist htwist P).2
    rw [← (firstTreeSplitCertificate_planar_eq Q Q₀ P).2] at hcoeff
    have hF := firstNodePattern_isFat_of_fat A β hβ ξ hξ P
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
    have hcanonical : (selectedPatchMatrix (firstTreeCanonicalInputData L T (P,true)).2.2
        D.weights).det ≠ 0 := by
      let det := fun data : Σ n t, SelectedPatchSupport n t => (selectedPatchMatrix data.2.2 D.weights).det
      change det ⟨n, t, S⟩ ≠ 0 at hnonzero
      rw [heq] at hnonzero
      exact hnonzero
    refine ⟨hcanonical, ?_⟩
    apply firstStepFamilyCanonicalFatEnvelope_of_packed_bound Q L T D member twist 0 p V U P
    refine ⟨n, t, S, heq, hsize, ?_⟩
    have hb := firstStepFamilyPaddedPatchEnvelope_le_of_gram_and_gain D 0 le_rfl u hu member V U hgram
      n t S p η₀ (A.epsilon β) (firstTreeCanonicalInputCoefficient Q D.weights twist (P,true))
      hcount' (by
        simpa only [firstTreeCanonicalInputCoefficient, ite_true, rgPlanarPatternSupportFinset_card,
          ← hsize, Nat.cast_mul, Nat.cast_ofNat] using hcoeff) hdet'
    exact hb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (hmargin η₀ (A.epsilon β) hη₀.le le_rfl (hε.le.trans (min_le_right _ _))) (by positivity)))
  have hdet (r : FirstTreeCanonicalInput) (hr : firstTreeCanonicalInputCoefficient Q D.weights twist r ≠ 0) :
      (selectedPatchMatrix (firstTreeCanonicalInputData L T r).2.2 D.weights).det ≠ 0 := by
    rcases r with ⟨P, label⟩
    cases label
    · rw [firstTreeCanonicalInputData_thin_matrix]; simp
    · apply (hfat P ?_).1
      intro h
      exact hr (by simp [firstTreeCanonicalInputCoefficient, h])
  have hthin (P : RGPlanarPattern) :
      firstStepFamilyCanonicalNodeActivity Q L T D member twist a 0 V U (P,false) ≤
        firstTreeThinPatternActivity A β (thinConstant * Real.exp (6 * a)) P := by
    apply firstStepFamilyCanonicalThinActivity_le_of_envelope Q L T D member twist a 0 thinConstant V U P
    simpa only [mul_zero, thinConstant] using
      firstStepFamilyCanonicalThinEnvelope D A L T 0 u le_rfl hu member V U hgram β hβ ξ hξ Q twist htwist P
  have hfat' (P : RGPlanarPattern) :
      firstStepFamilyCanonicalNodeActivity Q L T D member twist a 0 V U (P,true) ≤
        firstTreeFatPatternActivity A β ξ (p / 2) P := by
    apply firstStepFamilyCanonicalFatActivity_le_of_envelope Q L T D member twist a 0 p V U hares P
    intro hactive
    simpa only [mul_zero] using (hfat P hactive).2
  let δ := ENNReal.ofReal (B * Real.exp (-rate * Real.rpow β (2 / 5)))
  have hroot (y : HexVertex) :=
    (firstTreeCanonicalPatternSeries_le
      (firstStepFamilyCanonicalNodeActivity Q L T D member twist a 0 V U)
      A β (thinConstant * Real.exp (6 * a)) ξ (p / 2) hthin hfat' k y).trans
        (hbound hβ ξ hξ k (firstStepFamilyEndpointEdges_row_le D (2 * a) haedge) y)
  have hedge (x y : HexVertex) : firstStepFamilyEndpointEdges D (2 * (a / 2)) x y ≤ k x y := by
    have hweight (z : HexCoord) :
        firstIntegrationTreeSpatialWeight (2 * (a / 2)) z ≤ firstIntegrationTreeSpatialWeight (2 * a) z := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have h (z : HexCoord) :
        ENNReal.ofReal (firstIntegrationTreeSpatialWeight (2 * (a / 2)) z * D.envelope z) ≤
          ENNReal.ofReal (firstIntegrationTreeSpatialWeight (2 * a) z * D.envelope z) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hweight z) (D.envelope_nonneg z))
    exact mul_le_mul_of_nonneg_left (add_le_add (h _) (h _)) bot_le
  have h := lastMode_movingPlanarVacuum_summable_of_rootedBound Q L T D member a 0 ha.le le_rfl
    (3 * C.ordinaryMass) u V U hgram hdet δ ENNReal.ofReal_ne_top hroot x
  refine ⟨h.1, h.2.trans_eq ?_, ?_⟩
  · rw [show δ.toReal = B * Real.exp (-rate * Real.rpow β (2 / 5)) from
      ENNReal.toReal_ofReal (by positivity)]
    ring
  intro H
  let support (p : FirstTreeCanonicalInput) :=
    (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv
  let activity (b : ℝ) := firstStepFamilyCanonicalNodeActivity Q L T D member twist b 0 V U
  have hsize (p : FirstTreeCanonicalInput) : ((support p).card : ℝ) = 2 * (rgPlanarPatternSize p.1 : ℝ) := by
    dsimp only [support]
    rw [Finset.card_image_of_injective _ firstTreePatchVertexEquiv.injective, rgPlanarPatternSupportFinset_card]
    push_cast
    rfl
  have hreserve (p : FirstTreeCanonicalInput) :
      ENNReal.ofReal (Real.exp (3 * a * (support p).card)) * activity (a / 2) p = activity a p := by
    dsimp only [activity, firstStepFamilyCanonicalNodeActivity]
    rw [hsize, ← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_left_comm, ← Real.exp_add]
    rw [show 3 * a * (2 * (rgPlanarPatternSize p.1 : ℝ)) + 12 * (a / 2) *
      (rgPlanarPatternSize p.1 : ℝ) = 12 * a * (rgPlanarPatternSize p.1 : ℝ) by ring]
  have hroot' (y : HexVertex) :
      firstTreePatternSeries support
        (fun p => ENNReal.ofReal (Real.exp (3 * a * (support p).card)) * activity (a / 2) p)
        (firstStepFamilyEndpointEdges D (2 * (a / 2))) y ≤ δ := by
    simp_rw [hreserve]
    refine le_trans ?_ (hroot y)
    unfold firstTreePatternSeries
    apply ENNReal.tsum_le_tsum
    intro r
    apply ENNReal.div_le_div_right _ _
    apply ENNReal.tsum_le_tsum
    intro S
    apply ENNReal.tsum_le_tsum
    intro p
    unfold firstTreePatternParentTerm
    apply mul_le_mul_of_nonneg_left _ bot_le
    apply Finset.prod_le_prod
    intro j _
    unfold firstTreeSupportEdge
    exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun w _ => hedge b w
  have ht := lastMode_movingPlanarVacuumTail_le_of_rootedReserve Q L T D member
    (a / 2) 0 (3 * a) H ha' le_rfl hη.le (3 * C.ordinaryMass) u V U hgram hdet δ hroot' x
  change _ ≤ _ at ht
  dsimp only [δ] at ht
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)] at ht
  dsimp only [support] at hsize
  simpa only [hsize, mul_assoc, mul_comm, mul_left_comm] using ht

/-- The common planar estimate specialized to a compact weight family. -/
theorem lastMode_movingPlanarVacuum_uniform_of_compact_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    {ι : K → Type*} {C : FirstStepFamilyConstants}
    (family : (w : K) → FirstStepFamilyData (ι w) C)
    (hWeights : ∀ w, (family w).weights = w.val.toLiquidHoneycombWeights) :
    ∃ B rate η : ℝ,
      0 < B ∧ 0 < rate ∧ 0 < η ∧ ∀ᶠ β : ℝ in atTop,
        ∀ hβ : β ∈ A.betaRange, ∀ ξ (hξ : ξ ∈ A.parameterRange),
          ∀ (Q : RGCoefficientSplitCertificate A β hβ ξ hξ) w (member : ι w) (x : HexCoord)
            (L : ℕ+) (M : Dimers.PlaneHoneycombMatching),
            let term := lastMode_movingPlanarVacuumRootTerm Q L M (family w) member x
            Summable (fun i => ‖term i‖) ∧
              ‖∑' i, term i‖ ≤ B * Real.exp (-rate * Real.rpow β (2 / 5)) ∧
              ∀ H : ℝ, (∑' i, if H ≤ ∑ j, (2 * (rgPlanarPatternSize (i.2 j).1 : ℝ)) then
                ENNReal.ofReal ‖term i‖ else 0) ≤
                  ENNReal.ofReal (Real.exp (-η * H) * (B * Real.exp (-rate * Real.rpow β (2 / 5)))) := by
  obtain ⟨p, hp, hpressure⟩ := witnessFirstStep_freeDimerPressure_lower_uniform K hK
  obtain ⟨B, rate, η, hB, hrate, hη, hbound⟩ :=
    lastMode_movingPlanarVacuum_uniform_of_pressureFloor A hexistence hparity p hp C
  refine ⟨B, rate, η, hB, hrate, hη, ?_⟩
  filter_upwards [hbound] with β hbound
  intro hβ ξ hξ Q w
  exact hbound hβ ξ hξ Q (family w) (by
    rw [hWeights w]
    exact hpressure w w.property)

end TiltedIsing.Impl.Transfer
