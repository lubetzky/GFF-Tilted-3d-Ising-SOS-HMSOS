-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCanonicalBudget
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarTail
public import TiltedIsing.Impl.RG.FirstStepFamilyDomination
public import TiltedIsing.Impl.RG.FirstIntegrationAnchoredFatGain
public import TiltedIsing.Impl.RG.TorusEntropyPatchesNode
public import TiltedIsing.Impl.RG.BulkFirstStepRates
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarChart
public import TiltedIsing.Impl.Transfer.WitnessFirstStepCompactPressure
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletNodeBudget
public import TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
public import TiltedIsing.Impl.RG.FirstTreesCanonicalFatActivity
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarUniform
public import TiltedIsing.Impl.RG.TorusFirstStepImageInputCoefficient
public import TiltedIsing.Impl.RG.WitnessMovingDiagPatternSeries
import Mathlib.Tactic

/-! # Planar vacuum on the diagonal slices (port of `LastModeMovingUltravioletPlanarUniform`, `...CanonicalBudget`) -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach
open RG Lozenge Dimers Grassmann Filter
open RG Lozenge Dimers Filter

noncomputable section

/-- The actual rooted moving planar ultraviolet vacuum has a common temperature
rate and size reserve. At a fixed numerical first-step class the pressure floor
allows the same Gram parameter, packing scale, and temperature threshold across
weights. Patch-choice independence gives the estimate for any enumeration
used to express the same density (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingPlanarVacuum_uniform_of_pressureFloor_diag
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (p : ℝ) (hp : 0 < p) (C : FirstStepFamilyConstants) :
    ∃ B rate η : ℝ,
      0 < B ∧ 0 < rate ∧ 0 < η ∧ ∀ᶠ β : ℝ in atTop,
        ∀ hβ : β ∈ (F.slice β).betaRange, ∀ ξ (hξ : ξ ∈ (F.slice β).parameterRange),
          ∀ (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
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
    planarVacuum_patternSeries_rate_uniform_diag F (thinConstant * Real.exp (6 * a)) (p / 2)
      (half_pos hp) (8 * C.rowMass) (by positivity [C.rowMass_pos])
  have ha' : 0 ≤ a / 2 := by positivity
  have hη : 0 < 3 * a := by positivity
  have hε : ∀ᶠ β in atTop, (F.slice β).epsilon β < min ε.val ε₀ :=
    (tendsto_order.1 F.epsilon_tendsto_zero).2 _ (lt_min ε.property hε₀)
  have hR : ∀ᶠ β in atTop, 2 * R.val ≤ (F.slice β).fatRadius β :=
    (tendsto_atTop.1 F.fatRadius_tendsto_top) _
  refine ⟨2 * B, rate, 3 * a, by positivity, hrate, hη, ?_⟩
  filter_upwards [hε, hR, hbound] with β hε hR hbound
  intro hβ ξ hξ Q ι D hpw member x L' M' term
  let Aβ := F.slice β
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
    obtain ⟨Q₀, hQ₀⟩ := rgPlanarLabelledCoefficient_bounds Aβ β hβ ξ hξ
    have hcoeff := (hQ₀ D.weights twist htwist P).2
    rw [← (firstTreeSplitCertificate_planar_eq Q Q₀ P).2] at hcoeff
    have hF := firstNodePattern_isFat_of_fat Aβ β hβ ξ hξ P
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
      n t S p η₀ (Aβ.epsilon β) (firstTreeCanonicalInputCoefficient Q D.weights twist (P,true))
      hcount' (by
        simpa only [firstTreeCanonicalInputCoefficient, ite_true, rgPlanarPatternSupportFinset_card,
          ← hsize, Nat.cast_mul, Nat.cast_ofNat] using hcoeff) hdet'
    exact hb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (hmargin η₀ (Aβ.epsilon β) hη₀.le le_rfl (hε.le.trans (min_le_right _ _))) (by positivity)))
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
        firstTreeThinPatternActivity Aβ β (thinConstant * Real.exp (6 * a)) P := by
    apply firstStepFamilyCanonicalThinActivity_le_of_envelope Q L T D member twist a 0 thinConstant V U P
    simpa only [mul_zero, thinConstant] using
      firstStepFamilyCanonicalThinEnvelope D Aβ L T 0 u le_rfl hu member V U hgram β hβ ξ hξ Q twist htwist P
  have hfat' (P : RGPlanarPattern) :
      firstStepFamilyCanonicalNodeActivity Q L T D member twist a 0 V U (P,true) ≤
        firstTreeFatPatternActivity Aβ β ξ (p / 2) P := by
    apply firstStepFamilyCanonicalFatActivity_le_of_envelope Q L T D member twist a 0 p V U hares P
    intro hactive
    simpa only [mul_zero] using (hfat P hactive).2
  let δ := ENNReal.ofReal (B * Real.exp (-rate * Real.rpow β (2 / 5)))
  have hroot (y : HexVertex) :=
    (firstTreeCanonicalPatternSeries_le
      (firstStepFamilyCanonicalNodeActivity Q L T D member twist a 0 V U)
      Aβ β (thinConstant * Real.exp (6 * a)) ξ (p / 2) hthin hfat' k y).trans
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

theorem lastMode_movingPlanarVacuum_uniform_of_compact_and_externalInputs_diag
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    {ι : K → Type*} {C : FirstStepFamilyConstants}
    (family : (w : K) → FirstStepFamilyData (ι w) C)
    (hWeights : ∀ w, (family w).weights = w.val.toLiquidHoneycombWeights) :
    ∃ B rate η : ℝ,
      0 < B ∧ 0 < rate ∧ 0 < η ∧ ∀ᶠ β : ℝ in atTop,
        ∀ hβ : β ∈ (F.slice β).betaRange, ∀ ξ (hξ : ξ ∈ (F.slice β).parameterRange),
          ∀ (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ) w (member : ι w) (x : HexCoord)
            (L : ℕ+) (M : Dimers.PlaneHoneycombMatching),
            let term := lastMode_movingPlanarVacuumRootTerm Q L M (family w) member x
            Summable (fun i => ‖term i‖) ∧
              ‖∑' i, term i‖ ≤ B * Real.exp (-rate * Real.rpow β (2 / 5)) ∧
              ∀ H : ℝ, (∑' i, if H ≤ ∑ j, (2 * (rgPlanarPatternSize (i.2 j).1 : ℝ)) then
                ENNReal.ofReal ‖term i‖ else 0) ≤
                  ENNReal.ofReal (Real.exp (-η * H) * (B * Real.exp (-rate * Real.rpow β (2 / 5)))) := by
  obtain ⟨p, hp, hpressure⟩ := witnessFirstStep_freeDimerPressure_lower_uniform K hK
  obtain ⟨B, rate, η, hB, hrate, hη, hbound⟩ :=
    lastMode_movingPlanarVacuum_uniform_of_pressureFloor_diag F hexistence hparity p hp C
  refine ⟨B, rate, η, hB, hrate, hη, ?_⟩
  filter_upwards [hbound] with β hbound
  intro hβ ξ hξ Q w
  let Aβ := F.slice β
  exact hbound hβ ξ hξ Q (family w) (by
    rw [hWeights w]
    exact hpressure w w.property)

/-- Choose the canonical anchored patches once before the temperature,
torus and twist. The planar entropy gain pays for the completed Gram
slots with a common pressure margin. The projected patch keeps this
gain, and thin labels have unit determinant (the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingVacuum_canonicalBudget_uniform_of_pressureFloor_diag
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (B₀ : ℝ) (hB₀ : 1 ≤ B₀) :
    let c₀ := Real.sqrt (pressure / 16)
    ∃ L : ℕ+, ∃ K₀ : ℝ, 1 ≤ K₀ ∧
      ∃ M : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching,
      ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
        (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
        (w : LiquidHoneycombWeights), pressure ≤ freeDimerPressure w →
        ∀ {T : RGTorusShape} (hT : T ∈ (F.slice β).tori) (p : FirstTreeCanonicalInput)
        (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
          (rgPlanarPatternSupportFinset p.1 : Set HexVertex)),
      (rgPlanarPatternSize p.1 : ℝ) < (18 * (F.slice β).shapeConstant)⁻¹ * (T.scale : ℝ) →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ reserve : ℝ, reserve ≤ pressure / 16 →
      let S := (firstTreeCanonicalInputData L (M w) p).2.2
      let ST := torusFirstStepCanonicalProjectedPatch T L (M w) p hi
      let dT := (rgTorusPatchMatrix ST (torusEntropyPatches_actualBerezinPatchKernel T w y)).det
      let dP := (selectedPatchMatrix S w).det
      let coef := firstTreeCanonicalInputCoefficient Q w y p
      (coef ≠ 0 → dT ≠ 0) ∧
      (firstTreeCanonicalInputCoefficient Q w (fun _ => 1) p ≠ 0 → dP ≠ 0) ∧
      ENNReal.ofReal (lastMode_movingVacuumNodeBudget S coef dT c₀ B₀ reserve) ≤
        if p.2 then firstTreeFatPatternActivity (F.slice β) β ξ pressure p.1
        else firstTreeThinPatternActivity (F.slice β) β K₀ p.1 := by
  intro c₀
  have hc : c₀ ^ 2 = pressure / 16 := Real.sq_sqrt (by positivity)
  let K := max B₀ (Real.sqrt (1 + c₀ ^ 2))
  let K₀ := K * Real.exp (pressure / 32)
  have hK : 1 ≤ K := hB₀.trans (le_max_left _ _)
  have hK₀ : 1 ≤ K₀ := one_le_mul_of_one_le_of_one_le hK (Real.one_le_exp (by positivity))
  let margin := pressure / (32 * (1 + |Real.log B₀|))
  have hm : 0 < margin := by dsimp only [margin]; positivity
  have hloss : margin * (1 / 2 + Real.log B₀) ≤ pressure / 32 := by
    calc
      _ ≤ margin * (1 + |Real.log B₀|) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self (Real.log B₀)]) hm.le
      _ = pressure / 32 := by dsimp only [margin]; field_simp
  obtain ⟨ε, R, L, hgain⟩ := planarVacuum_uniformFatGain
    hexistence (freeLiquidEntropyPressure_discharge_of_paritySignInput hparity) margin hm
  choose M hgain using hgain
  refine ⟨L, K₀, hK₀, M, ?_⟩
  have heps : ∀ᶠ β : ℝ in atTop, (F.slice β).epsilon β < min ε.val (pressure / 32) :=
    (tendsto_order.1 F.epsilon_tendsto_zero).2 _ (lt_min ε.property (by positivity))
  have hrad : ∀ᶠ β : ℝ in atTop, 2 * R.val ≤ (F.slice β).fatRadius β :=
    (tendsto_atTop.1 F.fatRadius_tendsto_top) _
  filter_upwards [heps, hrad] with β heps hrad
  intro hβ ξ hξ Q w hw T hT p hi hsmall y hy₀ hy₁ hy₂ reserve hreserve S ST dT dP coef
  let Aβ := F.slice β
  let n := (firstTreeCanonicalInputData L (M w) p).1
  have hn : n = rgPlanarPatternSize p.1 := firstTreeCanonicalInputData_size L (M w) p
  have hnorm : ‖dT‖ = ‖dP‖ :=
    lastMode_movingVacuum_canonicalPatch_det_norm Aβ hT L (M w) p hi hsmall w y hy₀ hy₁ hy₂
  have hy : ∀ r : Fin 3, ‖y r‖ = 1 := by
    intro r
    fin_cases r <;> simp_all
  obtain ⟨Q₀, hQ₀⟩ := rgPlanarLabelledCoefficient_bounds Aβ β hβ ξ hξ
  have hQ := hQ₀ w y hy p.1
  rw [← (firstTreeSplitCertificate_planar_eq Q Q₀ p.1).1,
    ← (firstTreeSplitCertificate_planar_eq Q Q₀ p.1).2,
    rgPlanarPatternSupportFinset_card, ← hn] at hQ
  have hrate : 0 ≤ rgFermionThinRate Aβ β := Real.exp_nonneg _
  cases hpLabel : p.2
  · have hmP : selectedPatchMatrix S w = 1 := by
      obtain ⟨P, b⟩ := p
      cases b
      · exact firstTreeCanonicalInputData_thin_matrix L (M w) P w
      · cases hpLabel
    have hdP : ‖dP‖ = 1 := by simp [dP, hmP]
    have hcThin : ‖coef‖ ≤ rgFermionThinRate Aβ β ^ (2 * n) := by
      simpa only [coef, firstTreeCanonicalInputCoefficient, hpLabel, Bool.false_eq_true, ite_false] using hQ.1
    refine ⟨fun _ => norm_pos_iff.mp (by rw [hnorm, hdP]; exact one_pos),
      fun _ => norm_pos_iff.mp (by rw [hdP]; exact one_pos), ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    unfold firstTreeThinPatternActivity
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hn]
    refine (lastMode_movingVacuumNodeBudget_thin_le_of_chart
      S coef dT c₀ B₀ reserve K (rgFermionThinRate Aβ β) hB₀ (le_max_left _ _) (le_max_right _ _)
      hrate hcThin (hnorm.trans hdP)).trans ?_
    calc
      _ ≤ Real.exp (pressure / 16 * n) * (K * rgFermionThinRate Aβ β) ^ (2 * n) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hreserve (Nat.cast_nonneg _))) (by positivity)
      _ = (K₀ * rgFermionThinRate Aβ β) ^ (2 * n) := by
        rw [show pressure / 16 * (n : ℝ) = ((2 * n : ℕ) : ℝ) * (pressure / 32) by push_cast; ring,
          Real.exp_nat_mul, show K₀ * rgFermionThinRate Aβ β =
            Real.exp (pressure / 32) * (K * rgFermionThinRate Aβ β) by dsimp only [K₀]; ring]
        simp only [mul_pow]
  · by_cases hactive : Q.planarFatPart p.1 = 0
    · have hzero (y' : Fin 3 → ℂ) : firstTreeCanonicalInputCoefficient Q w y' p = 0 := by
        simp [firstTreeCanonicalInputCoefficient, hpLabel, hactive]
      simp [coef, hzero, lastMode_movingVacuumNodeBudget]
    · have hfat := Q.planar_fat_support p.1 hactive
      have hgeom := firstNodePattern_isFat_of_fat Aβ β hβ ξ hξ p.1 hfat ε R
        (heps.le.trans (min_le_left _ _)) (by linarith)
      obtain ⟨n', t', S', heq, hn', hdet, hcount⟩ := hgain w (firstNodePattern p.1) hgeom
      have heq' : (⟨n', t', S'⟩ : Σ n t, SelectedPatchSupport n t) =
          firstTreeCanonicalInputData L (M w) p := by
        simpa only [firstTreeCanonicalInputData, hpLabel, ite_true] using heq
      have hpatch :
          Real.exp ((pressure - margin) * (n : ℝ)) ≤ ‖dP‖ ∧
            (Fintype.card S.dual.Residual : ℝ) ≤ margin * (2 * n) := by
        let P (data : Σ n t, SelectedPatchSupport n t) :=
          Real.exp ((pressure - margin) * (data.1 : ℝ)) ≤ ‖(selectedPatchMatrix data.2.2 w).det‖ ∧
            (Fintype.card data.2.2.dual.Residual : ℝ) ≤ margin * (2 * data.1)
        change P (firstTreeCanonicalInputData L (M w) p)
        rw [← heq']
        dsimp only [P]
        have hscalar : (n' : ℝ) = (firstNodePattern p.1).edges.card := congrArg (fun n : ℕ => (n : ℝ)) hn'
        rw [hscalar]
        refine ⟨?_, by linarith only [hcount, mul_nonneg hm.le (Nat.cast_nonneg (α := ℝ) (firstNodePattern p.1).edges.card)]⟩
        exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (sub_le_sub_right hw margin) (Nat.cast_nonneg _))).trans hdet
      have hdetP : dP ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le hpatch.1)
      have hdetT : dT ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; exact norm_pos_iff.mpr hdetP)
      refine ⟨fun _ => hdetT, fun _ => hdetP, ?_⟩
      simp only [ite_true, firstTreeFatPatternActivity, ite_eq_left hfat]
      apply ENNReal.ofReal_le_ofReal
      rw [← hn]
      have hcFat : ‖coef‖ ≤ Real.exp (Aβ.epsilon β * (2 * n)) := by
        simpa only [coef, firstTreeCanonicalInputCoefficient, hpLabel, ite_true, Nat.cast_mul,
          Nat.cast_ofNat] using hQ.2
      refine (lastMode_movingVacuumNodeBudget_fat_le_of_chart S coef dT c₀ B₀ reserve pressure
        margin (Aβ.epsilon β) hB₀ hpatch.2 hcFat (hnorm.symm ▸ hpatch.1)).trans ?_
      apply Real.exp_le_exp.mpr
      rw [show -pressure / 2 * (n : ℝ) = (-pressure / 4) * (2 * n) by ring]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [hc]
      have he := heps.le.trans (min_le_right _ _)
      linarith

end

end TiltedIsing.Impl.RG.Weak51

