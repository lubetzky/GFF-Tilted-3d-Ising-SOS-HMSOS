-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationEffectiveNorm
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkPacking
public import TiltedIsing.Impl.RG.TemperatureIndexedFamily
import TiltedIsing.Impl.RG.FirstTreesPlanarIndexed
import TiltedIsing.Impl.RG.MovingFirstIntegrationCoefficientBounds
import Mathlib.Tactic

/-! # Quantitative moving endpoints on temperature-indexed coefficients -/

public section

namespace TiltedIsing.Impl.Transfer

open Classical Filter RG Dimers Lozenge
open scoped ENNReal Topology

/-- Canonical padded fat bound and invertibility for every common split,
with all numerical and geometric witnesses chosen before the member. -/
theorem lastMode_indexedFatPacking_of_smallScale_and_externalInputs
    {ι : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (A : TemperatureIndexedFamily Ξ)
    (c : ℝ) (hc : 0 ≤ c)
    (hsmall : firstStepFamilyExternalCostConstant C c * Real.sqrt C.scale ≤
      freeDimerPressure D.weights/32) :
    ∃ u : ℝ, 0 < u ∧ ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (A.slice β).betaRange, ∀ ξ : Ξ, ∀ hξ : ξ ∈ (A.slice β).parameterRange,
    ∀ Q : RGCoefficientSplitCertificate (A.slice β) β hβ ξ hξ,
    ∀ member : ι,
    ∀ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
    FirstStepFamilyGramRepresentation D.covariance D.weights member (3*C.ordinaryMass) u W B →
    ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
    ∀ P : RGPlanarPattern, Q.planarFatPart P ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L T (P,true)).2.2 D.weights).det ≠ 0 ∧
      firstStepFamilyPaddedPatchEnvelope D member (firstTreeCanonicalInputData L T (P,true)).2.2 c
        (firstTreeCanonicalInputCoefficient Q D.weights twist (P,true)) W B ≤
        Real.exp ((-freeDimerPressure D.weights/2)*(rgPlanarPatternSize P : ℝ)) := by
  have hP : 0 < freeDimerPressure D.weights := (fatPatternPositivePressure D.weights).2
  obtain ⟨u,η,ε₀,hu,hη,hε₀,hmargin⟩ :=
    firstStepFamily_parameters_of_smallScale C (freeDimerPressure D.weights) c hP hsmall
  obtain ⟨ε,R,L,T,hgain⟩ := firstIntegrationAnchoredFatGain_of_externalInputs
    hexistence (freeLiquidEntropyPressure_discharge_of_paritySignInput hparity) D.weights η hη
  refine ⟨u,hu,L,T,?_⟩
  have heps : ∀ᶠ β in atTop, (A.slice β).epsilon β < min ε.val ε₀ :=
    (tendsto_order.1 A.epsilon_tendsto_zero).2 _ (lt_min ε.property hε₀)
  have hrad : ∀ᶠ β in atTop, 2*R.val ≤ (A.slice β).fatRadius β :=
    (tendsto_atTop.1 A.fatRadius_tendsto_top) _
  filter_upwards [heps,hrad] with β heps hrad
  intro hβ ξ hξ Q member W B hgram twist htwist P hactive
  obtain ⟨Q₀,hQ₀⟩ := rgPlanarLabelledCoefficient_bounds (A.slice β) β hβ ξ hξ
  have hcoeff := (hQ₀ D.weights twist htwist P).2
  rw [← (firstTreeSplitCertificate_planar_eq Q Q₀ P).2] at hcoeff
  have hfat := firstNodePattern_isFat_of_fat (A.slice β) β hβ ξ hξ P
    (Q.planar_fat_support P hactive) ε R (heps.le.trans (min_le_left _ _)) (by linarith)
  obtain ⟨n,t,S,heq,hn,_,_,hdet,_,hcount⟩ := hgain (firstNodePattern P) hfat
  have hsize : n = rgPlanarPatternSize P := hn.trans (firstNodePattern_card P)
  have hcount' : (Fintype.card S.dual.Residual : ℝ) ≤ η*(2*n) := by
    rw [← hn] at hcount
    nlinarith [mul_nonneg hη.le (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
  have hdet' : Real.exp ((freeDimerPressure D.weights-η)*n) ≤
      ‖(selectedPatchMatrix S D.weights).det‖ := by simpa only [← hn] using hdet
  have hnonzero : (selectedPatchMatrix S D.weights).det ≠ 0 :=
    norm_pos_iff.mp ((Real.exp_pos _).trans_le hdet')
  have hcanonical : (selectedPatchMatrix (firstTreeCanonicalInputData L T (P,true)).2.2
      D.weights).det ≠ 0 := by
    let det := fun data : Σ n t, SelectedPatchSupport n t => (selectedPatchMatrix data.2.2 D.weights).det
    change det ⟨n,t,S⟩ ≠ 0 at hnonzero
    rw [heq] at hnonzero
    exact hnonzero
  refine ⟨hcanonical,?_⟩
  apply firstStepFamilyCanonicalFatEnvelope_of_packed_bound Q L T D member twist c
    (freeDimerPressure D.weights) W B P
  refine ⟨n,t,S,heq,hsize,?_⟩
  have hb := firstStepFamilyPaddedPatchEnvelope_le_of_gram_and_gain D c hc u hu member W B hgram
    n t S (freeDimerPressure D.weights) η ((A.slice β).epsilon β)
    (firstTreeCanonicalInputCoefficient Q D.weights twist (P,true)) hcount' (by
      simpa only [firstTreeCanonicalInputCoefficient,ite_true,
        rgPlanarPatternSupportFinset_card,← hsize,Nat.cast_mul,Nat.cast_ofNat] using hcoeff) hdet'
  apply hb.trans
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact hmargin η ((A.slice β).epsilon β) hη.le le_rfl (heps.le.trans (min_le_right _ _))

set_option backward.isDefEq.respectTransparency false in
/-- The moving first-step marked sums use the actual coefficients of the active
slice and a common positive majorant from the planar diagonal
(Lemma 5.27 [`lem:moving-first-integration`]). -/
private theorem lastMode_movingMarkedRate_of_indexedMargin
    {ι Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (A : TemperatureIndexedFamily Ξ) (c : {x : ℝ // 0 < x})
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c.val) * Real.sqrt C.scale ≤
      freeDimerPressure D.weights / 32) :
    ∃ (a : {x : ℝ // 0 < x}) (B rate : ℝ) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching),
      0 < B ∧ 0 < rate ∧ ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (A.slice β).betaRange)
      (ξ : Ξ) (hξ : ξ ∈ (A.slice β).parameterRange)
      (Q : RGCoefficientSplitCertificate (A.slice β) β hβ ξ hξ)
      (member : ι) (n : ℕ) (site : Fin n → ℤ × ℤ) (_ : Function.Injective site)
      (colour : Fin (2 * n) → Fin 4) (root : Fin (2 * n)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q L T D member (fun _ => 1) c.val site i)
          (fun j => (colour j, firstTreeOutputCoordinate site j)) a.val root) ≤
        ENNReal.ofReal (B * Real.exp (-rate * Real.rpow β (2 / 5))) := by
  obtain ⟨u, hu, L, T, hfat⟩ := lastMode_indexedFatPacking_of_smallScale_and_externalInputs
    hexistence hparity D A (2 * Real.exp 1 * c.val) (by positivity [c.property]) hsmall
  have hP : 0 < freeDimerPressure D.weights := (fatPatternPositivePressure D.weights).2
  obtain ⟨a, ha, haedge, hares, _⟩ := firstTreeSpatialExponent_exists
    (min C.rowExponent (min C.externalExponent 1)) (freeDimerPressure D.weights / 4)
    (lt_min C.rowExponent_pos (lt_min C.externalExponent_pos zero_lt_one)) (by positivity)
  have hae : 2 * a ≤ C.rowExponent := haedge.trans (min_le_left _ _)
  have hab : 2 * a ≤ C.externalExponent := haedge.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haone : 2 * a ≤ 1 := haedge.trans ((min_le_right _ _).trans (min_le_right _ _))
  let K := firstStepFamilyThinConstant C (2 * Real.exp 1 * c.val) u
  have hK : 0 < K := by
    dsimp [K, firstStepFamilyThinConstant]
    positivity [C.externalMass_pos, C.ordinaryMass_pos, C.scale_pos, c.property]
  let k := firstStepFamilyEndpointEdges D (2 * a)
  let pressure := freeDimerPressure D.weights / 2
  obtain ⟨B, rate, hB, hr, hseries⟩ :=
    firstTreeAdmissiblePatternSeries_rate_of_row A.planarDiagonal (K * Real.exp (6 * a))
      pressure (half_pos hP) k (8 * C.rowMass) (by positivity [C.rowMass_pos])
      (firstStepFamilyEndpointEdges_row_le D (2 * a) hae)
  refine ⟨⟨a, ha⟩, 36 * Real.exp (2 * a) * B, rate, L, T, by positivity, hr, ?_⟩
  filter_upwards [hfat, hseries] with β hfat hseries
  intro hβ ξ hξ Q member n site hinj colour root
  have hξ' : ξ ∈ A.planarDiagonal.parameterRange := by
    change ξ ∈ A.parameterRange
    rwa [← A.parameterRange_eq β]
  let twist : Fin 3 → ℂ := fun _ => 1
  have htwist (i : Fin 3) : ‖twist i‖ = 1 := norm_one
  obtain ⟨W, V, hgram, _⟩ := firstStepFamily_uniformGram D.covariance D.weights u hu member
  have hpacked := hfat hβ ξ hξ Q member W V hgram twist htwist
  have hdet (p : FirstTreeCanonicalInput)
      (hp : firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0) :
      (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0 := by
    obtain ⟨P, label⟩ := p
    cases label
    · rw [firstTreeCanonicalInputData_thin_matrix]
      simp
    · apply (hpacked P _).1
      intro hz
      apply hp
      simp [firstTreeCanonicalInputCoefficient, hz]
  let activity := firstStepFamilyCanonicalNodeActivity Q L T D member twist a c.val W V
  have ht (P : RGPlanarPattern) : activity (P, false) ≤
      firstTreeThinPatternActivity A.planarDiagonal β (K * Real.exp (6 * a)) P := by
    refine (firstStepFamilyCanonicalThinActivity_le_of_envelope Q L T D member twist a c.val K W V P
      (firstStepFamilyCanonicalThinEnvelope D (A.slice β) L T (2 * Real.exp 1 * c.val) u
        (by positivity [c.property]) hu member W V hgram β hβ ξ hξ Q twist htwist P)).trans ?_
    exact firstTreeThinPatternActivity_slice_le_planarDiagonal A β hβ _ (by positivity) P
  have hf (P : RGPlanarPattern) : activity (P, true) ≤
      firstTreeFatPatternActivity A.planarDiagonal β ξ pressure P :=
    firstStepFamilyCanonicalFatActivity_le_of_envelope Q L T D member twist a c.val
      (freeDimerPressure D.weights) W V hares P (fun hp => (hpacked P hp).2)
  let δ := ENNReal.ofReal (B * Real.exp (-rate * Real.rpow β (2 / 5)))
  have hroot (x : HexVertex) := (firstTreeCanonicalPatternSeries_le activity A.planarDiagonal β
    (K * Real.exp (6 * a)) ξ pressure ht hf k x).trans (hseries hβ ξ hξ' x)
  have hbudget : 2 * (δ * (18 * ENNReal.ofReal (Real.exp (2 * a)))) =
      ENNReal.ofReal ((36 * Real.exp (2 * a) * B) * Real.exp (-rate * Real.rpow β (2 / 5))) := by
    unfold δ
    rw [← show ENNReal.ofReal 2 = 2 by norm_num,
      ← show ENNReal.ofReal 18 = 18 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 18),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ B * Real.exp (-rate * Real.rpow β (2 / 5))),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [← hbudget]
  exact (ENNReal.tsum_le_tsum fun i =>
    (firstStepFamilySourceSeries_markedNorm_eq Q L T D member twist a c.val site
      (fun j => (colour j, firstTreeOutputCoordinate site j)) root hdet i).le).trans
    (firstStepFamilyCanonicalSeries_marked_bound_of_rooted_bound Q L T D member twist a c.val
      ha.le C.externalExponent_pos.le hab haone c.property.le (D.external_summable member)
      site hinj colour root (3 * C.ordinaryMass) u W V hgram δ hroot)

/-- The signed interaction of the active coefficient slice has one quantitative
anchored estimate at the fixed moving cutoff, on the packing the matched member
uses. The planar diagonal is used for the positive majorant only. In particular,
each signed coefficient keeps the splitting of its own slice
(Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem lastMode_movingSignedAnchor_of_indexedMargin
    {ι Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (A : TemperatureIndexedFamily Ξ) (c : {x : ℝ // 0 < x})
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c.val) * Real.sqrt C.scale ≤
      freeDimerPressure D.weights / 32) :
    ∃ (a : {x : ℝ // 0 < x}) (B rate : ℝ), 0 < B ∧ 0 < rate ∧
      ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (A.slice β).betaRange)
      (ξ : Ξ) (hξ : ξ ∈ (A.slice β).parameterRange)
      (Q : RGCoefficientSplitCertificate (A.slice β) β hβ ξ hξ)
      (member : ι) (sites : ℕ ≃ (ℤ × ℤ)) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching),
      anchoredKernelNorm (movingFirstStepSignedKernel Q D L T 1 sites member) a c ≤
        ENNReal.ofReal (B * Real.exp (-rate * Real.rpow β (2 / 5))) := by
  obtain ⟨a, B, rate, L, T, hB, hr, hbound⟩ :=
    lastMode_movingMarkedRate_of_indexedMargin hexistence hparity D A c hsmall
  refine ⟨a, B, rate, hB, hr, ?_⟩
  filter_upwards [hbound] with β hbound
  intro hβ ξ hξ Q member sites L' T'
  rw [← lastMode_movingSignedKernel_eq_of_patchChoice Q L L' T T' D member 1 sites]
  refine movingFirstStepSignedKernel_anchoredNorm_le_of_marked Q L T D member sites
    a c _ ENNReal.ofReal_ne_top ?_
  intro n root
  let site := firstTreeWindowSite sites n
  let colour (j : Fin (2 * n)) := (firstTreeWindowOutput sites n j).1
  have hout : (fun j => (colour j, firstTreeOutputCoordinate site j)) =
      firstTreeWindowOutput sites n := by
    funext j
    exact Prod.ext rfl (firstTreeWindowOutput_coordinate sites n j).symm
  simpa only [hout] using hbound hβ ξ hξ Q member n site
    (sites.injective.comp Fin.val_injective) colour root

end TiltedIsing.Impl.Transfer
