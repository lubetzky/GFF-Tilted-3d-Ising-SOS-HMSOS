-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarTuple
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingWitness
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVRootMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarRooted
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarActivity
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarLongCaps
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumChartMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumWeightedNativeRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedMass
import Mathlib.Tactic
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitRootedOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRootedReserve
import TiltedIsing.Impl.RG.CoefficientRgMovingSliceCriterion
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOrders
public import TiltedIsing.Impl.Transfer.WitnessFirstStepVacuumProjection

/-! # Small interacting ultraviolet pressure on the native packet -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge MeasureTheory Transfer Weak51 Matrix
open scoped Classical ENNReal

noncomputable section

private theorem nativeUV_ordinaryRootedActivity_eventually_le
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (K pressure d : ℝ) (hK : 0 ≤ K) (hp : 0 < pressure) (hd : 0 < d) :
    ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange),
      ∀ A : TorusFirstTreesPlanarInput → ℝ≥0∞,
      (∀ p, A (.inl p) ≤ firstTreeInputPatternActivity (F.slice β) β K ξ pressure p) →
      (∀ e : VacuumPlanarFreeEdge, A (.inr e) = 0) →
      ∀ x : HexVertex, (∑' p : TorusFirstTreesPlanarInput, if x ∈ p.support then
        A p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (pressure/16)) p.support
        else 0) ≤ ENNReal.ofReal d := by
  let v := pressure/16
  filter_upwards [firstTreeInputSupportActivity_small F.bulkDiagonal K pressure hp d hd] with β hβ
  intro hb ξ hξ A hpatt hf x
  have hsup :
      (∑' S : {S : Finset HexVertex // x ∈ S},
        firstTreeInputSupportActivity (F.slice β) β K ξ pressure S.val *
          TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) S.val) ≤ ENNReal.ofReal d := by
    refine le_trans ?_ (hβ (F.bulkDiagonal_mem_betaRange hb) ξ (F.mem_parameterRange_of_slice hξ) x)
    simp_rw [← firstTreeInputPatternActivity_pushforward]
    apply ENNReal.tsum_le_tsum
    intro S
    apply mul_le_mul_of_nonneg_right _ bot_le
    apply firstSourceSupportActivity_mono
    intro P
    unfold firstTreeInputPatternActivity
    exact add_le_add (firstTreeThinPatternActivity_slice_le_bulkDiagonal F hb hK P)
      (firstTreeFatPatternActivity_slice_eq_bulkDiagonal F β ξ pressure P).le
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  have hz : (∑' e : VacuumPlanarFreeEdge, if x ∈ (TorusFirstTreesPlanarInput.support (.inr e)) then
      A (.inr e) * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v)
        (TorusFirstTreesPlanarInput.support (.inr e)) else 0) = 0 := by
    simp [hf]
  rw [hz, add_zero]
  rw [← firstTreeInputPatternActivity_pushforward, firstTreeSupportActivity_rooted_sum] at hsup
  apply (ENNReal.tsum_le_tsum (fun p : RGPlanarPattern => ?_)).trans hsup
  by_cases he : x ∈ rgPlanarPatternSupportFinset p
  · rw [if_pos (show x ∈ TorusFirstTreesPlanarInput.support (.inl p) from he), if_pos he]
    exact mul_le_mul_of_nonneg_right (hpatt p) bot_le
  · rw [if_neg (show x ∉ TorusFirstTreesPlanarInput.support (.inl p) from he), if_neg he]

/-- The rooted ultraviolet vacuum expansion is small at cold temperature
with the cutoff held fixed. Every nonzero term has an interacting endpoint.
The free-source allowance in the joint rooted bound can therefore be taken
to be zero, and the admissible-envelope bound can be made arbitrarily small
(the proof of Theorem 5.39 [`thm:canonical-local-limit`], vacuum pressure contribution). -/
theorem physicalT3_nativeUVPlanarSeries_small_on_member
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {support p : ℝ} (hSupport : 0 < support) (hp : 0 < p) :
    ∃ cap > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
      (∀ i : W.weights, p ≤ freeDimerPressure i.val) →
    ∃ μ σ : ℝ, 0 < μ ∧ 0 < σ ∧ ∀ C : ℝ, 0 < C →
    ∀ᶠ β : ℝ in atTop, let D := F.slice β
    ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
      (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
      (i : W.weights) (z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar),
    let f := physicalVacuumNativeLatticeRow (P.fast i) z (P.O i z) 0
    let I := Σ k : ℕ, Σ u : Fin (k+1) → TorusFirstTreesPlanarInput, VacuumBarePlanarHistory u
    let weighted (a : I) :=
      ((∏ v, Real.exp (σ * (a.2.1 v).edges.card)) *
        vacuumBarePlanarLineWeight a.2.1 (firstIntegrationSpatialWeight μ) a.2.2) *
        ‖physicalT3NativeUVPlanarRow D β ξ i.val f a.2.1 a.2.2‖
    ∀ x : HexCoord, (∑' a : I, if ∃ v, ∃ h : Bool, (x, h) ∈ (a.2.1 v).support
      then ENNReal.ofReal (weighted a) else 0) ≤ ENNReal.ofReal C := by
  obtain ⟨c₀, hc₀, hCov⟩ := vacuumPlanarAbsorbedChartMass_of_supportBound support p hSupport hp
  obtain ⟨c₁, hc₁, hWeight⟩ := physicalVacuumNativeLatticeRows_weightedMass_of_supportBound support hSupport
  refine ⟨min c₀ c₁, lt_min hc₀ hc₁, ?_⟩
  intro W s b P hs hpressure
  obtain ⟨m, _, hm, hsmall, _, hCov⟩ := hCov P.C s (hs.trans (min_le_left _ _))
  obtain ⟨μ, M₀, hμ, hM₀, hWeight⟩ := hWeight P.C s (hs.trans (min_le_right _ _))
  let G₀ := 8 * Real.exp 2 * M₀
  have hG : 0 ≤ G₀ := by dsimp [G₀]; positivity
  let weight (i : W.weights) := i.val
  let C₀ := P.C
  let u := Real.sqrt (p/16)
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu₂ : u^2 = p/16 := Real.sq_sqrt (by positivity)
  let patchCost := max 1 ((3*C₀.ordinaryMass)/u)
  let η := p / (16*(1+Real.log patchCost))
  have hlog : 0 ≤ Real.log patchCost := Real.log_nonneg (le_max_left _ _)
  have hden : 0 < 16*(1+Real.log patchCost) := by positivity
  have hη : 0 < η := div_pos hp hden
  have hηeq : η * (1+Real.log patchCost) = p/16 := by dsimp [η]; field_simp
  obtain ⟨ε,R,L,hgain⟩ := firstIntegrationAnchoredFatGain_uniform_of_externalInputs
    hexistence (freeLiquidEntropyPressure_discharge_of_paritySignInput hparity) η hη
  choose M hM using fun i => hgain (weight i)
  let base := vacuumPlanarThinBase C₀ u m
  have hbase : 0 < base := mul_pos (Real.exp_pos _) ((zero_lt_one : (0 : ℝ) < 1).trans_le (le_max_left _ _))
  let σ := p/8
  have hσ : 0 < σ := div_pos hp (by norm_num)
  obtain ⟨d₀, _, hd₀, _, hbranch₀, _⟩ :=
    vacuumTreeSplit_planarRootedActivity_eventually_of_packetOneEnvelopes F
      (2*base*Real.exp σ) (p/4) G₀ (by positivity) (by positivity) hG
  refine ⟨μ, σ, hμ, hσ, fun C hC => ?_⟩
  let d := min d₀ (C/4)
  have hd : 0 < d := lt_min hd₀ (by positivity)
  have hbranch : (4 * (ENNReal.ofReal G₀ * ENNReal.ofReal d /
      ENNReal.ofReal (p/4/16)) : ℝ≥0∞) ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_left (ENNReal.div_le_div_right ?_ _) bot_le).trans hbranch₀
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (min_le_left d₀ (C/4))) bot_le
  have hroot := nativeUV_ordinaryRootedActivity_eventually_le F
    (2*base*Real.exp σ) (p/4) d (by positivity) (by positivity) hd
  have heps : ∀ᶠ β : ℝ in atTop, (F.slice β).epsilon β < min ε.val (p/32) :=
    (tendsto_order.1 F.epsilon_tendsto_zero).2 _ (lt_min ε.property (by positivity))
  have hrad : ∀ᶠ β : ℝ in atTop, 2*R.val ≤ (F.slice β).fatRadius β :=
    (tendsto_atTop.1 F.fatRadius_tendsto_top) _
  have hlarge : ∀ᶠ β : ℝ in atTop,
      Real.log (1 + (p/8)⁻¹) ≤ (p/8) * (F.bulkDiagonal.c₀ * Real.sqrt β) := by
    have hc : 0 < (p/8)*F.bulkDiagonal.c₀ := mul_pos (by positivity) F.bulkDiagonal.c₀_pos
    filter_upwards [(tendsto_atTop.1 Real.tendsto_sqrt_atTop)
      (Real.log (1+(p/8)⁻¹) / ((p/8)*F.bulkDiagonal.c₀))] with β hb
    rw [← mul_assoc]
    exact (div_le_iff₀' hc).mp hb
  let B₀ := ENNReal.ofReal d / (1 - 4 *
    (ENNReal.ofReal G₀ * ENNReal.ofReal d / ENNReal.ofReal (p/4/16)))
  have hB₀ : B₀ * 2 ≤ ENNReal.ofReal C := by
    let x := ENNReal.ofReal G₀ * ENNReal.ofReal d / ENNReal.ofReal (p/4/16)
    have hden : (1/2 : ℝ≥0∞) ≤ 1 - 4 * x := by
      calc
        (1/2 : ℝ≥0∞) ≤ 1 - 1/4 := by
          have h := ENNReal.ofReal_le_ofReal (show (1/2 : ℝ) ≤ 1 - 1/4 by norm_num)
          simpa only [ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 1/4),
            ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
            ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
            ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using h
        _ ≤ 1 - 4 * x := tsub_le_tsub_left hbranch _
    have hbase : B₀ ≤ ENNReal.ofReal d * 2 := by
      calc
        B₀ ≤ ENNReal.ofReal d / (1/2 : ℝ≥0∞) := ENNReal.div_le_div_left hden _
        _ = ENNReal.ofReal d * 2 := by rw [div_eq_mul_inv]; norm_num
    have h4d : d * 2 * 2 ≤ C := by linarith [min_le_right d₀ (C/4)]
    calc
      B₀ * 2 ≤ ENNReal.ofReal d * 2 * 2 := mul_le_mul_of_nonneg_right hbase bot_le
      _ = ENNReal.ofReal (d * 2 * 2) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ d * 2),
          ENNReal.ofReal_mul hd.le, ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal h4d
  filter_upwards [heps,hrad,hroot,hlarge] with β heps hrad hroot hlarge
  intro D hβ ξ hξ Q i z f I weighted x
  let J := P.K i
  have hw : J.weights = weight i := P.weight_eq i
  have hSupport' : firstStepFamilyMovingSupportConstant (P.fast i).source ≤ support := (P.support_eq i).le
  obtain ⟨hl, hm', _⟩ := hCov (weight i) (P.fast i) z (P.O i z) J rfl hSupport'
    rfl (P.chart i z) (P.covariance_eq i z)
  have hWeighted := hWeight (weight i) (P.fast i) z (P.O i z) J rfl hSupport'
    rfl (P.chart i z) (P.covariance_eq i z) 0
  obtain ⟨A, B, hGram, _⟩ := firstStepFamily_uniformGram J.covariance J.weights u hu z
  have hpack (P : RGPlanarPattern) (hP : Q.planarFatPart P ≠ 0) :
      let S := (vacuumPlanarInputPatch L (M i) true (.inl P)).2.2
      Real.exp ((freeDimerPressure J.weights-η)*(rgPlanarPatternSize P : ℝ)) ≤
        ‖(selectedPatchMatrix S J.weights).det‖ ∧
      (Fintype.card S.dual.Residual : ℝ) ≤ η*(rgPlanarPatternSize P : ℝ) := by
    have hf := firstNodePattern_isFat_of_fat D β hβ ξ hξ P (Q.planar_fat_support P hP)
      ε R (heps.le.trans (min_le_left _ _)) (by linarith)
    obtain ⟨n,t,S,heq,_,_,_,hd,_,hc⟩ := hM i (firstNodePattern P) hf
    rw [firstNodePattern_card] at hd hc
    let gain (J' : Σ n t, SelectedPatchSupport n t) : Prop :=
      Real.exp ((freeDimerPressure (weight i)-η)*(rgPlanarPatternSize P : ℝ)) ≤
        ‖(selectedPatchMatrix J'.2.2 (weight i)).det‖ ∧
      (Fintype.card J'.2.2.dual.Residual : ℝ) ≤ η*(rgPlanarPatternSize P : ℝ)
    have h : gain ⟨n,t,S⟩ := ⟨hd,hc⟩
    dsimp only
    rw [hw]
    exact (congrArg gain heq).mp h
  have hsize (P : RGPlanarPattern) (hP : Q.planarFatPart P ≠ 0) :
      Real.log (1 + (p/8)⁻¹) ≤ (p/8)*(rgPlanarPatternSize P : ℝ) := by
    apply hlarge.trans
    exact mul_le_mul_of_nonneg_left
      ((F.bulkDiagonal.fatSize_lower β (F.bulkDiagonal_mem_betaRange hβ)).trans
        (D.planar_fat_size β hβ ξ hξ P (Q.planar_fat_support P hP))) (by positivity)
  have hmargin : 2*D.epsilon β - (freeDimerPressure J.weights-η) +
      (u^2/2+10*m) + η*Real.log (max 1 ((3*C₀.ordinaryMass)/u)) ≤ -p/2 := by
    have hp' := hpressure i
    rw [hw]
    rw [hu₂]
    have he := heps.le.trans (min_le_right _ _)
    dsimp only [D] at *
    nlinarith only [hηeq,he,hp',hsmall,hp]
  have hdet : ∀ P c, vacuumPlanarSplitCoefficient Q J.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L (M i) c P).2.2 J.weights).det ≠ 0 := by
    intro P c hn
    cases P with
    | inl P =>
      cases c
      · change (selectedPatchMatrix (firstTreeCanonicalInputData L (M i) (P,false)).2.2 J.weights).det ≠ 0
        rw [firstTreeCanonicalInputData_thin_matrix, det_one]
        exact one_ne_zero
      · have hP : Q.planarFatPart P ≠ 0 := by
          intro hz
          exact hn (by simp [vacuumPlanarSplitCoefficient, firstTreeCanonicalInputCoefficient, hz])
        exact norm_pos_iff.mp ((Real.exp_pos _).trans_le (hpack P hP).1)
    | inr e =>
      have he : selectedPatchMatrix (vacuumPlanarInputPatch L (M i) c (.inr e)).2.2 J.weights = 1 := by
        ext z w
        fin_cases z
        fin_cases w
        simp [selectedPatchMatrix, vacuumPlanarInputPatch]
      rw [he,det_one]
      exact one_ne_zero
  obtain ⟨hpatt, _⟩ := vacuumPlanarSplitActivity_withSizeReserve_le_of_gram_and_packing
    Q J z u m 1 p η hm zero_le_one hp A B hGram L (M i) hmargin hpack hsize hσ.le le_rfl
  let activity (U : TorusFirstTreesPlanarInput) := ENNReal.ofReal (Real.exp (σ * U.edges.card)) *
    ∑ c, vacuumPlanarSplitActivity Q J.weights L (M i) B u m 1 c U
  let ordinary (U : TorusFirstTreesPlanarInput) := if U.isRight then 0 else activity U
  let line := vacuumPlanarAbsorbedLine (fun x => (firstIntegrationSpatialWeight μ x : ℂ) * f x)
  let supp := TorusFirstTreesPlanarInput.support
  have hA := hroot hβ ξ hξ ordinary (by simpa [ordinary, activity] using hpatt)
    (by intro e; simp [ordinary])
  have hline x : (∑' y, line x y) ≤ ENNReal.ofReal G₀ :=
    vacuumPlanarAbsorbedWeightedLine_row_le f le_rfl hWeighted.1 hWeighted.2 x
  have hsymm x y : line x y = line y x := by
    simp only [line, vacuumPlanarAbsorbedLine]
    rw [add_comm]
  have hRooted x : firstTreePatternSeries supp ordinary line x ≤ B₀ :=
    firstTreePatternSeries_bound supp ordinary line (p/4/16) (by positivity) _ _ hline (by
      intro y
      refine (le_of_eq (tsum_congr fun u => ?_)).trans (hA y)
      by_cases hu : y ∈ supp u <;> simp [supp, hu]) x
  let root : Finset HexVertex := {(x,false), (x,true)}
  let row (k : ℕ) (U : Fin (k+1) → TorusFirstTreesPlanarInput) (h : VacuumBarePlanarHistory U) :=
    physicalT3NativeUVPlanarRow D β ξ J.weights f U h
  let reserve (k : ℕ) (U : Fin (k+1) → TorusFirstTreesPlanarInput) (h : VacuumBarePlanarHistory U) :=
    (∏ v, Real.exp (σ * (U v).edges.card)) *
      vacuumBarePlanarLineWeight U (firstIntegrationSpatialWeight μ) h
  let scaled (k : ℕ) (U : Fin (k+1) → TorusFirstTreesPlanarInput) (h : VacuumBarePlanarHistory U) :=
    ((reserve k U h : ℝ) : ℂ) * row k U h
  let rooted (k : ℕ) (U : Fin (k+1) → TorusFirstTreesPlanarInput) (h : VacuumBarePlanarHistory U) :=
    if ∃ v, ∃ a ∈ root, a ∈ supp (U v) then scaled k U h else 0
  have hReserve k U h : 0 ≤ reserve k U h := by
    refine mul_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _) ?_
    unfold vacuumBarePlanarLineWeight vacuumCoordinateLineWeight
    exact Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  have hNorm k U h : ‖scaled k U h‖ = weighted ⟨k, U, h⟩ := by
    dsimp only [scaled, weighted, row]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hReserve k U h), hw]
  have hTuple (k : ℕ) (U : Fin (k+1) → TorusFirstTreesPlanarInput) :
      (∑' h, ENNReal.ofReal ‖scaled k U h‖) ≤
        firstTreePatternTupleWeight supp ordinary line U / ((k+1).factorial : ℝ≥0∞) := by
    as_aux_lemma =>
      by_cases hOrd : ∀ v, (U v).isRight = false
      · have he : (∏ v, ordinary (U v)) = ∏ v, activity (U v) := by
          exact Finset.prod_congr rfl fun v _ => by
            unfold ordinary
            rw [hOrd v]
            rfl
        have hAct : firstTreePatternTupleWeight supp ordinary line U =
            firstTreePatternTupleWeight supp activity line U := by
          unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
          simp only [he]
        rw [hAct]
        simp only [scaled, norm_mul, Complex.norm_real, fun h => Real.norm_of_nonneg (hReserve k U h)]
        exact physicalT3_nativeUVPlanarTupleMass_of_patchBounds Q (P.fast i) z (P.O i z)
          J (P.covariance_eq i z) u A B hGram L (M i) m σ hm hdet
          (firstIntegrationSpatialWeight μ) (fun _ => Real.exp_nonneg _) (hl 0) (hm' 0) U
      · have ⟨v, hv⟩ := not_forall.mp hOrd
        have hV : (U v).isRight = true := Bool.eq_true_of_ne_false hv
        have hz (h : VacuumBarePlanarHistory U) : row k U h = 0 := by
          unfold row physicalT3NativeUVPlanarRow
          have hp : vacuumPlanarAllocatedAmplitude D β ξ J.weights (U v) [] = 0 := by
            simp [vacuumPlanarAllocatedAmplitude, hV]
          rw [Finset.prod_eq_zero (Finset.mem_univ v) hp, mul_zero, zero_mul]
        simp only [scaled, hz, mul_zero, norm_zero, ENNReal.ofReal_zero, tsum_zero]
        exact bot_le
  have hMass := vacuumRootedHistory_mass_le_of_tupleBounds supp root ordinary line hsymm B₀ 1 hRooted
    (fun _ => VacuumBarePlanarHistory) rooted (by
      intro k U
      by_cases hR : ∃ v, ∃ a ∈ root, a ∈ supp (U v)
      · simpa only [rooted, ite_eq_left hR, one_mul] using hTuple k U
      · simp only [rooted, ite_eq_right hR, norm_zero, ENNReal.ofReal_zero, tsum_zero, le_refl])
  have hcard : root.card = 2 := by simp [root]
  rw [one_mul, hcard, Nat.cast_ofNat] at hMass
  have he (k : ℕ) (U : Fin (k+1) → TorusFirstTreesPlanarInput) :
      (∃ v, ∃ j : Bool, (x, j) ∈ (U v).support) ↔ ∃ v, ∃ a ∈ root, a ∈ supp (U v) := by
    constructor
    · rintro ⟨v, j, hj⟩
      exact ⟨v, (x,j), by cases j <;> simp [root], hj⟩
    · rintro ⟨v, a, ha, hv⟩
      simp only [root, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact ⟨v, false, hv⟩
      · exact ⟨v, true, hv⟩
  refine (le_of_eq (tsum_congr fun a => ?_)).trans
    (hMass.trans hB₀)
  by_cases ha : ∃ v, ∃ j : Bool, (x, j) ∈ (a.2.1 v).support
  · simp only [ite_eq_left ha, rooted, ite_eq_left ((he _ _).mp ha), hNorm]
    cases a with
    | mk k a => cases a; rfl
  · simp only [ite_eq_right ha, rooted, ite_eq_right (mt (he _ _).mpr ha), norm_zero, ENNReal.ofReal_zero]

/-- Sum the small absolute ultraviolet mass over orders, retaining the
per-cell normalization of the native bulk vacuum logarithm. -/
theorem physicalT3_nativeUVPlanarOrders_small_on_member
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {support p : ℝ} (hSupport : 0 < support) (hp : 0 < p) :
    ∃ cap > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
      (∀ i : W.weights, p ≤ freeDimerPressure i.val) →
    ∀ C : ℝ, 0 < C →
    ∀ᶠ β : ℝ in atTop, let D := F.slice β
    ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
      (_Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
      (i : W.weights) (z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar),
    let f := physicalVacuumNativeLatticeRow (P.fast i) z (P.O i z) 0
    let order := physicalT3NativeUVPlanarOrder D β ξ i.val f
    Summable (fun k => ‖order k‖) ∧ (∑' k, ‖order k‖) ≤ C := by
  obtain ⟨cap, hcap, hData⟩ := physicalT3_nativeUVPlanarSeries_small_on_member F hexistence hparity hSupport hp
  refine ⟨cap, hcap, ?_⟩
  intro W s b P hs hPressure C hC
  obtain ⟨μ, σ, hμ, hσ, hData⟩ := hData P hs hPressure
  filter_upwards [hData C hC] with β hData
  intro D hβ ξ hξ Q i z f order
  let I (k : ℕ) := Σ U : Fin (k+1) → TorusFirstTreesPlanarInput, VacuumBarePlanarHistory U
  let row (k : ℕ) (a : I k) := physicalT3NativeUVPlanarRootedRow D β ξ i.val f a.1 a.2
  have hMass := hData hβ ξ hξ Q i z 0
  dsimp only at hMass
  have hBound : (∑' a : Σ k, I k, ENNReal.ofReal ‖row a.1 a.2‖) ≤ ENNReal.ofReal C := by
    refine (ENNReal.tsum_le_tsum fun a => ?_).trans hMass
    have hRoot := physicalT3_nativeUVPlanarCells_mem_iff a.2.1 (0 : HexCoord)
    by_cases ha : 0 ∈ physicalT3NativeUVPlanarCells a.2.1
    swap
    · have hNo := mt hRoot.mpr ha
      rw [ite_eq_right hNo]
      simp [row, physicalT3NativeUVPlanarRootedRow, ha]
    rw [ite_eq_left (hRoot.mp ha)]
    apply ENNReal.ofReal_le_ofReal
    have hn : 1 ≤ ((physicalT3NativeUVPlanarCells a.2.1).card : ℝ) :=
      by exact_mod_cast Finset.card_pos.mpr ⟨0, ha⟩
    rw [show row a.1 a.2 = _ from ite_eq_left ha, norm_div, Complex.norm_natCast]
    apply (div_le_self (norm_nonneg _) hn).trans
    apply le_mul_of_one_le_left (norm_nonneg _)
    refine one_le_mul_of_one_le_of_one_le ?_ ?_
    · exact Finset.one_le_prod₀ fun v _ => Real.one_le_exp (mul_nonneg hσ.le (Nat.cast_nonneg _))
    · unfold vacuumBarePlanarLineWeight vacuumCoordinateLineWeight
      exact Finset.one_le_prod₀ fun _ _ => Real.one_le_exp (mul_nonneg hμ.le (Real.sqrt_nonneg _))
  rw [ENNReal.tsum_sigma'] at hBound
  have hAbs (k : ℕ) : Summable (fun a : I k => ‖row k a‖) := by
    have hfin : (∑' a : I k, ENNReal.ofReal ‖row k a‖) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.le_tsum k).trans hBound)
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hfin
  have hOrd (k : ℕ) : ENNReal.ofReal ‖order (k+1)‖ ≤ ∑' a : I k, ENNReal.ofReal ‖row k a‖ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hAbs k)]
    exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm (hAbs k))
  have hFin : (∑' k, ENNReal.ofReal ‖order k‖) ≤ ENNReal.ofReal C := by
    rw [tsum_eq_zero_add' ENNReal.summable, show order 0 = 0 from rfl,
      norm_zero, ENNReal.ofReal_zero, zero_add]
    exact (ENNReal.tsum_le_tsum hOrd).trans hBound
  have hSum : Summable (fun k => ‖order k‖) := by
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hFin)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hSum] at hFin
  refine ⟨hSum, ?_⟩
  have hnonneg : 0 ≤ ∑' k, ‖order k‖ := tsum_nonneg fun _ => norm_nonneg _
  simpa only [ENNReal.toReal_ofReal hnonneg] using ENNReal.toReal_le_of_le_ofReal hC.le hFin

end

end TiltedIsing.Impl.RG.Packet3
