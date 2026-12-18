-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTopHigh
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineHigh
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioScheduleHigh
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedHigh
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedReceiving
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchTuple
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedSeed
import TiltedIsing.Impl.RG.JetKernelChosenFlowConstants
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import TiltedIsing.Impl.Reference.GMT17NativeChartProductTopControl
import TiltedIsing.Impl.Reference.GMT17NativeChartEndpointAdmission
import TiltedIsing.Impl.RG.O4ReferenceLaterShellSampledFirstBudget
import Mathlib.Tactic

/-! # The actual shell-one high-degree seed -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem shellOneSeed_high_joined_of_top (D : InfraredShellData) (a z₁ : ℝ)
    {κ b c₁ cΓ x y : ℝ} (hκ : 0 ≤ κ) (hb : 1 ≤ b)
    (G : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0)))
      (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D 0) c₁ cΓ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hsmall : (c₁ / cΓ) * x ≤ 1) :
    let z : ℂ := 1 + (z₁ : ℂ)
    let U := printedPreparedTopInput a
    let s := infraredScale D 0
    let t := infraredScale D 1
    ‖z - 1‖ ≤ 1 / 96 →
    1 / Real.sqrt (2 * ‖z‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
    (∑' i, wickJoinedNormAt (U.term i) κ b s) ≤ ENNReal.ofReal x →
    (∑' i, wickJoinedNormAt (chartHigherDegree (U.term i)) κ b s) ≤ ENNReal.ofReal y →
    (∑' i, wickJoinedNormAt (chartHigherDegree ((printedPreparedShellOneSeed D a z₁).term i)) κ b t) ≤
      ENNReal.ofReal ((4 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2) * y +
        2 * (c₁ / cΓ) * x ^ 2) := by
  intro z U s t hz hres hU hHigh
  let g := (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
  let A := JetKernelOneStepCanonicalSelfIndex × U.Ix
  let B := (r : ℕ) × JetKernelOneStepColorDatum (r + 2) × (Fin (r + 2) → U.Ix)
  let K (i : A) := (JetKernel.oneStepCanonicalSelf g i.1 (U.term i.2)).normalize z
  let J (i : B) := ((JetKernel.oneStepColorContraction g (i.1 + 2) i.2.1 (U.term ∘ i.2.2)).smul
    ((Nat.factorial (i.1 + 2) : ℂ)⁻¹)).normalize z
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  let lam := c₁ / cΓ
  have hlam : 0 ≤ lam := div_nonneg G.line_pos.le G.gram_pos.le
  have hL : 0 ≤ L := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    dsimp only [L]; positivity
  have hne : z ≠ 0 := by
    intro h
    norm_num [h] at hz
  have ht : t = s / 2 := infraredScale_succ D 0
  have hslow : (∑' i, wickJoinedNormAt (chartHigherDegree ((U.term i).normalize z)) κ b t) ≤
      ENNReal.ofReal (4 * y) := by
    have hPoint (i : U.Ix) :
        wickJoinedNormAt (chartHigherDegree ((U.term i).normalize z)) κ b t ≤
          4 * wickJoinedNormAt (chartHigherDegree (U.term i)) κ b s := by
      let H := chartHigherDegree (U.term i)
      let V := wickJoinedReweight H κ s
      have he : wickJoinedReweight (H.normalize z) κ s = V.normalize z := by
        apply JetKernel.ext_value
        funext n l x
        simp only [V, wickJoinedReweight, JetKernel.normalize]
        ac_rfl
      rw [mixedMark_high_normalize, ht]
      exact (wickJoinedNormAt_half_le_reweight_pretrim _ _ _ _ hκ G.scale_pos).trans
        (by rw [he, ← wickJoinedReweight_normAt H κ b s G.scale_pos.le]
            exact o4SampledFullCarry_pretrimNorm_le V z hz κ b s (zero_le_one.trans hb) G.scale_pos)
    refine (ENNReal.tsum_le_tsum hPoint).trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
    exact mul_le_mul_right hHigh _
  have hself : (∑' i, wickJoinedNormAt (chartHigherDegree (K i)) κ b t) ≤ ENNReal.ofReal (L * y) := by
    have h := mixedMark_self_joinedPretrim_le G hκ (zero_lt_one.trans_le hb) z hz hres
      (fun i => chartHigherDegree (U.term i)) hHigh
    refine (ENNReal.tsum_le_tsum (fun i : A => ?_)).trans h
    dsimp only [K]
    rw [mixedMark_high_unary_eq g i.1 (U.term i.2) z, ht]
    exact mixedMark_high_half_le _ hκ G.scale_pos
  have hbranch : (∑' i, wickJoinedNormAt (chartHigherDegree (J i)) κ b t) ≤ ENNReal.ofReal (2 * lam * x ^ 2) := by
    have h := schedule_branch_pretrim_le G hκ (zero_lt_one.trans_le hb) z hne hres U.term hx hU hsmall
    refine (ENNReal.tsum_le_tsum (fun i : B => ?_)).trans h
    rw [ht]
    exact mixedMark_high_half_le (J i) hκ G.scale_pos
  let f := Sum.elim (fun i : U.Ix => wickJoinedNormAt (chartHigherDegree ((U.term i).normalize z)) κ b t)
    (Sum.elim (fun i : A => wickJoinedNormAt (chartHigherDegree (K i)) κ b t)
      (fun i : B => wickJoinedNormAt (chartHigherDegree (J i)) κ b t))
  have hf (i : U.Ix ⊕ A ⊕ B) :
      wickJoinedNormAt (chartHigherDegree ((printedPreparedShellOneSeed D a z₁).term i)) κ b t = f i := by
    rcases i with i | (i | i)
    · change wickJoinedNormAt
        (chartHigherDegree (printedPreparedReceivingRepresentative D 1 ((U.term i).normalize z))) κ b t = _
      rw [printedPreparedReceivingRepresentative_high_eq D 1 ((U.term i).normalize z)]
      rfl
    · change wickJoinedNormAt (chartHigherDegree (printedPreparedReceivingRepresentative D 1 (K i))) κ b t = _
      rw [printedPreparedReceivingRepresentative_high_eq D 1 (K i)]
      rfl
    · change wickJoinedNormAt (chartHigherDegree (printedPreparedReceivingRepresentative D 1 (J i))) κ b t = _
      rw [printedPreparedReceivingRepresentative_high_eq D 1 (J i)]
      rfl
  change (∑' i : U.Ix ⊕ A ⊕ B, _) ≤ _
  simp_rw [hf]
  dsimp only [f]
  rw [ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.summable.tsum_sum ENNReal.summable]
  exact (add_le_add hslow (add_le_add hself hbranch)).trans_eq (by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity : 0 ≤ 2 * lam * x ^ 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring)

/-- The actual recursively prepared shell-one seed is quadratic
above degree four. The rate can be shared with the mixed line
schedule and the degree reserve can be chosen arbitrarily large. -/
theorem printedPreparedShellOneSeed_high_joinedMass (D : InfraredShellData) :
    ∃ cap b₀ : ℝ, 0 < cap ∧ 1 ≤ b₀ ∧
      ∀ κ b : ℝ, 0 < κ → κ ≤ cap → b₀ ≤ b →
        ∃ r Q : ℝ, 0 < r ∧ 0 < Q ∧ ∀ a z₁ : ℝ, |a| ≤ r → |z₁| ≤ 1 / 96 →
          let S := printedPreparedShellOneSeed D a z₁
          (∑' i, wickJoinedNormAt (chartHigherDegree (S.term i)) κ b (infraredScale D 1)) ≤
            ENNReal.ofReal (Q * |a| ^ 2) := by
  obtain ⟨cap₀, c₁, cΓ, hcap₀, h₁, hΓ, HT⟩ := chartTwoStartUnit_productTopShellControl D
  obtain ⟨b₀, hb₀, hGram, _⟩ := jetFlow_choose_degree 1 cΓ
  refine ⟨cap₀ / 2, b₀, half_pos hcap₀, hb₀, ?_⟩
  intro κ b hκ hk hb
  have hb₁ := hb₀.trans hb
  have hb' := zero_lt_one.trans_le hb₁
  let s := infraredScale D 0
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  obtain ⟨G⟩ := HT (0 : JetFlowLocalVector)
  have hRoot : Real.sqrt (Real.sqrt 2) ≤ 2 :=
    (Real.sqrt_le_sqrt (show Real.sqrt 2 ≤ 2 by norm_num)).trans (by norm_num)
  have hrate : κ * Real.sqrt (Real.sqrt 2) ≤ cap₀ :=
    (mul_le_mul_of_nonneg_left hRoot hκ.le).trans (by linarith only [hk])
  let G' := G.lowerRate (by positivity : 0 ≤ κ * Real.sqrt (Real.sqrt 2)) hrate
  have hRes (z : ℂ) (hz : ‖z - 1‖ ≤ 1 / 96) :
      1 / Real.sqrt (2 * ‖z‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have h := jetSharp_normalization_reserve z hz
    rw [Real.rpow_neg (by positivity), ← one_div, ← Real.sqrt_eq_rpow] at h
    have hWeight := div_le_div_of_nonneg_left (Real.sqrt_nonneg cΓ) (zero_lt_one.trans_le hb₀) hb
    linarith only [h, (mul_le_mul_of_nonneg_left hWeight (by norm_num : (0 : ℝ) ≤ 4)).trans hGram]
  obtain ⟨r₂, Y, hr₂, hY, HY⟩ := printedPreparedTopInput_high_joinedMass κ b s hκ hb₁ hs
  let ε : ConditionalRGDegreeParameter :=
    ⟨(2 * b)⁻¹, by positivity, inv_lt_one_of_one_lt₀ (by linarith : 1 < 2 * b)⟩
  have hbε : b ≤ ε.val⁻¹ := by
    change b ≤ ((2 * b)⁻¹)⁻¹
    rw [inv_inv]
    linarith
  let κ' : {r : ℝ // 0 < r} := ⟨κ, hκ⟩
  obtain ⟨r₁, X, hr₁, hX, HX⟩ := chartPhysicalBare_admitted ε D.dStar (κ / Real.sqrt 2) (by positivity)
  have hκ' : (⟨Real.sqrt 2 * (κ / Real.sqrt 2), by positivity⟩ : {r : ℝ // 0 < r}) = κ' := by
    apply Subtype.ext
    dsimp only [κ']
    field_simp
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  let lam := c₁ / cΓ
  have hlam : 0 < lam := div_pos h₁ hΓ
  have hL : 0 ≤ L := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    dsimp only [L]; positivity
  let r := min r₂ (min (r₁ / 2) (1 / (1 + lam * X)))
  refine ⟨r, (4 + L) * Y + 2 * lam * X ^ 2, lt_min hr₂ (lt_min (half_pos hr₁) (by positivity)),
    by positivity, ?_⟩
  intro a z₁ ha hz S
  have ha₁ : |a| < r₁ := (ha.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hr₁)
  have hbare := (HX a ha₁).2.2
  rw [hκ'] at hbare
  have hX' : (∑' i, wickJoinedNormAt ((printedPreparedTopInput a).term i) κ b s) ≤ ENNReal.ofReal (X * |a|) := by
    change (∑' e, wickJoinedNormAt (printedPreparedBareTerm a e) κ b s) ≤ _
    rw [printedPreparedBareTerm_joinedMass, ← chartPhysicalBare_toJetKernel a, show s = D.dStar.val by simp [s, infraredScale]]
    exact (wickJoinedNormAt_toJetKernel_le_endpointNorm (chartPhysicalBare a) ε D.dStar κ' b hb'.le hbε).trans hbare
  have hsmall : lam * (X * |a|) ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < 1 + lam * X by positivity)).mp
      (ha.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith only [h, abs_nonneg a]
  let z : ℂ := 1 + (z₁ : ℂ)
  have hz' : ‖z - 1‖ ≤ 1 / 96 := by
    simpa only [z, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hz
  exact (shellOneSeed_high_joined_of_top D a z₁ hκ.le hb₁ G' (by positivity) (by positivity)
    hsmall hz' (hRes _ hz') hX' (HY a (ha.trans (min_le_left _ _)))).trans_eq (by congr 1; ring)

/-- All actual folded line schedules have quadratic higher-degree
mass. The ordinary radius and both reserves precede the line and
fresh cuts. -/
theorem printedFixedRatioFoldedLineSchedule_higherDegreeMass (D : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b : ℝ, b₀ ≤ b →
      ∃ Q ε : ℝ, 0 < Q ∧ 0 < ε ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ l, |w l| ≤ η) → (∀ l, |z l| ≤ 1 / 96) →
      ∀ (θ : ℕ → ℂ), (∀ l, ‖θ l‖ ≤ 1) → ∀ cut j : ℕ,
        let S := printedFixedRatioFoldedLineSchedule D a w z cut θ
        let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
        (∑' i, wickJoinedNormAt (chartHigherDegree ((S.input ζ j).term i)) κ b (infraredScale D (j + 1))) ≤
          ENNReal.ofReal (Q * η ^ 2) := by
  obtain ⟨p, hp, H⟩ := printedFixedRatioFoldedLineSchedule_higherDegreeMass_of_seed D
  obtain ⟨q, bS, hq, hbS, HS⟩ := printedPreparedShellOneSeed_high_joinedMass D
  refine ⟨min p q, lt_min hp hq, ?_⟩
  intro κ hκ h
  obtain ⟨bM, hbM, HM⟩ := H κ hκ (h.trans (min_le_left _ _))
  refine ⟨max bM bS, hbM.trans (le_max_left _ _), ?_⟩
  intro b hb
  obtain ⟨r, Q, hr, hQ, HS⟩ := HS κ b hκ (h.trans (min_le_right _ _)) ((le_max_right _ _).trans hb)
  obtain ⟨Q', δ, hQ', hδ, HM⟩ := HM b ((le_max_left _ _).trans hb) Q hQ.le
  refine ⟨Q', min δ r, hQ', lt_min hδ hr, ?_⟩
  intro η hη hε a w z ha hw hz θ hθ cut j
  have hSeed := HS a (z 1) (ha.trans (hε.trans (min_le_right _ _))) (hz 1)
  refine HM η hη (hε.trans (min_le_left _ _)) a w z ha hw hz (hSeed.trans ?_) θ hθ cut j
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ha 2) hQ.le)

end TiltedIsing.Impl.Reference.GMT17Printed
