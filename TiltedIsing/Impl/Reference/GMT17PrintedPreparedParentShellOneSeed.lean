-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBound
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentBareAddresses
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDepthMass
import TiltedIsing.Impl.Reference.GMT17NativeChartEndpointAdmission
import TiltedIsing.Impl.Reference.GMT17NativeChartProductTopControl
import TiltedIsing.Impl.RG.O4ReferenceLaterShellSampledFirstBudget
import Mathlib.Tactic

/-! # The printed shell-one seed in the joined receiving norm -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The shell-zero input is the full bare checkerboard kernel. At zero
incoming ratio it is used directly, with no kinetic insertion. -/
@[expose] noncomputable def printedPreparedTopInput (a : ℝ) : KernelRoots chartCellFermi :=
  ⟨BareEndpoint, printedPreparedBareTerm a, fun _ => true⟩

/-- All signed shell-zero outputs of the bare interaction, at the actual
product-top pairing. The index retains the all-slow term of each bare endpoint and every
fast unary and ordered branching term. -/
@[expose] noncomputable def printedPreparedTopOutput
    (D : InfraredShellData) (a : ℝ) : KernelRoots chartCellFermi :=
  (printedPreparedTopInput a).contract
    ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0)))

/-- The inherited seed at shell one. Each top output is field-normalized
once at the prescribed receiving ratio, then prepared with the printed
quadratic and quartic subtractions. The prescribed fresh quartic at
shell one is inserted by the positive-shell recursion. -/
@[expose] noncomputable def printedPreparedShellOneSeed
    (D : InfraredShellData) (a z₁ : ℝ) : KernelRoots chartCellFermi :=
  (printedPreparedTopOutput D a).map (fun K =>
    printedPreparedReceivingRepresentative D 1 (K.normalize (1 + (z₁ : ℂ))))

private theorem shellOneTop_pretrimMass
    (D : InfraredShellData) (a z₁ : ℝ) {κ b c₁ cΓ x : ℝ}
    (P : JetKernelTreeShellControl
      ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0)))
      (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D 0) c₁ cΓ)
    (hκ : 0 ≤ κ) (hb : 0 < b) (hz : |z₁| ≤ 1 / 96)
    (hreserve : 1 / Real.sqrt (2 * (1 - (1 / 96 : ℝ))) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hx : 0 ≤ x) (hbare : wickJoinedNormAt (chartCellBare a) κ b (infraredScale D 0) ≤
      ENNReal.ofReal x) (hsmall : (c₁ / cΓ) * x ≤ 1) :
    let O := printedPreparedTopOutput D a
    let ζ : ℂ := 1 + (z₁ : ℂ)
    let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
    (∑' i, (wickJoinedReweight ((O.term i).normalize ζ) κ
      (infraredScale D 0)).pretrimNorm κ b (infraredScale D 0)) ≤
        ENNReal.ofReal ((6 + L) * x) := by
  intro O ζ L
  let s := infraredScale D 0
  let R := printedPreparedTopInput a
  let g := (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
  have hζ : ‖ζ - 1‖ ≤ 1 / 96 := by
    simpa only [ζ, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hz
  have hnorm : 1 - (1 / 96 : ℝ) ≤ ‖ζ‖ := by
    have h := norm_sub_le ζ (ζ - 1)
    rw [sub_sub_cancel, norm_one] at h
    linarith
  have hne : ζ ≠ 0 := by
    intro he
    rw [he, norm_zero] at hnorm
    norm_num at hnorm
  have hres : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have h := one_div_le_one_div_of_le
      (show 0 < Real.sqrt (2 * (1 - (1 / 96 : ℝ))) by positivity)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hnorm (by norm_num : 0 ≤ (2 : ℝ))))
    linarith only [h, hreserve]
  have hR : (∑' i, wickJoinedNormAt (R.term i) κ b s) ≤ ENNReal.ofReal x := by
    change (∑' e : BareEndpoint, wickJoinedNormAt (printedPreparedBareTerm a e) κ b s) ≤ _
    rw [printedPreparedBareTerm_joinedMass]
    exact hbare
  have hfast := joinedContract_pretrimMass R g P hκ hb ζ hne hζ hres hx hR hsmall
  have hcarry (i : R.Ix) :
      (wickJoinedReweight ((R.term i).normalize ζ) κ s).pretrimNorm κ b s ≤
        4 * wickJoinedNormAt (R.term i) κ b s := by
    have hcomm : wickJoinedReweight ((R.term i).normalize ζ) κ s =
        (wickJoinedReweight (R.term i) κ s).normalize ζ := by
      apply JetKernel.ext_value
      funext n l x
      simp only [wickJoinedReweight, JetKernel.normalize]
      ac_rfl
    rw [hcomm, ← wickJoinedReweight_normAt (R.term i) κ b s P.scale_pos.le]
    exact o4SampledFullCarry_pretrimNorm_le _ ζ hζ κ b s hb.le P.scale_pos
  have hcarryMass : (∑' i : R.Ix,
      (wickJoinedReweight ((R.term i).normalize ζ) κ s).pretrimNorm κ b s) ≤
        ENNReal.ofReal (4 * x) := by
    refine (ENNReal.tsum_le_tsum hcarry).trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_ofNat]
    exact mul_le_mul_right hR _
  change (∑' i : R.Ix ⊕ PrintedFastIx R.Ix, _) ≤ _
  rw [ENNReal.summable.tsum_sum ENNReal.summable]
  refine (add_le_add hcarryMass hfast).trans ?_
  have hlam : 0 ≤ c₁ / cΓ := div_nonneg P.line_pos.le P.gram_pos.le
  have hL : 0 ≤ L := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity : 0 ≤ L * x + 2 * (c₁ / cΓ) * x ^ 2)]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 2 * x by positivity)
  nlinarith only [h]

/-- Shell one starts with the actual small bare interaction. The cap
and the minimum degree reserve are chosen first. At every permitted
rate and reserve the inherited seed is irrelevant address by address,
with finite raw pre-trim masses and summed receiving mass linear in
the bare activity. The bound and coupling radius precede the activity
and outgoing ratio. -/
theorem printedPreparedShellOneSeed_joinedMass (D : InfraredShellData) :
    ∃ cap bMin : ℝ, 0 < cap ∧ 1 ≤ bMin ∧
      ∀ (κ b : ℝ), 0 < κ → κ ≤ cap → bMin ≤ b →
        ∃ A r : ℝ, 0 < A ∧ 0 < r ∧
          ∀ (a z₁ : ℝ), |a| < r → |z₁| ≤ 1 / 96 →
            let O := printedPreparedTopOutput D a
            let S := printedPreparedShellOneSeed D a z₁
            (∀ i, (wickJoinedReweight ((O.term i).normalize (1 + (z₁ : ℂ)))
              κ (infraredScale D 0)).pretrimNorm κ b (infraredScale D 0) < ⊤) ∧
            (∀ i, (S.term i).IsIrrelevant) ∧
            (∑' i, wickJoinedNormAt (S.term i) κ b (infraredScale D 1)) ≤
              ENNReal.ofReal (A * |a|) := by
  obtain ⟨c, hc, hreceiving⟩ := printedPreparedReceivingRepresentative_joinedNormAt_le D
  obtain ⟨k, c₁, cΓ, hk, hc₁, hcΓ, htop⟩ := chartTwoStartUnit_productTopShellControl D
  let cap := min c (k / 2)
  let v := 1 / Real.sqrt (2 * (1 - (1 / 96 : ℝ)))
  let bMin := max 1 (4 * Real.sqrt cΓ / (1 - v))
  have hv : v < 1 := by
    dsimp only [v]
    rw [div_lt_one (by positivity)]
    exact (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr (by norm_num)
  refine ⟨cap, bMin, lt_min hc (by positivity), le_max_left _ _, ?_⟩
  intro κ b hκ hcap hbMin
  have hb : 1 ≤ b := (le_max_left _ _).trans hbMin
  have hb' : 0 < b := zero_lt_one.trans_le hb
  obtain ⟨B, hB, hreceive⟩ := hreceiving κ hκ (hcap.trans (min_le_left _ _))
  obtain ⟨P⟩ := htop (0 : JetFlowLocalVector)
  have hrate : κ * Real.sqrt (Real.sqrt 2) ≤ k := by
    have h := hcap.trans (min_le_right c (k / 2))
    have hs : Real.sqrt (Real.sqrt 2) ≤ 2 :=
      (Real.sqrt_le_sqrt (show Real.sqrt 2 ≤ 2 by norm_num)).trans (by norm_num)
    calc
      _ ≤ κ * 2 := mul_le_mul_of_nonneg_left hs hκ.le
      _ ≤ k := by linarith
  let P' := P.lowerRate (show 0 ≤ κ * Real.sqrt (Real.sqrt 2) by positivity) hrate
  have hres : v + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have h := (le_max_right (1 : ℝ) (4 * Real.sqrt cΓ / (1 - v))).trans hbMin
    have hh := (div_le_iff₀ (sub_pos.mpr hv)).mp h
    have hlast : 4 * (Real.sqrt cΓ / b) ≤ 1 - v := by
      rw [← mul_div_assoc, div_le_iff₀ hb', mul_comm (1 - v)]
      exact hh
    linarith only [hlast]
  let ε : ConditionalRGDegreeParameter :=
    ⟨(2 * b)⁻¹, by positivity, by
      exact inv_lt_one_of_one_lt₀ (by linarith : 1 < 2 * b)⟩
  have hbε : b ≤ ε.val⁻¹ := by
    change b ≤ ((2 * b)⁻¹)⁻¹
    rw [inv_inv]
    linarith
  let θ : {r : ℝ // 0 < r} := ⟨κ, hκ⟩
  obtain ⟨r₀, M, hr₀, hM, hbare⟩ := chartPhysicalBare_admitted ε D.dStar (κ / Real.sqrt 2)
    (div_pos hκ (by positivity))
  have hθ : (⟨Real.sqrt 2 * (κ / Real.sqrt 2), by positivity⟩ : {r : ℝ // 0 < r}) = θ := by
    apply Subtype.ext
    dsimp only [θ]
    field_simp
  let lam := c₁ / cΓ
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  have hL : 0 ≤ L := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
  let r := min r₀ ((max 1 (lam * M))⁻¹)
  refine ⟨B * (6 + L) * M, r, by positivity,
    lt_min hr₀ (inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))), ?_⟩
  intro a z₁ ha hz O S
  let x := M * |a|
  have hx : 0 ≤ x := by positivity
  have hbare' := (hbare a (ha.trans_le (min_le_left _ _))).2.2
  rw [hθ] at hbare'
  have hV : wickJoinedNormAt (chartCellBare a) κ b (infraredScale D 0) ≤ ENNReal.ofReal x := by
    rw [← chartPhysicalBare_toJetKernel a, show infraredScale D 0 = D.dStar.val by simp [infraredScale]]
    exact (wickJoinedNormAt_toJetKernel_le_endpointNorm (chartPhysicalBare a)
      ε D.dStar θ b hb'.le hbε).trans hbare'
  have hsmall : lam * x ≤ 1 := by
    rw [show lam * x = (lam * M) * |a| by simp only [x, mul_assoc]]
    have hmax : 0 < max 1 (lam * M) := zero_lt_one.trans_le (le_max_left _ _)
    exact (mul_le_mul (le_max_right _ _) (ha.le.trans (min_le_right _ _))
      (abs_nonneg a) hmax.le).trans_eq (mul_inv_cancel₀ hmax.ne')
  have hmass := shellOneTop_pretrimMass D a z₁ P' hκ.le hb' hz hres hx hV hsmall
  let N (i : O.Ix) := (wickJoinedReweight ((O.term i).normalize (1 + (z₁ : ℂ)))
    κ (infraredScale D 0)).pretrimNorm κ b (infraredScale D 0)
  have hN (i : O.Ix) : N i < ⊤ :=
    (ENNReal.le_tsum i).trans_lt (hmass.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hN, fun i => (hreceive b hb 0 _ (hN i)).1, ?_⟩
  calc
    _ ≤ ∑' i : O.Ix, ENNReal.ofReal B * N i :=
      ENNReal.tsum_le_tsum (fun i => (hreceive b hb 0 _ (hN i)).2.1)
    _ = ENNReal.ofReal B * ∑' i : O.Ix, N i := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal ((6 + L) * x) := mul_le_mul_right hmass _
    _ = _ := by rw [← ENNReal.ofReal_mul hB.le]; congr 1; dsimp only [x]; ring

end TiltedIsing.Impl.Reference.GMT17Printed
