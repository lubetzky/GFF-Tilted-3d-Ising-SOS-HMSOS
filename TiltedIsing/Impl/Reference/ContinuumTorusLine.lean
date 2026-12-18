-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumShellMass
public import TiltedIsing.Impl.RG.ReferenceUVTorusCellLift
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniformTorus
import TiltedIsing.Impl.Reference.GMT17PureLocalTranslation
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic

/-! # Weighted spatial mass of the actual absorbed torus line -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- Integrating a nonnegative image sum over the central square unfolds it
to the full plane. The boundaries of the closed square have zero Haar mass. -/
theorem lintegral_square_images_eq (L : ℝ) (hL : 0 < L)
    (f : (ℝ × ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) (L / 2),
      ∑' n : ℤ × ℤ, f (x + (L * (n.1 : ℝ), L * (n.2 : ℝ)))) = ∫⁻ x, f x := by
  let cell (n : ℤ) := Set.Ioc (L * n - L / 2) (L * n + L / 2)
  let tile (n : ℤ × ℤ) := cell n.1 ×ˢ cell n.2
  let shift (n : ℤ × ℤ) : ℝ × ℝ := (L * (n.1 : ℝ), L * (n.2 : ℝ))
  have hcell : ∀ n : ℤ × ℤ, MeasurableSet (tile n) := fun _ =>
    measurableSet_Ioc.prod measurableSet_Ioc
  have hm : volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L / 2)) =
      volume.restrict (tile 0) := by
    rw [← show Metric.closedBall (0 : ℝ) (L / 2) ×ˢ Metric.closedBall (0 : ℝ) (L / 2) =
      Metric.closedBall (0 : ℝ × ℝ) (L / 2) from closedBall_prod_same (0 : ℝ) (0 : ℝ) _,
      Real.closedBall_eq_Icc]
    change ((volume : Measure ℝ).prod volume).restrict (_ ×ˢ _) =
      ((volume : Measure ℝ).prod volume).restrict (tile 0)
    rw [← Measure.prod_restrict]
    simp only [tile, cell, Prod.fst_zero, Prod.snd_zero, Int.cast_zero, mul_zero, zero_sub, zero_add,
      ← Measure.prod_restrict, ← restrict_Ioc_eq_restrict_Icc]
  have hdisj₁ : Pairwise (fun a b => Disjoint (cell a) (cell b)) := by
    intro a b hab
    wlog hlt : a < b generalizing a b
    · exact (this hab.symm (lt_of_le_of_ne (le_of_not_gt hlt) hab.symm)).symm
    apply Set.disjoint_left.mpr
    intro y hy hz
    have h : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show a + 1 ≤ b by omega)
    exact (not_lt_of_ge (hy.2.trans (by linarith [mul_le_mul_of_nonneg_left h hL.le]))) hz.1
  have hdisj : Pairwise (fun a b => Disjoint (tile a) (tile b)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro y hy hz
    rcases not_and_or.mp (mt (fun h : a.1 = b.1 ∧ a.2 = b.2 => Prod.ext h.1 h.2) hab) with h | h
    · exact Set.disjoint_left.mp (hdisj₁ h) hy.1 hz.1
    · exact Set.disjoint_left.mp (hdisj₁ h) hy.2 hz.2
  have hcover (x : ℝ) : x ∈ cell ⌈x / L - 1 / 2⌉ := by
    have h₁ := Int.ceil_lt_add_one (x / L - 1 / 2)
    have h₂ := Int.le_ceil (x / L - 1 / 2)
    refine ⟨?_, ?_⟩
    · change L * (⌈x / L - 1 / 2⌉ : ℤ) - L / 2 < x
      have h := (lt_div_iff₀ hL).mp (show (⌈x / L - 1 / 2⌉ : ℝ) - 1 / 2 < x / L by linarith)
      nlinarith
    · change x ≤ L * (⌈x / L - 1 / 2⌉ : ℤ) + L / 2
      have h := (div_le_iff₀ hL).mp (show x / L ≤ (⌈x / L - 1 / 2⌉ : ℝ) + 1 / 2 by linarith)
      nlinarith
  have hUnion : (⋃ n, tile n) = Set.univ := Set.eq_univ_of_forall fun x =>
    Set.mem_iUnion.mpr ⟨(⌈x.1 / L - 1 / 2⌉, ⌈x.2 / L - 1 / 2⌉), hcover x.1, hcover x.2⟩
  have hpre (n : ℤ × ℤ) : (fun x => x + shift n) ⁻¹' tile n = tile 0 := by
    ext x
    simp only [mem_preimage, tile, mem_prod, cell, shift, Prod.fst_add, Prod.snd_add,
      Prod.fst_zero, Prod.snd_zero, Int.cast_zero, mul_zero, zero_sub, zero_add, mem_Ioc]
    refine and_congr ?_ ?_ <;> exact and_congr (by constructor <;> intro h <;> linarith)
      (by constructor <;> intro h <;> linarith)
  have htranslate (n : ℤ × ℤ) :
      (∫⁻ x in tile 0, f (x + shift n)) = ∫⁻ x in tile n, f x := by
    have h := (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) (shift n)).restrict_preimage_emb
      (Homeomorph.addRight (shift n)).measurableEmbedding (tile n)
    rw [hpre n] at h
    exact h.lintegral_comp hf
  rw [hm]
  change (∫⁻ x in tile 0, ∑' n : ℤ × ℤ, f (x + shift n)) = _
  rw [lintegral_tsum (f := fun n x => f (x + shift n))
    (fun n => (hf.comp (continuous_id.add
      (continuous_const (y := shift n))).measurable).aemeasurable)]
  simp_rw [htranslate]
  rw [← lintegral_iUnion hcell hdisj, hUnion, Measure.restrict_univ]

/-- The absorbed finite line carries the same lift character as the
wrapped exterior coefficient measures. -/
theorem absorbedTorusShell_add_image (P : GMT20Parameters) (c : ℝ)
    {L : ℝ} (hL : 0 < L) (j : ℕ) (z : ℂ) (w : ℤˣ) (x : ℝ × ℝ) (a : ℤ × ℤ) :
    P.positionPropagator c L j z w (x + referenceUV_imageDisplacement L a) =
      referenceDensityTorusImageSign a * P.positionPropagator c L j z w x := by
  rw [referenceUV_imageDisplacement, P.positionPropagator_add_period c hL.ne',
    ← zsgn_add]
  simp only [zsgn, neg_one_zpow_eq_ite, referenceDensityTorusImageSign]

/-- The absorbed torus line has the same weighted Haar mass bound as its
planar counterpart. Poisson summation identifies the signed line before
absolute values are taken. The quotient norm is bounded by the norm of
each planar image, so unfolding uses the original weight
(the proof of Proposition 5.31 [`prop:source-flow-bound`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem absorbedTorusShell_weightedMass_le_planar (P : GMT20Parameters)
    {c L : ℝ} (hc : 0 < c) (hL : 0 < L) [Fact (0 < L)] (j : ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) (w : ℤˣ) {κ t : ℝ} (hκ : 0 ≤ κ) :
    let W (x : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0)
    (∫⁻ x, W (referenceUV_squareCellLift L x) *
      ‖P.positionPropagator c L j z w (referenceUV_squareCellLift L x)‖ₑ) ≤
      ∫⁻ x, W x * ‖shellInverseFourierInterpolation (P.shellMultiplier c j z w) x‖ₑ := by
  intro W
  let Q := referenceUV_toSquareTorus L
  let G := shellInverseFourierInterpolation (P.shellMultiplier c j z w)
  let F := P.positionPropagator c L j z w
  have hW : Measurable W := by
    unfold W referenceUV_steinerEdgeWeight
    simp only [dist_zero_right]
    exact (by fun_prop : Continuous (fun x : ℝ × ℝ =>
      (1 + ‖t • x‖)^2 * Real.exp (2 * κ * √‖t • x‖))).measurable.ennreal_ofReal
  have hF : Continuous F := by
    unfold F positionPropagator
    apply continuous_const.mul
    apply continuous_finsetSum
    intro n _
    exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (momentumPairingCLM (adaptedMode L n)).continuous)))
  have hG : Continuous G := P.continuous_planarShell_scale c hc j hz w
  let Wq (x : ReferenceUVSquareTorus L) := ENNReal.ofReal
    ((1 + |t| * ‖x‖)^2 * Real.exp (2 * κ * √(|t| * ‖x‖)))
  have hWq (x : ReferenceUVSquareTorus L) : W (referenceUV_squareCellLift L x) = Wq x := by
    simp [W, Wq, referenceUV_steinerEdgeWeight, norm_smul, Real.norm_eq_abs,
      referenceUV_squareCellLift_norm L hL]
  have hWle (x : ℝ × ℝ) : Wq (Q x) ≤ W x := by
    have hx : ‖Q x‖ ≤ ‖x‖ := by
      change max ‖(x.1 : AddCircle L)‖ ‖(x.2 : AddCircle L)‖ ≤ max ‖x.1‖ ‖x.2‖
      exact max_le_max QuotientAddGroup.norm_mk_le_norm QuotientAddGroup.norm_mk_le_norm
    apply ENNReal.ofReal_le_ofReal
    simp only [referenceUV_steinerEdgeWeight, dist_zero_right, norm_smul, Real.norm_eq_abs]
    gcongr
  have hnorm (x : ℝ × ℝ) : ‖F (referenceUV_squareCellLift L (Q x))‖ₑ = ‖F x‖ₑ := by
    let y := referenceUV_squareCellLift L (Q x)
    let a := referenceUV_liftImageIndex L x y
    have hy : y = x + referenceUV_imageDisplacement L a :=
      referenceUV_add_image_of_quotient_eq L x y (referenceUV_squareCellLift_quotient L _)
    change ‖F y‖ₑ = ‖F x‖ₑ
    dsimp only [F]
    rw [hy, referenceUV_imageDisplacement, P.positionPropagator_add_period c hL.ne',
      ← ofReal_norm, norm_mul, norm_mul]
    simp [zsgn, norm_zpow, ofReal_norm]
  have hmeas : Measurable (fun x => W (referenceUV_squareCellLift L x) *
      ‖F (referenceUV_squareCellLift L x)‖ₑ) :=
    (hW.mul hF.enorm.measurable).comp (referenceUV_squareCellLift_measurable L)
  rw [← (referenceUV_squareCell_measurePreserving L).lintegral_comp hmeas]
  change (∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) (L / 2),
    W (referenceUV_squareCellLift L (Q x)) * ‖F (referenceUV_squareCellLift L (Q x))‖ₑ) ≤ _
  simp_rw [hWq, hnorm]
  calc
    _ ≤ ∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) (L / 2),
        ∑' n : ℤ × ℤ, (W (x + referenceUV_imageDisplacement L n) *
          ‖G (x + referenceUV_imageDisplacement L n)‖ₑ) := by
      apply lintegral_mono
      intro x
      dsimp only [F]
      rw [P.positionPropagator_eq_image c hc hL j z w
        (P.contDiff_shellMultiplier c hc j hz w)]
      have h := enorm_tsum_le_tsum_enorm (f := fun n : ℤ × ℤ =>
        imageSign n * G (x - referenceUV_imageDisplacement L n))
      change Wq (Q x) * ‖∑' n : ℤ × ℤ, imageSign n * G (x - referenceUV_imageDisplacement L n)‖ₑ ≤ _
      refine (mul_le_mul' le_rfl h).trans ?_
      rw [← ENNReal.tsum_mul_left]
      conv_lhs => rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
      apply ENNReal.tsum_le_tsum
      intro n
      have he : x - referenceUV_imageDisplacement L (-n) =
          x + referenceUV_imageDisplacement L n := by
        apply Prod.ext <;> simp [referenceUV_imageDisplacement, mul_neg, sub_neg_eq_add]
      have hQ : Q (x + referenceUV_imageDisplacement L n) = Q x := by
        change referenceUV_toSquareTorus L (x + referenceUV_imageDisplacement L n) =
          referenceUV_toSquareTorus L x
        exact referenceUV_toSquareTorus_add_image L x n
      rw [Equiv.neg_apply, he, enorm_mul, ← ofReal_norm (imageSign _), norm_imageSign, ENNReal.ofReal_one, one_mul]
      have hle := hWle (x + referenceUV_imageDisplacement L n)
      rw [hQ] at hle
      exact mul_le_mul' hle le_rfl
    _ = _ := lintegral_square_images_eq L hL (fun x => W x * ‖G x‖ₑ) (hW.mul hG.enorm.measurable)

/-- One finite-volume spanning edge costs at most `B / s` in the receiving
norm. The constants are chosen before the depth, ratio, chirality and
period. The outgoing weight may run at scale `s / 2`. -/
theorem absorbedTorusShell_weightedMass (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 2 → ∀ (w : ℤˣ) (L : ℝ) [Fact (0 < L)] (κ t : ℝ),
        0 ≤ κ → κ ≤ κ₀ → 0 ≤ t →
        let s := ((2 : ℝ) ^ j)⁻¹
        t ≤ s →
        (∫⁻ x, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • referenceUV_squareCellLift L x) 0) *
          ‖P.positionPropagator c L j z w (referenceUV_squareCellLift L x)‖ₑ) ≤
          ENNReal.ofReal (B / s) := by
  obtain ⟨B, κ₀, hB, hκ₀, hmass⟩ := absorbedPlanarShell_weightedMass P hc
  refine ⟨B, κ₀, hB, hκ₀, fun j z hz w L hL κ t hκ hk ht hts => ?_⟩
  exact (absorbedTorusShell_weightedMass_le_planar P hc hL.out j
    (hz.trans_lt (by norm_num)) w hκ).trans (hmass j z hz w κ t hκ hk ht hts)

end TiltedIsing.Impl.Reference.Packet7R1
