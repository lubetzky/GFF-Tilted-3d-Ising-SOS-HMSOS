-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSlopeReadout
import Mathlib.Tactic

/-! # Second-slope readout of the anchored Taylor pair

The normalized readout uses the scale of the shell and its rescaled
period. This is the quadratic Taylor test for the finite-size comparison
in GMT20 Appendix B.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- The anchored value or first jet contributes its signed second
coordinate coefficient. Either original leg can carry the derivative. -/
theorem finiteSecondSlope_averaged_anchorField (c0 : ℝ) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (h00 : (0,0) ∈ irModes c0 L) (h10 : (-1,0) ∈ irModes c0 L)
    (h01 : (0,-1) ∈ irModes c0 L) (h11 : (-1,-1) ∈ irModes c0 L)
    (a b : TaylorTrimLeg N) (w : ℤˣ)
    (ha : a.plus = false) (hb : b.plus = true) (hch : b.site.1.2 = a.site.1.2)
    (horder :
      (b.order = 0 ∧ a.order = 0) ∨ (b.order = (1, 0) ∧ a.order = 0) ∨
      (b.order = (0, 1) ∧ a.order = 0) ∨ (b.order = 0 ∧ a.order = (1, 0)) ∨
      (b.order = 0 ∧ a.order = (0, 1))) :
    (L : ℂ)^2 * finiteSecondSlope c0 L w
      (taylorGridAverage c0 L N (taylorJetReadout c0 L N (a.field * taylorTrimAnchorField L a b))) =
        -(a.liftSign L b) *
          (if w = a.site.1.2 ∧ (a.order = (0,1) ∨ b.order = (0,1)) then 1 else 0) := by
  let F := taylorJetGenerator N false ((a.point, a.site.1.2), a.order)
  let M := taylorJetGenerator N true ((a.point, a.site.1.2), b.order)
  have hF : a.field = F := by rw [TaylorTrimLeg.field, ha]; rfl
  have hM : (b.anchorAt a).field = M := by
    simp only [TaylorTrimLeg.field, TaylorTrimLeg.anchorAt, hb, hch, M]
  have hanti : F * M = -(M * F) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  have hpair := taylorGridAverage_jetPair_localQuadratic c0 L hL.ne' hN hgrid
    a.site.1.2 a.point b.order a.order horder
  change (L : ℂ)^2 • taylorGridAverage c0 L N (taylorJetReadout c0 L N (M * F)) = _ at hpair
  have he := congrArg (finiteSecondSlope c0 L w) hpair
  simp only [map_smul, smul_eq_mul, finiteSecondSlope_apply] at he
  rw [(finiteLocalValues_localQuadratic c0 hL _ _ h00 h10 h01 h11 w).2] at he
  rw [← finiteSecondSlope_apply] at he
  rw [taylorTrimAnchorField, hF, hM, mul_smul_comm, hanti]
  simp only [map_smul, map_neg, smul_eq_mul]
  calc
    _ = -(a.liftSign L b) * ((L : ℂ)^2 * finiteSecondSlope c0 L w
        (taylorGridAverage c0 L N (taylorJetReadout c0 L N (M * F)))) := by ring
    _ = _ := by
      rw [he]
      change -(a.liftSign L b) * (if w = a.site.1.2 ∧ (b.order = (0,1) ∨ a.order = (0,1)) then 1 else 0) = _
      simp only [or_comm]

/-- A first derivative on either leg survives the affine readout with
unit magnitude at most. The zeroth-order value contributes zero. -/
theorem norm_finiteSecondSlope_averaged_anchorField_le (c0 : ℝ) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (h00 : (0,0) ∈ irModes c0 L) (h10 : (-1,0) ∈ irModes c0 L)
    (h01 : (0,-1) ∈ irModes c0 L) (h11 : (-1,-1) ∈ irModes c0 L)
    (a b : TaylorTrimLeg N) (w : ℤˣ)
    (ha : a.plus = false) (hb : b.plus = true) (hch : b.site.1.2 = a.site.1.2)
    (horder :
      (b.order = 0 ∧ a.order = 0) ∨ (b.order = (1, 0) ∧ a.order = 0) ∨
      (b.order = (0, 1) ∧ a.order = 0) ∨ (b.order = 0 ∧ a.order = (1, 0)) ∨
      (b.order = 0 ∧ a.order = (0, 1))) :
    ‖finiteSecondSlope c0 L w
      (taylorGridAverage c0 L N (taylorJetReadout c0 L N (a.field * taylorTrimAnchorField L a b)))‖ ≤
      1 / L^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
  have h := congrArg norm
    (finiteSecondSlope_averaged_anchorField c0 hL hN hgrid h00 h10 h01 h11 a b w ha hb hch horder)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hL.le,
    norm_mul, norm_neg, TaylorTrimLeg.liftSign, norm_imageSign, one_mul] at h
  rw [mul_comm, h]
  split_ifs <;> simp

/-- On a black–white Taylor word, the slope spends the diameter
reserve at total derivative order zero. A first jet already pays
its engineering factor, and higher orders have no local part. -/
theorem norm_finiteSecondSlope_averaged_trimPair_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c0 : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
      (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
      (h00 : (0,0) ∈ irModes c0 L) (h10 : (-1,0) ∈ irModes c0 L)
      (h01 : (0,-1) ∈ irModes c0 L) (h11 : (-1,-1) ∈ irModes c0 L)
      (k : ℕ) (S : Finset (Fin N × Fin N)) (a b : TaylorTrimLeg N) (w : ℤˣ),
      a.point ∈ S → b.point ∈ S →
      a.plus = false → b.plus = true → b.site.1.2 = a.site.1.2 →
      ‖finiteSecondSlope c0 L w (taylorGridAverage c0 L N
          (taylorJetReadout c0 L N (taylorTrimWord c0 L k [a,b]).1))‖ ≤
        C / L^2 * (if a.order = 0 ∧ b.order = 0 then (2 : ℝ)^k else 1) *
          Real.exp (κ * Real.sqrt (Metric.diam
            (↑(S.image (scaleTorusPoint L N k)) :
              Set (AddCircle (L / 2^k) × AddCircle (L / 2^k))))) := by
  obtain ⟨C,hC,hdisp⟩ := norm_finiteSecondSlope_averaged_anchor_le hκ
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro c0 L hL N hN hgrid h00 h10 h01 h11 k S a b w hSa hSb ha hb hch
  let E := Real.exp (κ * Real.sqrt (Metric.diam
    (↑(S.image (scaleTorusPoint L N k)) : Set (AddCircle (L / 2^k) × AddCircle (L / 2^k)))))
  let A := (finiteSecondSlope c0 L w).comp
    ((taylorGridAverage c0 L N).comp (taylorJetReadout c0 L N).toLinearMap)
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg hκ.le (Real.sqrt_nonneg _))
  have hsmall (horder :
      (b.order = 0 ∧ a.order = 0) ∨ (b.order = (1,0) ∧ a.order = 0) ∨
      (b.order = (0,1) ∧ a.order = 0) ∨ (b.order = 0 ∧ a.order = (1,0)) ∨
      (b.order = 0 ∧ a.order = (0,1))) :
      ‖A (a.field * taylorTrimAnchorField L a b)‖ ≤ max 1 C / L^2 * 1 * E := by
    refine (norm_finiteSecondSlope_averaged_anchorField_le c0 hL hN hgrid h00 h10 h01 h11
      a b w ha hb hch horder).trans ?_
    rw [mul_one]
    exact (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity) hE)
  change ‖A (taylorTrimWord c0 L k [a,b]).1‖ ≤
    max 1 C / L^2 * (if a.order = 0 ∧ b.order = 0 then (2 : ℝ)^k else 1) * E
  simp only [taylorTrimWord, show ((0,0) : TaylorJetOrder) = 0 from rfl]
  split_ifs with h0 h1 hx hy
  · rw [mul_add, map_add]
    have hzero : A (a.field * taylorTrimAnchorField L a b) = 0 := by
      have he := finiteSecondSlope_averaged_anchorField c0 hL hN hgrid h00 h10 h01 h11
        a b w ha hb hch (Or.inl ⟨h0.2,h0.1⟩)
      have hne : (0 : TaylorJetOrder) ≠ (0,1) := by decide
      simp only [h0.1, h0.2, hne, or_self, and_false, ite_false, mul_zero] at he
      exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne'))
    rw [hzero, zero_add]
    refine (@hdisp c0 L hL N hN hgrid h00 h10 h01 h11 k S a b w hSa hSb ha hb hch h0.1).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (by positivity))
      (Real.exp_nonneg _)
  · rcases h1.2 with h | h
    · exact hsmall (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.1,h⟩))))
    · exact hsmall (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1.1,h⟩))))
  · exact hsmall (Or.inr (Or.inl ⟨hx.2,hx.1⟩))
  · exact hsmall (Or.inr (Or.inr (Or.inl ⟨hy.2,hy.1⟩)))
  · simp [show 0 ≤ max (1 : ℝ) C / L^2 * E by positivity]

end TiltedIsing.Impl.Reference.GMT20Parameters
