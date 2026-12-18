-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCorrectionLogResponse
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSlopeReadout
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSlopeSectors
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedTrim
import all TiltedIsing.Impl.Reference.GMT17PureLocalJetScaling
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTranslationNorm
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorWeightedReadout
import Mathlib.Tactic

/-! # First component of the anchored quadratic slope

The affine localization spends the same diameter reserve on the first
component as on the second. The first component is needed separately
for convergence of the full local jet in GMT20 Appendix B.
-/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- The first momentum slope,
as a linear functional on the slow exterior algebra. -/
noncomputable def finiteFirstSlope (c0 L : ℝ) (w : ℤˣ) :
    Alg (irDim c0 L) →ₗ[ℂ] ℂ :=
  ((L : ℂ) / (4 * Real.pi)) • (twoPointKernelLinear c0 L (0,0) w -
    twoPointKernelLinear c0 L (-1,0) w + twoPointKernelLinear c0 L (0,-1) w -
    twoPointKernelLinear c0 L (-1,-1) w)

@[simp] private theorem finiteFirstSlope_apply (c0 L : ℝ) (w : ℤˣ) (V : Alg (irDim c0 L)) :
    finiteFirstSlope c0 L w V = ((finiteLocalValues c0 L V).grad w).1 := by
  unfold finiteFirstSlope twoPointKernelLinear finiteLocalValues
  rfl

/-- The actual averaged affine localization of a zero-order quadratic
pair costs one displacement in physical coordinates. The coefficient
is normalized by the torus volume and the engineering factor. -/
private theorem norm_finiteFirstSlope_averaged_anchor_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c0 : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
      (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
      (h00 : (0,0) ∈ irModes c0 L) (h10 : (-1,0) ∈ irModes c0 L)
      (h01 : (0,-1) ∈ irModes c0 L) (h11 : (-1,-1) ∈ irModes c0 L)
      {k : ℕ} (S : Finset (Fin N × Fin N)) (a b : TaylorTrimLeg N) (w : ℤˣ),
      a.point ∈ S → b.point ∈ S →
      a.plus = false → b.plus = true → b.site.1.2 = a.site.1.2 → a.order = 0 →
      ‖finiteFirstSlope c0 L w (taylorGridAverage c0 L N
          (taylorJetReadout c0 L N (a.field * taylorTrimSlopeField L a b)))‖ ≤
        C / L^2 * (2 : ℝ)^k * Real.exp (κ * Real.sqrt (Metric.diam
          (↑(S.image (scaleTorusPoint L N k)) :
            Set (AddCircle (L / 2^k) × AddCircle (L / 2^k))))) := by
  obtain ⟨C,hC,hdisp⟩ := norm_taylorTrimSlopeDisplacement_le_of_mem hκ
  refine ⟨C,hC,?_⟩
  intro c0 L hL N hN hgrid h00 h10 h01 h11 k S a b w ha hb hap hbp hch hao
  let d := nearestTaylorDisplacement L (a.displacement L b)
  let ε := -(a.liftSign L b * Complex.I)
  let χ (v : ℤˣ) : ℂ := if v = a.site.1.2 then 1 else 0
  let V := taylorGridAverage c0 L N
    (taylorJetReadout c0 L N (a.field * taylorTrimSlopeField L a b))
  let p := finiteFirstSlope c0 L w
  have hx : p (localQuadratic c0 L 0 (fun v => (χ v, 0))) = χ w := by
    rw [show p = finiteFirstSlope c0 L w from rfl, finiteFirstSlope_apply]
    exact congrArg Prod.fst
      (finiteLocalValues_localQuadratic c0 hL 0 _ h00 h10 h01 h11 w).2
  have hy : p (localQuadratic c0 L 0 (fun v => (0, χ v))) = 0 := by
    rw [show p = finiteFirstSlope c0 L w from rfl, finiteFirstSlope_apply]
    exact congrArg Prod.fst
      (finiteLocalValues_localQuadratic c0 hL 0 _ h00 h10 h01 h11 w).2
  have he := congrArg p
    (taylorGridAverage_readout_slopeField_eq_localQuadratics c0 hL.ne' hN hgrid a b hap hbp hch hao)
  change p ((L : ℂ)^2 • V) = p ((ε * (d.1 : ℂ)) • localQuadratic c0 L 0 (fun v => (χ v, 0)) +
    (ε * (d.2 : ℂ)) • localQuadratic c0 L 0 (fun v => (0, χ v))) at he
  simp only [map_smul, map_add, hx, hy, smul_eq_mul, mul_zero, add_zero] at he
  have hε : ‖ε‖ = 1 := by
    simp [ε, TaylorTrimLeg.liftSign, norm_imageSign]
  have hχ : ‖χ w‖ ≤ 1 := by by_cases hw : w = a.site.1.2 <;> simp [χ, hw]
  have hnorm := congrArg (fun z : ℂ => ‖z‖) he
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL,
    norm_mul, norm_mul, hε, one_mul, Complex.norm_real] at hnorm
  have hd : ‖d.1‖ ≤ ‖d‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hread : L^2 * ‖p V‖ ≤ ‖d‖ := by
    rw [hnorm]
    simpa only [mul_one] using mul_le_mul hd hχ (norm_nonneg _) (norm_nonneg _)
  have hs : (0 : ℝ) < 2^k := by positivity
  have hD := (div_le_iff₀ hs).mp (hdisp hL S a b ha hb)
  change ‖p V‖ ≤ _
  calc
    ‖p V‖ ≤ ‖d‖ / L^2 := (le_div_iff₀ (sq_pos_of_pos hL)).mpr
      (by simpa only [mul_comm] using hread)
    _ ≤ _ := (div_le_div_of_nonneg_right hD (sq_nonneg _)).trans_eq (by ring)

/-- The anchored value or first jet contributes its signed first
coordinate coefficient. Either original leg can carry the derivative. -/
private theorem finiteFirstSlope_averaged_anchorField (c0 : ℝ) {L : ℝ} (hL : 0 < L)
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
    (L : ℂ)^2 * finiteFirstSlope c0 L w
      (taylorGridAverage c0 L N (taylorJetReadout c0 L N (a.field * taylorTrimAnchorField L a b))) =
        -(a.liftSign L b) *
          (if w = a.site.1.2 ∧ (a.order = (1,0) ∨ b.order = (1,0)) then 1 else 0) := by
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
  have he := congrArg (finiteFirstSlope c0 L w) hpair
  simp only [map_smul, smul_eq_mul, finiteFirstSlope_apply] at he
  rw [(finiteLocalValues_localQuadratic c0 hL _ _ h00 h10 h01 h11 w).2] at he
  rw [← finiteFirstSlope_apply] at he
  rw [taylorTrimAnchorField, hF, hM, mul_smul_comm, hanti]
  simp only [map_smul, map_neg, smul_eq_mul]
  calc
    _ = -(a.liftSign L b) * ((L : ℂ)^2 * finiteFirstSlope c0 L w
        (taylorGridAverage c0 L N (taylorJetReadout c0 L N (M * F)))) := by ring
    _ = _ := by
      rw [he]
      change -(a.liftSign L b) * (if w = a.site.1.2 ∧ (b.order = (1,0) ∨ a.order = (1,0)) then 1 else 0) = _
      simp only [or_comm]

/-- A first derivative on either leg survives the affine readout with
unit magnitude at most. The zeroth-order value contributes zero. -/
private theorem norm_finiteFirstSlope_averaged_anchorField_le (c0 : ℝ) {L : ℝ} (hL : 0 < L)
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
    ‖finiteFirstSlope c0 L w
      (taylorGridAverage c0 L N (taylorJetReadout c0 L N (a.field * taylorTrimAnchorField L a b)))‖ ≤
      1 / L^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
  have h := congrArg norm
    (finiteFirstSlope_averaged_anchorField c0 hL hN hgrid h00 h10 h01 h11 a b w ha hb hch horder)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hL.le,
    norm_mul, norm_neg, TaylorTrimLeg.liftSign, norm_imageSign, one_mul] at h
  rw [mul_comm, h]
  split_ifs <;> simp

/-- On a black–white Taylor word, the slope spends the diameter
reserve at total derivative order zero. A first jet already pays
its engineering factor, and higher orders have no local part. -/
private theorem norm_finiteFirstSlope_averaged_trimPair_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c0 : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
      (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
      (h00 : (0,0) ∈ irModes c0 L) (h10 : (-1,0) ∈ irModes c0 L)
      (h01 : (0,-1) ∈ irModes c0 L) (h11 : (-1,-1) ∈ irModes c0 L)
      (k : ℕ) (S : Finset (Fin N × Fin N)) (a b : TaylorTrimLeg N) (w : ℤˣ),
      a.point ∈ S → b.point ∈ S →
      a.plus = false → b.plus = true → b.site.1.2 = a.site.1.2 →
      ‖finiteFirstSlope c0 L w (taylorGridAverage c0 L N
          (taylorJetReadout c0 L N (taylorTrimWord c0 L k [a,b]).1))‖ ≤
        C / L^2 * (if a.order = 0 ∧ b.order = 0 then (2 : ℝ)^k else 1) *
          Real.exp (κ * Real.sqrt (Metric.diam
            (↑(S.image (scaleTorusPoint L N k)) :
              Set (AddCircle (L / 2^k) × AddCircle (L / 2^k))))) := by
  obtain ⟨C,hC,hdisp⟩ := norm_finiteFirstSlope_averaged_anchor_le hκ
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro c0 L hL N hN hgrid h00 h10 h01 h11 k S a b w hSa hSb ha hb hch
  let E := Real.exp (κ * Real.sqrt (Metric.diam
    (↑(S.image (scaleTorusPoint L N k)) : Set (AddCircle (L / 2^k) × AddCircle (L / 2^k)))))
  let A := (finiteFirstSlope c0 L w).comp
    ((taylorGridAverage c0 L N).comp (taylorJetReadout c0 L N).toLinearMap)
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg hκ.le (Real.sqrt_nonneg _))
  have hsmall (horder :
      (b.order = 0 ∧ a.order = 0) ∨ (b.order = (1,0) ∧ a.order = 0) ∨
      (b.order = (0,1) ∧ a.order = 0) ∨ (b.order = 0 ∧ a.order = (1,0)) ∨
      (b.order = 0 ∧ a.order = (0,1))) :
      ‖A (a.field * taylorTrimAnchorField L a b)‖ ≤ max 1 C / L^2 * 1 * E := by
    refine (norm_finiteFirstSlope_averaged_anchorField_le c0 hL hN hgrid h00 h10 h01 h11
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
      have he := finiteFirstSlope_averaged_anchorField c0 hL hN hgrid h00 h10 h01 h11
        a b w ha hb hch (Or.inl ⟨h0.2,h0.1⟩)
      have hne : (0 : TaylorJetOrder) ≠ (1,0) := by decide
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

/-- Taylor subtraction followed by the averaged physical first-slope
readout, with the input and volume both in shell-scale units. -/
private noncomputable def normalizedTaylorFirstSlopeReadout (c0 L : ℝ) (N k : ℕ)
    (rank : TaylorTrimLeg N → ℕ) (w : ℤˣ) :
    Algebra (taylorJetDim N) →ₗ[ℂ] ℂ :=
  (((L / (2 : ℝ)^k : ℝ) : ℂ)^2) •
    ((finiteFirstSlope c0 L w).comp ((taylorGridAverage c0 L N).comp
      ((taylorJetReadout c0 L N).toLinearMap.comp
        ((taylorTrimLinearOrdered c0 L k rank true).comp
          (siteScaleBy (fun i => (taylorJetGeneratorScale N k i)⁻¹)).toLinearMap))))

/-- The dimensionless coefficient of a two-field test is bounded by
the specified spare diameter weight, uniformly in volume and scale. -/
private theorem norm_normalized_averaged_trimPair_firstSlope_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c0 : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
      (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
      (h00 : (0,0) ∈ irModes c0 L) (h10 : (-1,0) ∈ irModes c0 L)
      (h01 : (0,-1) ∈ irModes c0 L) (h11 : (-1,-1) ∈ irModes c0 L)
      (k : ℕ) (S : Finset (Fin N × Fin N)) (a b : TaylorTrimLeg N) (w : ℤˣ),
      a.point ∈ S → b.point ∈ S →
      a.plus = false → b.plus = true → b.site.1.2 = a.site.1.2 →
      ‖((L / (2 : ℝ)^k : ℝ) : ℂ)^2 *
        (((taylorJetFieldScale k a.order * taylorJetFieldScale k b.order)⁻¹ : ℝ) : ℂ) *
        finiteFirstSlope c0 L w (taylorGridAverage c0 L N
          (taylorJetReadout c0 L N (taylorTrimWord c0 L k [a,b]).1))‖ ≤
        C * Real.exp (κ * Real.sqrt (Metric.diam
          (↑(S.image (scaleTorusPoint L N k)) :
            Set (AddCircle (L / 2^k) × AddCircle (L / 2^k))))) := by
  obtain ⟨C,hC,hbound⟩ := norm_finiteFirstSlope_averaged_trimPair_le hκ
  refine ⟨C,hC,?_⟩
  intro c0 L hL N hN hgrid h00 h10 h01 h11 k S a b w hSa hSb ha hb hch
  let d := (2 : ℝ)^k
  let E := Real.exp (κ * Real.sqrt (Metric.diam
    (↑(S.image (scaleTorusPoint L N k)) : Set (AddCircle (L / 2^k) × AddCircle (L / 2^k)))))
  let q := finiteFirstSlope c0 L w (taylorGridAverage c0 L N
    (taylorJetReadout c0 L N (taylorTrimWord c0 L k [a,b]).1))
  have hd : 0 < d := by dsimp [d]; positivity
  have hscale := taylorJetFieldScale_mul k a.order b.order
  change taylorJetFieldScale k a.order * taylorJetFieldScale k b.order =
    d⁻¹ * d⁻¹^(taylorJetDegree a.order + taylorJetDegree b.order) at hscale
  change ‖((L / d : ℝ) : ℂ)^2 * _ * q‖ ≤ C * E
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hL.le hd.le), Real.norm_of_nonneg (by
      exact inv_nonneg.mpr (mul_nonneg (taylorJetFieldScale_pos _ _).le (taylorJetFieldScale_pos _ _).le))]
  have hq := hbound c0 hL hN hgrid h00 h10 h01 h11 k S a b w hSa hSb ha hb hch
  change ‖q‖ ≤ C / L^2 * (if a.order = 0 ∧ b.order = 0 then d else 1) * E at hq
  have hcancel (n : ℕ) (hn : n = 0 ∨ n = 1)
      (he : taylorJetDegree a.order + taylorJetDegree b.order = n)
      (hi : (if a.order = 0 ∧ b.order = 0 then d else 1) = if n = 0 then d else 1) :
      (L / d)^2 * (taylorJetFieldScale k a.order * taylorJetFieldScale k b.order)⁻¹ *
        (C / L^2 * (if a.order = 0 ∧ b.order = 0 then d else 1) * E) = C * E := by
    rw [hscale, he, hi]
    rcases hn with rfl | rfl <;> simp only [pow_zero, pow_one, mul_one, ite_true, Nat.one_ne_zero, ite_false] <;>
      field_simp [hL.ne', hd.ne']
  have hpos : 0 ≤ (L / d)^2 * (taylorJetFieldScale k a.order * taylorJetFieldScale k b.order)⁻¹ :=
    mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (mul_nonneg
      (taylorJetFieldScale_pos _ _).le (taylorJetFieldScale_pos _ _).le))
  have hzero : taylorJetDegree (0 : TaylorJetOrder) = 0 := rfl
  have hx : taylorJetDegree (1,0) = 1 := rfl
  have hy : taylorJetDegree (0,1) = 1 := rfl
  by_cases h0 : a.order = 0 ∧ b.order = 0
  · exact (mul_le_mul_of_nonneg_left hq hpos).trans_eq
      (hcancel 0 (Or.inl rfl) (by simp [h0.1, h0.2, hzero]) (by simp [h0]))
  have hone (h : taylorJetDegree a.order + taylorJetDegree b.order = 1) :
      (L / d)^2 * (taylorJetFieldScale k a.order * taylorJetFieldScale k b.order)⁻¹ * ‖q‖ ≤ C * E :=
    (mul_le_mul_of_nonneg_left hq hpos).trans_eq (hcancel 1 (Or.inr rfl) h (by simp [h0]))
  by_cases h₁ : b.order = 0 ∧ (a.order = (1,0) ∨ a.order = (0,1))
  · rcases h₁ with ⟨hb0,ha1 | ha1⟩
    · exact hone (by simp [hb0, ha1, hzero, hx])
    · exact hone (by simp [hb0, ha1, hzero, hy])
  by_cases h₂ : a.order = 0 ∧ b.order = (1,0)
  · exact hone (by simp [h₂.1, h₂.2, hzero, hx])
  by_cases h₃ : a.order = 0 ∧ b.order = (0,1)
  · exact hone (by simp [h₃.1, h₃.2, hzero, hy])
  have hq0 : q = 0 := by
    simp only [q, taylorTrimWord, taylorCoordinateOrder,
      show ((0,0) : TaylorJetOrder) = 0 from rfl, h0, h₁, h₂, h₃, Bool.false_eq_true, ite_true, ite_false, Prod.fst, map_zero]
  rw [hq0, norm_zero, mul_zero]
  exact mul_nonneg hC.le (Real.exp_nonneg _)

/-- The bound on an ordered pair is exactly the normalized basis
test. The exterior permutation contributes a sign of unit modulus. -/
private theorem norm_normalizedTaylorFirstSlopeReadout_pair_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c0 : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
      (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
      (h00 : (0,0) ∈ irModes c0 L) (h10 : (-1,0) ∈ irModes c0 L)
      (h01 : (0,-1) ∈ irModes c0 L) (h11 : (-1,-1) ∈ irModes c0 L)
      (k : ℕ) (rank : TaylorTrimLeg N → ℕ)
      (S : Finset (Fin (2*taylorJetDim N))) (a b : TaylorTrimLeg N) (w : ℤˣ),
      taylorTrimOrderedBasisWord rank S = [a,b] →
      a.plus = false → b.plus = true → b.site.1.2 = a.site.1.2 →
      ‖normalizedTaylorFirstSlopeReadout c0 L N k rank w (monomialBasis (taylorJetDim N) S)‖ ≤
        C * Real.exp (κ * Real.sqrt (Metric.diam (↑(S.image (taylorJetPosition L N k)) :
          Set (AddCircle (L / 2^k) × AddCircle (L / 2^k))))) := by
  obtain ⟨C,hC,hB⟩ := norm_normalized_averaged_trimPair_firstSlope_le hκ
  refine ⟨C,hC,?_⟩
  intro c0 L hL N hN hgrid h00 h10 h01 h11 k rank S a b w hword ha hb hch
  classical
  let z : ℂ := (((Equiv.Perm.sign (taylorTrimBasisRankPerm rank S) : ℤˣ) : ℤ) : ℂ)
  have hz : ‖z‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (taylorTrimBasisRankPerm rank S)) with h | h <;>
      simp [z, h]
  have hrepr : (monomialBasis (taylorJetDim N)).repr
      (([a,b].map TaylorTrimLeg.field).prod) S ≠ 0 := by
    rw [← hword, taylorTrimOrderedBasisWord_prod, map_smul, Finsupp.smul_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    change z ≠ 0
    exact norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  obtain ⟨hinj, he⟩ := coord_taylorWord_ne_zero_support [a,b] S hrepr
  have hne : a.index ≠ b.index := by
    intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (@hinj 0 1 h)
  have hS : S = {a.index, b.index} := by
    rw [← he]
    ext i
    simp [Fin.exists_fin_succ, eq_comm]
  let X (g : Fin (2*taylorJetDim N)) := ((taylorJetEquiv N).symm (genSite g)).1.1
  let V := S.image X
  have haV : a.point ∈ V := Finset.mem_image.mpr
    ⟨a.index, by rw [hS]; simp, by simp [X, TaylorTrimLeg.genSite_index, TaylorTrimLeg.point]⟩
  have hbV : b.point ∈ V := Finset.mem_image.mpr
    ⟨b.index, by rw [hS]; simp, by simp [X, TaylorTrimLeg.genSite_index, TaylorTrimLeg.point]⟩
  have hscale (u : TaylorTrimLeg N) :
      taylorJetGeneratorScale N k u.index = (taylorJetFieldScale k u.order : ℂ) := by
    simp only [taylorJetGeneratorScale, TaylorTrimLeg.genSite_index, Equiv.symm_apply_apply,
      TaylorTrimLeg.order]
  have hf : (∏ i ∈ S, (taylorJetGeneratorScale N k i)⁻¹) =
      (((taylorJetFieldScale k a.order * taylorJetFieldScale k b.order)⁻¹ : ℝ) : ℂ) := by
    rw [hS, Finset.prod_insert (by simpa using hne), Finset.prod_singleton, hscale, hscale]
    push_cast
    rw [mul_inv]
  have hdim :
      V.image (scaleTorusPoint L N k) = S.image (taylorJetPosition L N k) := by
    rw [show V = S.image X from rfl, Finset.image_image]
    rfl
  have hbnd := hB c0 hL hN hgrid h00 h10 h01 h11 k V a b w haV hbV ha hb hch
  rw [hdim] at hbnd
  unfold normalizedTaylorFirstSlopeReadout
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    siteScaleBy_monomial, hf, map_smul, taylorTrimLinearOrdered, Module.Basis.constr_basis,
    ite_true, hword, smul_eq_mul]
  change ‖_ * (_ * (z * _))‖ ≤ _
  rw [show ∀ (a b c d : ℂ), a * (b * (c * d)) = c * (a * b * d) by intros; ring,
    norm_mul, hz, one_mul]
  exact hbnd

private theorem finiteFirstSlope_one (c0 L : ℝ) (w : ℤˣ) :
    finiteFirstSlope c0 L w 1 = 0 := by
  have hk (n : ℤ × ℤ) : twoPointKernel c0 L (1 : Alg (irDim c0 L)) n w = 0 := by
    classical
    by_cases hn : n ∈ irModes c0 L
    · rw [twoPointKernel_eq_weighted c0 _ hn]
      let a := irEquiv c0 L (⟨n,hn⟩,w)
      have h : (pairSet a).map (phiEmb _) ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp (pairSet_nonempty a).map
      rw [← basis_empty, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne h, mul_zero, neg_zero]
    · simp [twoPointKernel, hn]
  simp only [finiteFirstSlope_apply, finiteLocalValues, hk, sub_self, add_zero, mul_zero]

private theorem finiteFirstSlope_localQuartic (c0 L : ℝ) (w : ℤˣ) :
    finiteFirstSlope c0 L w (localQuartic c0 L) = 0 := by
  simp only [finiteFirstSlope_apply, finiteLocalValues, twoPointKernel_localQuartic,
    sub_self, add_zero, mul_zero]

private noncomputable def averagedFirstSlope (c0 L : ℝ) (N : ℕ) (w : ℤˣ) :
    Algebra (taylorJetDim N) →ₗ[ℂ] ℂ :=
  (finiteFirstSlope c0 L w).comp
    ((taylorGridAverage c0 L N).comp (taylorJetReadout c0 L N).toLinearMap)

private theorem averagedFirstSlope_one (c0 L : ℝ) (N : ℕ) (w : ℤˣ) :
    averagedFirstSlope c0 L N w 1 = 0 := by
  simp only [averagedFirstSlope, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one,
    taylorGridAverage, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
    finiteFirstSlope_one, Finset.sum_const_zero, smul_zero]

private theorem averagedFirstSlope_trimQuartic (c0 : ℝ) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (k : ℕ) (w : ℤˣ) (a b d e : TaylorTrimLeg N) :
    averagedFirstSlope c0 L N w (taylorTrimWord c0 L k [a,b,d,e]).1 = 0 := by
  simp only [taylorTrimWord]
  split_ifs with h
  · let f : Fin 4 → Bool × ℤˣ := ![(a.plus, a.site.1.2), (b.plus, b.site.1.2),
        (d.plus, d.site.1.2), (e.plus, e.site.1.2)]
    obtain ⟨z,hz⟩ := taylorGridAverage_jetQuartic_eq_smul c0 L hL.ne' hN hgrid a.point f
    have hv (p : TaylorTrimLeg N) (hp : p.order = 0) :
        (p.anchorAt a).field = taylorJetGenerator N p.plus ((a.point,p.site.1.2),0) := by
      change taylorJetGenerator N p.plus ((a.point,p.site.1.2),p.order) = _
      rw [hp]
    have ha : a.field = taylorJetGenerator N a.plus ((a.point,a.site.1.2),0) := by
      unfold TaylorTrimLeg.field
      exact congrArg (taylorJetGenerator N a.plus) (Prod.ext (Prod.ext rfl rfl) h.2.2.2)
    have hread := congrArg (finiteFirstSlope c0 L w) hz
    simp only [map_smul, finiteFirstSlope_localQuartic, smul_eq_mul, mul_zero] at hread
    have hp := (mul_eq_zero.mp hread).resolve_left (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL.ne'))
    simp only [taylorTrimAnchorField, mul_smul_comm, smul_mul_assoc, map_smul]
    change _ • (_ • (_ • averagedFirstSlope c0 L N w (a.field * _ * _ * _))) = _
    rw [ha, hv b h.1, hv d h.2.1, hv e h.2.2.1]
    have he : averagedFirstSlope c0 L N w
        (taylorJetGenerator N a.plus ((a.point,a.site.1.2),0) *
          taylorJetGenerator N b.plus ((a.point,b.site.1.2),0) *
          taylorJetGenerator N d.plus ((a.point,d.site.1.2),0) *
          taylorJetGenerator N e.plus ((a.point,e.site.1.2),0)) = 0 := by
      simpa [averagedFirstSlope, f, List.ofFn_succ, ← mul_assoc] using hp
    rw [he, smul_zero, smul_zero, smul_zero]
  · exact map_zero _

/-- Every normalized slope basis test outside degree two vanishes. -/
private theorem normalizedTaylorFirstSlopeReadout_basis_eq_zero_of_card_ne_two
    (c0 : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (k : ℕ) (rank : TaylorTrimLeg N → ℕ) (w : ℤˣ)
    (S : Finset (Fin (2*taylorJetDim N))) (hS : S.card ≠ 2) :
    normalizedTaylorFirstSlopeReadout c0 L N k rank w (monomialBasis (taylorJetDim N) S) = 0 := by
  let word := taylorTrimOrderedBasisWord rank S
  have hlen : word.length ≠ 2 := by simpa [word, taylorTrimOrderedBasisWord] using hS
  have hw : averagedFirstSlope c0 L N w (taylorTrimWord c0 L k word).1 = 0 := by
    match word, hlen with
    | [], _ => exact averagedFirstSlope_one c0 L N w
    | [a,b], hn => exact (hn rfl).elim
    | [a,b,d,e], _ => exact averagedFirstSlope_trimQuartic c0 hL hN hgrid k w a b d e
    | [_], _ | [_,_,_], _ | _::_::_::_::_::_, _ => exact map_zero _
  unfold normalizedTaylorFirstSlopeReadout
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    siteScaleBy_monomial, map_smul, taylorTrimLinearOrdered, Module.Basis.constr_basis, ite_true]
  change _ • (_ • (_ • averagedFirstSlope c0 L N w (taylorTrimWord c0 L k word).1)) = _
  rw [hw, smul_zero, smul_zero, smul_zero]

private theorem averagedFirstSlope_jetPair_eq_zero_of_labels (c0 L : ℝ)
    {N : ℕ} (hN : 0 < N) (p q : Bool) (s t : TaylorJetSite N) (w : ℤˣ)
    (h : p = q ∨ s.1.2 ≠ t.1.2) :
    averagedFirstSlope c0 L N w (taylorJetGenerator N p s * taylorJetGenerator N q t) = 0 := by
  unfold averagedFirstSlope
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← taylorJetReadout_gridAverage c0 L hN]
  simp only [taylorJetGridAverage, LinearMap.smul_apply, LinearMap.sum_apply,
    AlgHom.toLinearMap_apply, map_smul, map_sum]
  apply smul_eq_zero_of_right
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_mul, taylorJetTranslate_generator, taylorJetTranslate_generator, smul_mul_smul_comm,
    map_smul, map_smul]
  have he (n : ℤ × ℤ) := twoPointKernel_jetPair_eq_zero_of_labels c0 L N p q
    (taylorJetShift j s) (taylorJetShift j t) n w h
  simp only [finiteFirstSlope_apply, finiteLocalValues, he, sub_self, add_zero, mul_zero, smul_zero]

private theorem averagedFirstSlope_trimPair_eq_zero_of_labels (c0 L : ℝ)
    {N : ℕ} (hN : 0 < N) (k : ℕ) (a b : TaylorTrimLeg N) (w : ℤˣ)
    (h : a.plus = b.plus ∨ a.site.1.2 ≠ b.site.1.2) :
    averagedFirstSlope c0 L N w (taylorTrimWord c0 L k [a,b]).1 = 0 := by
  let p := averagedFirstSlope c0 L N w
  have hz (o : TaylorJetOrder) :
      p (a.field * taylorJetGenerator N b.plus ((a.point, b.site.1.2), o)) = 0 :=
    averagedFirstSlope_jetPair_eq_zero_of_labels c0 L hN a.plus b.plus a.site _ w h
  have hanchor : p (a.field * (b.anchorAt a).field) = 0 := hz b.order
  change p _ = 0
  simp only [taylorTrimWord]
  split_ifs
  all_goals simp only [taylorTrimAnchorField, taylorTrimSlopeField, directionalJetOne,
    mul_add, mul_smul_comm, map_smul, map_add, hz, hanchor, smul_zero, add_zero, map_zero]

/-- A two-leg normalized slope test requires opposite colors and
one chirality, regardless of the derivative labels. -/
private theorem normalizedTaylorFirstSlopeReadout_basis_eq_zero_of_pair_labels
    (c0 L : ℝ) {N : ℕ} (hN : 0 < N)
    (k : ℕ) (rank : TaylorTrimLeg N → ℕ) (w : ℤˣ)
    (S : Finset (Fin (2*taylorJetDim N))) (a b : TaylorTrimLeg N)
    (hword : taylorTrimOrderedBasisWord rank S = [a,b])
    (h : a.plus = b.plus ∨ a.site.1.2 ≠ b.site.1.2) :
    normalizedTaylorFirstSlopeReadout c0 L N k rank w (monomialBasis (taylorJetDim N) S) = 0 := by
  unfold normalizedTaylorFirstSlopeReadout
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    siteScaleBy_monomial, map_smul, taylorTrimLinearOrdered, Module.Basis.constr_basis, ite_true, hword]
  change _ • (_ • (_ • averagedFirstSlope c0 L N w (taylorTrimWord c0 L k [a,b]).1)) = _
  rw [averagedFirstSlope_trimPair_eq_zero_of_labels c0 L hN k a b w h, smul_zero, smul_zero, smul_zero]

/-- A single uniform slope bound covers every basis monomial after
ordering by color, position, chirality and derivative order. -/
private theorem norm_normalizedTaylorFirstSlopeReadout_basis_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c0 : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
      (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
      (h00 : (0,0) ∈ irModes c0 L) (h10 : (-1,0) ∈ irModes c0 L)
      (h01 : (0,-1) ∈ irModes c0 L) (h11 : (-1,-1) ∈ irModes c0 L)
      (k : ℕ) (S : Finset (Fin (2*taylorJetDim N))) (w : ℤˣ),
      ‖normalizedTaylorFirstSlopeReadout c0 L N k taylorTrimLegLexRank w (monomialBasis (taylorJetDim N) S)‖ ≤
        C * Real.exp (κ * Real.sqrt (Metric.diam (↑(S.image (taylorJetPosition L N k)) :
          Set (AddCircle (L / 2^k) × AddCircle (L / 2^k))))) := by
  obtain ⟨C,hC,hB⟩ := norm_normalizedTaylorFirstSlopeReadout_pair_le hκ
  refine ⟨C,hC,?_⟩
  intro c0 L hL N hN hgrid h00 h10 h01 h11 k S w
  let rank : TaylorTrimLeg N → ℕ := taylorTrimLegLexRank
  have hpos : 0 ≤ C * Real.exp (κ * Real.sqrt (Metric.diam (↑(S.image (taylorJetPosition L N k)) :
        Set (AddCircle (L / 2^k) × AddCircle (L / 2^k))))) := by positivity
  by_cases hS : S.card = 2
  · have hlen : (taylorTrimOrderedBasisWord rank S).length = 2 := by
      simpa only [taylorTrimOrderedBasisWord, List.length_ofFn] using hS
    obtain ⟨a,b,hab⟩ := List.length_eq_two.mp hlen
    by_cases he : a.plus = b.plus ∨ a.site.1.2 ≠ b.site.1.2
    · rw [normalizedTaylorFirstSlopeReadout_basis_eq_zero_of_pair_labels c0 L hN k rank w S a b hab he,
        norm_zero]
      exact hpos
    have hc : a.plus ≠ b.plus := fun h => he (Or.inl h)
    have hch : b.site.1.2 = a.site.1.2 := (not_ne_iff.mp fun h => he (Or.inr h)).symm
    have hsort := taylorTrimOrderedBasisWord_pairwise rank S
    rw [hab] at hsort
    have hle : rank a ≤ rank b := List.rel_of_pairwise_cons hsort (by simp)
    have ha : a.plus = false := by
      cases h : a.plus with
      | false => rfl
      | true =>
        have hb : b.plus = false := by cases hb : b.plus <;> simp_all
        exact ((taylorTrimLegLexRank_lt_of_color b a hb h).not_ge hle).elim
    have hb : b.plus = true := by cases h : b.plus <;> simp_all
    have hg (n : ℤ × ℤ) (hn : n ∈ irModes c0 L) : 2 * |n.1| < N ∧ 2 * |n.2| < N := by
      obtain ⟨h₁,h₂⟩ := hgrid n hn
      exact ⟨by linarith [abs_nonneg n.1], by linarith [abs_nonneg n.2]⟩
    exact hB c0 hL hN hg h00 h10 h01 h11 k rank S a b w hab ha hb hch
  · rw [normalizedTaylorFirstSlopeReadout_basis_eq_zero_of_card_ne_two c0 hL hN hgrid k rank w S hS, norm_zero]
    exact hpos

/-- The first slope of the ordered local branch is bounded by its input activity. -/
theorem norm_averagedOrderedLocal_firstSlope_le_of_spatialActivity {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c0 : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
      (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
      (h00 : (0,0) ∈ irModes c0 L) (h10 : (-1,0) ∈ irModes c0 L)
      (h01 : (0,-1) ∈ irModes c0 L) (h11 : (-1,-1) ∈ irModes c0 L)
      (k : ℕ) (w : ℤˣ) {ρ δ : ℝ}, 1 ≤ ρ → 0 ≤ δ →
      ∀ Y : Algebra (taylorJetDim N),
      (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ Y g ≤ ENNReal.ofReal (δ*(L/N)^2)) →
      ‖finiteFirstSlope c0 L w (taylorGridAverage c0 L N
        (taylorJetReadout c0 L N (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true Y)))‖ ≤
      C * δ := by
  obtain ⟨C,hC,hB⟩ := norm_normalizedTaylorFirstSlopeReadout_basis_le hκ
  let D : ℝ := Fintype.card (Bool × (ℤˣ × TaylorJetOrder))
  refine ⟨C * D, mul_pos hC (by dsimp [D]; positivity), ?_⟩
  intro c0 L hL N hN hgrid h00 h10 h01 h11 k w ρ δ hρ hδ Y hY
  classical
  let R := taylorTrimLinearOrdered (N := N) c0 L k taylorTrimLegLexRank true
  let A := (averagedFirstSlope c0 L N w).comp R
  let B := normalizedTaylorFirstSlopeReadout c0 L N k taylorTrimLegLexRank w
  let s := ((2 : ℝ)^k)⁻¹
  let b := monomialBasis (taylorJetDim N)
  let order (g : Fin (2*taylorJetDim N)) := taylorJetDegree ((taylorJetEquiv N).symm (genSite g)).2
  let fieldScale (g : Fin (2*taylorJetDim N)) := taylorJetGeneratorScale N k g
  have hs : 0 < s := by dsimp [s]; positivity
  have hfieldScale (g : Fin (2*taylorJetDim N)) : ‖fieldScale g‖ = Real.sqrt s * s ^ order g := by
    change ‖((Real.sqrt s * s ^ order g : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hprod (S : Finset (Fin (2*taylorJetDim N))) :
      (∏ g ∈ S, ‖fieldScale g‖) = s ^ ((S.card : ℝ) / 2) * s ^ (∑ i ∈ S, order i) := by
    simp only [hfieldScale, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hs.le,
      show (1 / (2 : ℝ)) * S.card = (S.card : ℝ) / 2 by ring]
  have hrel (S : Finset (Fin (2*taylorJetDim N))) :
      (∏ g ∈ S, ‖fieldScale g‖) * ‖B (b S)‖ = (L*s)^2 * ‖A (b S)‖ := by
    have hn : (∏ g ∈ S, ‖fieldScale g‖) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      rw [hfieldScale]
      positivity
    have hscale : ‖B (b S)‖ = (L*s)^2 * (∏ g ∈ S, ‖fieldScale g‖)⁻¹ * ‖A (b S)‖ := by
      simp only [B, normalizedTaylorFirstSlopeReadout, LinearMap.smul_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, b, siteScaleBy_monomial, map_smul, smul_eq_mul, A, R, averagedFirstSlope]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        norm_prod]
      simp only [fieldScale, norm_inv, Finset.prod_inv_distrib, s, div_eq_mul_inv]
      ring
    rw [hscale]
    field_simp <;> ring
  have hzero : A (b ∅) = 0 := by
    have h := hrel (∅ : Finset (Fin (2*taylorJetDim N)))
    rw [show B (b ∅) = 0 from normalizedTaylorFirstSlopeReadout_basis_eq_zero_of_card_ne_two
      c0 hL hN hgrid k taylorTrimLegLexRank w ∅ (by simp), norm_zero, mul_zero] at h
    exact norm_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (by positivity))
  change ‖A Y‖ ≤ _
  refine taylorJet_totalReadout_le_of_spatialActivity hL hN k hρ hδ hC.le Y hY A hzero ?_
  intro S _ _
  let E := Real.exp (κ * Real.sqrt (Metric.diam (↑(S.image (taylorJetPosition L N k)) :
    Set (AddCircle (L / 2^k) × AddCircle (L / 2^k)))))
  have hb := hB c0 hL hN hgrid h00 h10 h01 h11 k S w
  change ‖B (b S)‖ ≤ C * E at hb
  have hnonneg : 0 ≤ ∏ g ∈ S, ‖fieldScale g‖ := Finset.prod_nonneg fun g _ => norm_nonneg (fieldScale g)
  have hm := mul_le_mul_of_nonneg_left hb hnonneg
  rw [hrel, hprod] at hm
  have hD : 0 < (L*s)^2 := by positivity
  have hm := (le_div_iff₀ hD).mpr (by simpa only [mul_comm ((L*s)^2)] using hm)
  dsimp only
  rw [taylorJetDiameterWeight, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  change ‖A (b S)‖ ≤ C / L^2 *
    (s ^ ((S.card : ℝ) / 2 - 2) * s ^ (∑ i ∈ S, order i) * E)
  refine hm.trans_eq ?_
  rw [Real.rpow_sub hs, Real.rpow_two]
  field_simp [hL.ne', hs.ne'] <;> ring

/-- At a fixed scale, dropping the vanishing finite local corrections
does not change the limiting first component of the quadratic jet.
The shell histories and prescribed quartics are shared. -/
theorem taylorActualAnchoredFirstSlope_sub_correctionFree_tendsto_zero_of_earlierLocalLimits
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ a → ∀ k : ℕ,
      (∀ j ≤ k, LocalValuesConverge c0 (P.pureLocalPotential c0 t j) ∧
        ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
      ∀ w : ℤˣ,
        let slope L Y :=
          let N := limitGridSize c0 L
          let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
            (P.shellCovariance c0 L k (P.pureLocalScalarRatio c0 t k))
          finiteFirstSlope c0 L w (taylorGridAverage c0 L N
            (taylorJetReadout c0 L N (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true
              (siteLogSum C Y))))
        Tendsto (fun L =>
          let N := limitGridSize c0 L
          ((P.taylorActualAnchoredShellReadout c0 t L N k).grad w).1 -
            slope L (P.taylorCorrectionFreePrefix c0 t L N k +
              ((t : ℂ)*((L : ℂ)/N)^2) • taylorJetQuartic N)) atTop (𝓝 0) := by
  obtain ⟨κ,lam,a,hκ,hlam,ha,hresponse⟩ :=
    P.taylorActualLog_sub_correctionFree_eventually_small_of_earlierLocalLimits c0 hc
  obtain ⟨B,hB,hSlope⟩ := norm_averagedOrderedLocal_firstSlope_le_of_spatialActivity hκ
  refine ⟨a,ha,?_⟩
  intro t ht k hl w slope
  rw [Metric.tendsto_nhds]
  intro η hη
  let v := η/(2*B)
  have hv : 0 < v := by dsimp [v]; positivity
  have hvη : B*v < η := by
    have he : B*v = η/2 := by dsimp [v]; field_simp
    rw [he]
    exact half_lt_self hη
  filter_upwards [hresponse t ht k hl v hv, eventually_limitGridSize_admissible hc k] with L hb hgrid
  obtain ⟨hL,_,hN,_,hn,hcorn⟩ := hgrid
  let N := limitGridSize c0 L
  let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
    (P.shellCovariance c0 L k (P.pureLocalScalarRatio c0 t k))
  let Y := P.taylorActualPrefixInput c0 t L N k
  let Y' := P.taylorCorrectionFreePrefix c0 t L N k +
    ((t : ℂ)*((L : ℂ)/N)^2) • taylorJetQuartic N
  let b := monomialBasis (taylorJetDim N)
  have h00 := (hcorn (0,0) (by simp)).choose
  have h10 := (hcorn (-1,0) (by simp)).choose
  have h01 := (hcorn (0,-1) (by simp)).choose
  have h11 := (hcorn (-1,-1) (by simp)).choose
  have hnorm := hSlope c0 hL hN hn h00 h10 h01 h11 k w hlam hv.le
    (siteLogSum C Y - siteLogSum C Y') hb
  let p := (averagedFirstSlope c0 L N w).comp
    (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true)
  have hp1 : p 1 = 0 := by
    have he : taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true
        (1 : Algebra (taylorJetDim N)) = 1 := by
      have hword : taylorTrimOrderedBasisWord (N := N) taylorTrimLegLexRank ∅ = [] :=
        List.length_eq_zero_iff.mp (by simp [taylorTrimOrderedBasisWord])
      have he := taylorTrimOrderedBasisWord_prod (N := N) taylorTrimLegLexRank ∅
      rw [← monomialBasis_empty,taylorTrimLinearOrdered,Module.Basis.constr_basis]
      simpa only [hword,taylorTrimWord,ite_true,List.map_nil,List.prod_nil,monomialBasis_empty] using he.symm
    exact (congrArg (averagedFirstSlope c0 L N w) he).trans (averagedFirstSlope_one c0 L N w)
  have hactual : ((P.taylorActualAnchoredShellReadout c0 t L N k).grad w).1 = p (siteLogSum C Y) := by
    unfold taylorActualAnchoredShellReadout
    dsimp only
    rw [← finiteFirstSlope_apply]
    change p (siteLogSum C Y - algebraMap ℂ (Algebra (taylorJetDim N))
      (b.coord ∅ (siteLogSum C Y))) = _
    rw [map_sub, Algebra.algebraMap_eq_smul_one,map_smul,hp1,smul_zero,sub_zero]
  rw [dist_zero_right]
  change ‖((P.taylorActualAnchoredShellReadout c0 t L N k).grad w).1 -
    p (siteLogSum C Y')‖ < η
  rw [hactual, ← map_sub]
  exact hnorm.trans_lt hvη

end TiltedIsing.Impl.Reference.GMT20Parameters
