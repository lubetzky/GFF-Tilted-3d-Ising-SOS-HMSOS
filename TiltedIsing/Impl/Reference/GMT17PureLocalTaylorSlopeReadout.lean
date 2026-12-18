-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAnchoredSlope
import Mathlib.Tactic

/-! # The normalized second slope of an anchored Taylor pair

The slope contributing to the scalar ratio is a linear readout. The
first displacement moment in the affine localization uses part of the
diameter weight, with a factor (2^k) from the engineering dimension.
-/

public section

open Filter Topology

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

private noncomputable def twoPointKernelLinear (c0 L : ℝ) (n : ℤ × ℤ) (w : ℤˣ) :
    Alg (irDim c0 L) →ₗ[ℂ] ℂ where
  toFun V := twoPointKernel c0 L V n w
  map_add' V W := by simpa only [one_smul, one_mul] using twoPointKernel_add_smul c0 L V W 1 n w
  map_smul' c V := by
    have hzero : twoPointKernel c0 L 0 n w = 0 := by
      have h := twoPointKernel_add_smul c0 L 0 0 1 n w
      simp only [smul_zero, add_zero, one_mul] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    simpa only [zero_add, hzero, RingHom.id_apply, smul_eq_mul] using
      twoPointKernel_add_smul c0 L 0 V c n w

/-- The second momentum slope used in the finite-volume scalar ratio,
as a linear functional on the slow exterior algebra. -/
noncomputable def finiteSecondSlope (c0 L : ℝ) (w : ℤˣ) :
    Alg (irDim c0 L) →ₗ[ℂ] ℂ :=
  ((L : ℂ) / (4 * Real.pi)) • (twoPointKernelLinear c0 L (0,0) w -
    twoPointKernelLinear c0 L (0,-1) w + twoPointKernelLinear c0 L (-1,0) w -
    twoPointKernelLinear c0 L (-1,-1) w)

@[simp] theorem finiteSecondSlope_apply (c0 L : ℝ) (w : ℤˣ) (V : Alg (irDim c0 L)) :
    finiteSecondSlope c0 L w V = ((finiteLocalValues c0 L V).grad w).2 := by
  unfold finiteSecondSlope twoPointKernelLinear finiteLocalValues
  rfl

/-- The actual averaged affine localization of a zero-order quadratic
pair costs one displacement in physical coordinates. The coefficient
is normalized by the torus volume and the engineering factor. -/
theorem norm_finiteSecondSlope_averaged_anchor_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c0 : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
      (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
      (h00 : (0,0) ∈ irModes c0 L) (h10 : (-1,0) ∈ irModes c0 L)
      (h01 : (0,-1) ∈ irModes c0 L) (h11 : (-1,-1) ∈ irModes c0 L)
      {k : ℕ} (S : Finset (Fin N × Fin N)) (a b : TaylorTrimLeg N) (w : ℤˣ),
      a.point ∈ S → b.point ∈ S →
      a.plus = false → b.plus = true → b.site.1.2 = a.site.1.2 → a.order = 0 →
      ‖finiteSecondSlope c0 L w (taylorGridAverage c0 L N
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
  let p := finiteSecondSlope c0 L w
  have hx : p (localQuadratic c0 L 0 (fun v => (χ v, 0))) = 0 := by
    rw [show p = finiteSecondSlope c0 L w from rfl, finiteSecondSlope_apply]
    exact congrArg Prod.snd
      (finiteLocalValues_localQuadratic c0 hL 0 _ h00 h10 h01 h11 w).2
  have hy : p (localQuadratic c0 L 0 (fun v => (0, χ v))) = χ w := by
    rw [show p = finiteSecondSlope c0 L w from rfl, finiteSecondSlope_apply]
    exact congrArg Prod.snd
      (finiteLocalValues_localQuadratic c0 hL 0 _ h00 h10 h01 h11 w).2
  have he := congrArg p
    (taylorGridAverage_readout_slopeField_eq_localQuadratics c0 hL.ne' hN hgrid a b hap hbp hch hao)
  change p ((L : ℂ)^2 • V) = p ((ε * (d.1 : ℂ)) • localQuadratic c0 L 0 (fun v => (χ v, 0)) +
    (ε * (d.2 : ℂ)) • localQuadratic c0 L 0 (fun v => (0, χ v))) at he
  simp only [map_smul, map_add, hx, hy, smul_eq_mul, mul_zero, zero_add] at he
  have hε : ‖ε‖ = 1 := by
    simp [ε, TaylorTrimLeg.liftSign, norm_imageSign]
  have hχ : ‖χ w‖ ≤ 1 := by by_cases hw : w = a.site.1.2 <;> simp [χ, hw]
  have hnorm := congrArg (fun z : ℂ => ‖z‖) he
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL,
    norm_mul, norm_mul, hε, one_mul, Complex.norm_real] at hnorm
  have hd : ‖d.2‖ ≤ ‖d‖ := by rw [Prod.norm_def]; exact le_max_right _ _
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

/-- A uniform finite-volume slope bound passes to the scalar ratio
at a scale once its second slope converges. -/
theorem norm_pureLocalScalarRatio_le_of_eventually_finiteSecondSlope
    (P : GMT20Parameters) (c0 t : ℝ) (J : ℕ) (C : ℝ)
    (hconv : LocalValuesConverge c0 (P.pureLocalPotential c0 t J))
    (hbound : ∀ᶠ L : ℝ in atTop, ‖finiteSecondSlope c0 L 1 (P.pureLocalPotential c0 t J L)‖ ≤ C) :
    ‖P.pureLocalScalarRatio c0 t J‖ ≤ C / P.sqrtDisc := by
  obtain ⟨x,hx⟩ := hconv.2.2.1 1
  rw [pureLocalScalarRatio, scalarRatio, norm_div, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos P.sqrtDisc_pos]
  apply div_le_div_of_nonneg_right _ P.sqrtDisc_pos.le
  change ‖limUnder atTop (fun L : ℝ => ((finiteLocalValues c0 L
    (P.pureLocalPotential c0 t J L)).grad 1).2)‖ ≤ C
  rw [hx.limUnder_eq]
  exact le_of_tendsto hx.norm (hbound.mono fun L h => by simpa only [finiteSecondSlope_apply] using h)

end TiltedIsing.Impl.Reference.GMT20Parameters
