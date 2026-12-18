-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalJetScaling
public import TiltedIsing.Impl.Reference.GMT17PureLocalNormalizedJetRows
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorNonlinearActivity
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniformTorus

/-! # Dyadic carry on the weighted jet sites

The smaller dyadic torus is the same quotient in rescaled units, so
its spatial weight is contractive. Combining this with the existing
engineering-dimension bound yields the linear irrelevant carry.
-/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

private theorem dyadic_period_pos {L : ℝ} (hL : 0 < L) (k : ℕ) :
    0 < L / (2 : ℝ)^k :=
  div_pos hL (by positivity)

private noncomputable def scaleDownCircle (L : ℝ) (hL : 0 < L) (k : ℕ) :
    AddCircle (L / (2 : ℝ)^k) ≃+ AddCircle (L / (2 : ℝ)^(k + 1)) :=
  AddCircle.equivAddCircle _ _ (dyadic_period_pos hL k).ne' (dyadic_period_pos hL (k+1)).ne'

private theorem scaleDownCircle_coe (L : ℝ) (hL : 0 < L) (k : ℕ) (x : ℝ) :
    scaleDownCircle L hL k (x : AddCircle (L / (2 : ℝ)^k)) =
      (↑(x / 2) : AddCircle (L / (2 : ℝ)^(k + 1))) := by
  unfold scaleDownCircle
  rw [AddCircle.equivAddCircle_apply_mk]
  congr 1
  rw [pow_succ]
  field_simp [hL.ne']

private theorem norm_scaleDownCircle (L : ℝ) (hL : 0 < L) (k : ℕ)
    (x : AddCircle (L / (2 : ℝ)^k)) :
    ‖scaleDownCircle L hL k x‖ = ‖x‖ / 2 := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    rw [scaleDownCircle_coe, norm_addCircle_eq_circDist (dyadic_period_pos hL (k+1)),
      norm_addCircle_eq_circDist (dyadic_period_pos hL k), pow_succ, ← div_div]
    exact circDist_div _ _ (by norm_num)

private noncomputable def scaleDownTorus (L : ℝ) (hL : 0 < L) (k : ℕ) :=
  (scaleDownCircle L hL k).toEquiv.prodCongr (scaleDownCircle L hL k).toEquiv

private theorem dist_scaleDownTorus (L : ℝ) (hL : 0 < L) (k : ℕ)
    (x y : AddCircle (L / (2 : ℝ)^k) × AddCircle (L / (2 : ℝ)^k)) :
    dist (scaleDownTorus L hL k x) (scaleDownTorus L hL k y) = dist x y / 2 := by
  rw [Prod.dist_eq, Prod.dist_eq]
  simp only [scaleDownTorus, Equiv.prodCongr_apply, AddEquiv.toEquiv_eq_coe,
    AddEquiv.coe_toEquiv, Prod.map_fst, Prod.map_snd, dist_eq_norm, ← map_sub, norm_scaleDownCircle]
  simp only [div_eq_mul_inv, max_mul_of_nonneg _ _ (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]

private theorem scaleDownTorus_scaleTorusPoint (L : ℝ) (hL : 0 < L) (N k : ℕ)
    (j : Fin N × Fin N) :
    scaleDownTorus L hL k (scaleTorusPoint L N k j) = scaleTorusPoint L N (k + 1) j := by
  simp only [scaleDownTorus, scaleTorusPoint, Equiv.prodCongr_apply,
    AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv, Prod.map_apply, scaleDownCircle_coe, pow_succ, div_div]

/-- The spatial weight of any set of jet labels decreases at the next
scale, with the same positive rate in the new distance units. -/
theorem taylorJetSpatialWeight_succ_le {L : ℝ} (hL : 0 < L) (N k : ℕ)
    (κ : ℝ) (hκ : 0 ≤ κ) (S : Finset (Fin (2 * taylorJetDim N))) (hS : S.Nonempty) :
    referenceUV_steinerWeight κ (S.image (fun i =>
      scaleTorusPoint L N (k+1) ((taylorJetEquiv N).symm (genSite i)).1.1)) ≤
    referenceUV_steinerWeight κ (S.image (fun i =>
      scaleTorusPoint L N k ((taylorJetEquiv N).symm (genSite i)).1.1)) := by
  classical
  let e := scaleDownTorus L hL k
  let pos := fun i : Fin (2 * taylorJetDim N) =>
    scaleTorusPoint L N k ((taylorJetEquiv N).symm (genSite i)).1.1
  have hdist (x y : AddCircle (L / (2 : ℝ)^k) × AddCircle (L / (2 : ℝ)^k)) :
      dist (e x) (e y) ≤ 1 * dist x y := by
    dsimp only [e]
    rw [dist_scaleDownTorus, one_mul]
    linarith [dist_nonneg (x := x) (y := y)]
  have h := referenceUV_steinerWeight_map_le e 1 le_rfl hdist κ hκ (S.image pos) (hS.image pos)
  have he : (S.image pos).map e.toEmbedding = S.image (fun i =>
      scaleTorusPoint L N (k+1) ((taylorJetEquiv N).symm (genSite i)).1.1) := by
    rw [Finset.map_eq_image, Finset.image_image]
    apply Finset.image_congr
    intro i _
    simpa only [Function.comp_apply, Equiv.coe_toEmbedding, e, pos] using
      scaleDownTorus_scaleTorusPoint L hL N k ((taylorJetEquiv N).symm (genSite i)).1.1
  simpa only [he, Real.sqrt_one, one_mul, one_pow, pos] using h

/-- Rooted activity in physical coefficients with fixed spatial and
valence bases, at the specified shell scale. -/
@[expose] noncomputable def taylorJetPhysicalActivity (L : ℝ) (N k : ℕ) (κ ρ : ℝ)
    (Y : Algebra (taylorJetDim N)) (g : Fin (2 * taylorJetDim N)) : ℝ≥0∞ :=
  rootedJetActivity (((2 : ℝ)^k)⁻¹)
    (fun i => taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2)
    (fun S => if S.Nonempty then ENNReal.ofReal (ρ^S.card * referenceUV_steinerWeight κ
      (S.image (fun i => scaleTorusPoint L N k ((taylorJetEquiv N).symm (genSite i)).1.1)))
      else 0) Y g

/-- The exact linear carry on the irrelevant jet sectors, including the
normalization ratio and the spatial weight at the next scale. -/
theorem taylorJetPhysicalActivity_carry_le_of_support {L : ℝ} (hL : 0 < L) (N k : ℕ)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (Y : Algebra (taylorJetDim N))
    (hY : ∀ S, (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 →
      Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
        ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2)
    (g : Fin (2 * taylorJetDim N)) :
    taylorJetPhysicalActivity L N (k+1) κ ρ (siteRescaleEven ζ⁻¹ Y) g ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * taylorJetPhysicalActivity L N k κ ρ Y g := by
  have hs : 0 < (((2 : ℝ)^k)⁻¹) := by positivity
  unfold taylorJetPhysicalActivity
  rw [show (((2 : ℝ)^(k+1))⁻¹) = (((2 : ℝ)^k)⁻¹) / 2 by
    rw [pow_succ, mul_inv, div_eq_mul_inv]]
  apply rootedJetActivity_carry_le_of_support hs ζ hζ _ _ _ _ Y hY g
  intro S
  split_ifs with hS
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (taylorJetSpatialWeight_succ_le hL N k κ hκ S hS) (pow_nonneg hρ _))
  · exact le_rfl

/-- The actual readout of the Taylor sites preserves each homogeneous
degree, hence commutes with the field normalization of the step. -/
theorem taylorJetReadout_siteRescaleEven (c0 L : ℝ) (N : ℕ) (c : ℂ)
    (Y : Algebra (taylorJetDim N)) :
    taylorJetReadout c0 L N (siteRescaleEven c Y) =
      rescaleEven c (taylorJetReadout c0 L N Y) := by
  have hdeg (S : Finset (Fin (2 * taylorJetDim N))) :
      taylorJetReadout c0 L N (monomialBasis (taylorJetDim N) S) ∈
        ⋀[ℂ]^S.card (Gen (irDim c0 L)) := by
    rw [← ExteriorAlgebra.ιMulti_span_fixedDegree]
    apply Submodule.subset_span
    rw [SiteCluster.monomialBasis_eq_ιMulti]
    simp only [taylorJetReadout, AlgHom.comp_apply, phiEmbed, ExteriorAlgebra.map_apply_ιMulti]
    exact Set.mem_range_self _
  rw [← (monomialBasis (taylorJetDim N)).sum_repr Y]
  simp only [map_sum, map_smul, siteRescaleEven, Module.Basis.constr_basis]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [rescaleEven_of_mem_exteriorPower c _ (hdeg S)]

/-- The diameter of the same finite support decreases in the next
scale's distance units. -/
theorem taylorJetDiameterWeight_succ_le {L : ℝ} (hL : 0 < L) (N k : ℕ)
    {κ : ℝ} (hκ : 0 ≤ κ) (S : Finset (Fin (2 * taylorJetDim N))) :
    taylorJetDiameterWeight L N (k + 1) κ S ≤ taylorJetDiameterWeight L N k κ S := by
  classical
  unfold taylorJetDiameterWeight
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hκ
  apply Real.sqrt_le_sqrt
  apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
  intro x hx y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  have hdist (g : Fin (2 * taylorJetDim N)) :
      scaleDownTorus L hL k (taylorJetPosition L N k g) = taylorJetPosition L N (k + 1) g :=
    scaleDownTorus_scaleTorusPoint L hL N k ((taylorJetEquiv N).symm (genSite g)).1.1
  rw [← hdist i, ← hdist j, dist_scaleDownTorus]
  have hb := Metric.dist_le_diam_of_mem
    (S.image (taylorJetPosition L N k)).finite_toSet.isBounded
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem (taylorJetPosition L N k) hi))
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem (taylorJetPosition L N k) hj))
  exact (div_le_self dist_nonneg (by norm_num)).trans hb

/-- Rooted dimensionless activity in the diameter norm. -/
@[expose] noncomputable def taylorJetDiameterPhysicalActivity (L : ℝ) (N k : ℕ) (κ ρ : ℝ)
    (Y : Algebra (taylorJetDim N)) (g : Fin (2 * taylorJetDim N)) : ℝ≥0∞ :=
  rootedJetActivity (((2 : ℝ)^k)⁻¹)
    (fun i => taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2)
    (fun S => ENNReal.ofReal (ρ^S.card) * taylorJetDiameterWeight L N k κ S) Y g

/-- The linear irrelevant carry contracts in the same diameter norm
used to bound the connected tail and the Taylor replacement. -/
theorem taylorJetDiameterPhysicalActivity_carry_le_of_support {L : ℝ} (hL : 0 < L) (N k : ℕ)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (Y : Algebra (taylorJetDim N))
    (hY : ∀ S, (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 →
      Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
        ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2)
    (g : Fin (2 * taylorJetDim N)) :
    taylorJetDiameterPhysicalActivity L N (k+1) κ ρ (siteRescaleEven ζ⁻¹ Y) g ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) *
        taylorJetDiameterPhysicalActivity L N k κ ρ Y g := by
  have hs : 0 < (((2 : ℝ)^k)⁻¹) := by positivity
  unfold taylorJetDiameterPhysicalActivity
  rw [show (((2 : ℝ)^(k+1))⁻¹) = (((2 : ℝ)^k)⁻¹) / 2 by
    rw [pow_succ, mul_inv, div_eq_mul_inv]]
  apply rootedJetActivity_carry_le_of_support hs ζ hζ _ _ _ _ Y hY g
  intro S
  exact mul_le_mul' le_rfl (taylorJetDiameterWeight_succ_le hL N k hκ S)

end TiltedIsing.Impl.Reference.GMT20Parameters
