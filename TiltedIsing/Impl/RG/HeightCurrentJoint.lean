-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HeightCurrentGaussian
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmPatch

/-! # Finite-dimensional height limits from real projections -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ProbabilityTheory RealInnerProductSpace SchwartzMap Topology
open TiltedIsing.Impl.Height TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer

namespace TiltedIsing.Impl.RG.Weak51

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The scalar projection of a centered Gaussian has the quadratic-form variance, also for
singular covariance. -/
private theorem gaussian_project {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (t : EuclideanSpace ℝ ι) :
    (multivariateGaussian 0 S).map (fun x => ⟪x, t⟫) =
      gaussianReal 0 (t ⬝ᵥ S *ᵥ t).toNNReal := by
  let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := innerSL ℝ t
  have hL : (fun x : EuclideanSpace ℝ ι => ⟪x, t⟫) = L := by
    funext x
    exact real_inner_comm t x
  have hvar : Var[L; multivariateGaussian 0 S] = t ⬝ᵥ S *ᵥ t := by
    change Var[fun x => ⟪t, x⟫; multivariateGaussian 0 S] = _
    rw [← covarianceBilin_self IsGaussian.memLp_two_id t, covarianceBilin_multivariateGaussian hS]
  rw [hL, IsGaussian.map_eq_gaussianReal L, L.integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_multivariateGaussian, map_zero, hvar]

/-- The covariance matrix of finitely many tests is the limit of their expected product
matrices. The convergence of every scalar projection to its prescribed centered Gaussian then
gives the joint limit. -/
theorem packet10_jointHeightGaussian_of_scalarLimits
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : StationaryErgodicLozengeLaw) (F : ι → 𝓢(Plane, ℝ)) (S : Matrix ι ι ℝ)
    (hcov : ∀ i j, (∀ k : ℕ+, Integrable (fun h =>
      TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k (F i) h *
      TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k (F j) h)
        (hmsosDiagonalHeightLaw ν : Measure _)) ∧
      Tendsto (fun k : ℕ+ => ∫ h,
        TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k (F i) h *
        TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k (F j) h
          ∂(hmsosDiagonalHeightLaw ν : Measure _)) atTop (𝓝 (S i j)))
    (hscalar : ∀ t : EuclideanSpace ℝ ι,
      Tendsto (fun k : ℕ+ => ∫ h,
        (TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k
          (⇑(∑ i, t i • F i : 𝓢(Plane, ℝ))) h) ^ 2
            ∂(hmsosDiagonalHeightLaw ν : Measure _)) atTop (𝓝 (t ⬝ᵥ S *ᵥ t)) →
      TendstoInDistribution (fun k : ℕ+ =>
        TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k
          (⇑(∑ i, t i • F i : 𝓢(Plane, ℝ)))) atTop id
        (fun _ => (hmsosDiagonalHeightLaw ν : Measure _))
        (gaussianReal 0 (t ⬝ᵥ S *ᵥ t).toNNReal)) :
    S.PosSemidef ∧
      TendstoInDistribution (fun (k : ℕ+) (h : Packet10Site → ℤ) =>
          (WithLp.toLp 2 (fun j => TiltedIsing.testPairing
            (hmsosDiagonalHeightLaw ν : Measure _) k (F j) h) : EuclideanSpace ℝ ι))
        atTop id (fun _ => (hmsosDiagonalHeightLaw ν : Measure _)) (multivariateGaussian 0 S) := by
  let μ : Measure (Packet10Site → ℤ) := hmsosDiagonalHeightLaw ν
  let : IsProbabilityMeasure μ := (hmsosDiagonalHeightLaw ν).prop
  let X (k : ℕ+) (h : Packet10Site → ℤ) : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 (fun i => TiltedIsing.testPairing μ k (F i) h)
  have hX (k : ℕ+) : Measurable (X k) :=
    (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable.comp
      (Measurable.of_eval fun i => packet10_heightPairing_measurable μ k (F i))
  have hM : Measurable (fun M : PlaneHoneycombMatching => matchingHeight M) :=
    (continuous_pi fun x => hmsosMatchingHeight_continuous x).measurable
  have hmap : μ = ν.measure.map matchingHeight := ProbabilityMeasure.toMeasure_map _
  have hsym : S.IsHermitian := Matrix.IsHermitian.ext fun i j => by
    rw [star_trivial]
    have hji := (hcov j i).2
    simp_rw [mul_comm (TiltedIsing.testPairing _ _ (F j) _)] at hji
    exact tendsto_nhds_unique hji (hcov i j).2
  have hsecond (t : ι → ℝ) :
      Tendsto (fun k : ℕ+ => ∫ h, (∑ i, t i * X k h i) ^ 2 ∂μ) atTop
        (𝓝 (t ⬝ᵥ S *ᵥ t)) := by
    have he (k : ℕ+) :
        (∫ h, (∑ i, t i * X k h i) ^ 2 ∂μ) =
          ∑ i, ∑ j, (t i * t j) * (∫ h, X k h i * X k h j ∂μ) := by
      have hf (h : Packet10Site → ℤ) : (∑ i, t i * X k h i) ^ 2 =
          ∑ i, ∑ j, (t i * t j) * (X k h i * X k h j) := by
        rw [pow_two, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hi (i j : ι) :
          Integrable (fun h => (t i * t j) * (X k h i * X k h j)) μ :=
        ((hcov i j).1 k).const_mul _
      simp_rw [hf, integral_finsetSum Finset.univ (fun i _ =>
        integrable_finsetSum _ (fun j _ => hi i j)),
        integral_finsetSum Finset.univ (fun j _ => hi _ j), integral_const_mul]
    simp_rw [he]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    convert tendsto_const_nhds.mul (hcov i j).2 using 1
    ring
  have hS : S.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun t => by
    rw [star_trivial]
    exact ge_of_tendsto' (hsecond t) fun k => integral_nonneg (fun _ => sq_nonneg _)
  refine ⟨hS, ?_⟩
  let e := OrderIso.pnatIsoNat
  let Q := multivariateGaussian 0 S
  have h := TendstoInDistribution.of_tendsto_charFun
    (X := fun n h => X (e.symm n) h) (P := fun _ => μ)
    (X' := id) (P' := Q) (fun n => (hX _).aemeasurable) measurable_id.aemeasurable
      (fun t => ?_)
  · refine ⟨fun k => (hX k).aemeasurable, measurable_id.aemeasurable, ?_⟩
    refine (h.tendsto.comp e.tendsto_atTop).congr (fun k => ?_)
    apply Subtype.ext
    change μ.map (X (e.symm (e k))) = μ.map (X k)
    rw [OrderIso.symm_apply_apply]
  · let Z₀ (k : ℕ+) := TiltedIsing.testPairing μ k (⇑(∑ i, t i • F i : 𝓢(Plane, ℝ)))
    let Z (n : ℕ) := Z₀ (e.symm n)
    have hZ (k : ℕ+) : Measurable (Z₀ k) := packet10_heightPairing_measurable μ k _
    have hpair (k : ℕ+) (M : PlaneHoneycombMatching) :
        Z₀ k (matchingHeight M) = ∑ i, t i * X k (matchingHeight M) i :=
      packet10_testPairing_sum_smul_matching ν M k F t
    have hZ₂ : Tendsto (fun k : ℕ+ => ∫ h, (Z₀ k h) ^ 2 ∂μ) atTop (𝓝 (t ⬝ᵥ S *ᵥ t)) := by
      refine (hsecond t.ofLp).congr (fun k => ?_)
      have ht : Measurable (fun h => ∑ i, t i * X k h i) := by
        apply Finset.measurable_sum
        intro i _
        exact measurable_const.mul ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).measurable.comp (hX k))
      rw [hmap, integral_map hM.aemeasurable (ht.pow_const 2).aestronglyMeasurable,
        integral_map hM.aemeasurable ((hZ k).pow_const 2).aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall fun M => congrArg (fun y : ℝ => y ^ 2) (hpair k M).symm)
    have hf : TendstoInDistribution Z atTop id (fun _ => μ)
        (gaussianReal 0 (t ⬝ᵥ S *ᵥ t).toNNReal) :=
      ⟨fun n => (packet10_heightPairing_measurable μ _ _).aemeasurable,
        measurable_id.aemeasurable, (hscalar t hZ₂).tendsto.comp e.symm.tendsto_atTop⟩
    rw [charFun_map_eq_charFun_map_inner_one measurable_id.aemeasurable]
    change Tendsto _ atTop (𝓝 (charFun (Q.map (fun x => ⟪x, t⟫)) 1))
    rw [gaussian_project S hS]
    have hc := hf.tendsto_charFun 1
    rw [Measure.map_id] at hc
    refine hc.congr fun n => ?_
    rw [charFun_map_eq_charFun_map_inner_one (hX _).aemeasurable]
    congr 1
    have hLin : μ.map (fun h => ⟪X (e.symm n) h, t⟫) = μ.map (Z n) := by
      rw [hmap, Measure.map_map (by fun_prop) hM,
        Measure.map_map (packet10_heightPairing_measurable μ _ _) hM]
      congr 1
      funext M
      simp only [Function.comp_def, X, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        PiLp.toLp_apply]
      exact (packet10_testPairing_sum_smul_matching ν M (e.symm n) F t).symm
    exact hLin.symm

end TiltedIsing.Impl.RG.Weak51
