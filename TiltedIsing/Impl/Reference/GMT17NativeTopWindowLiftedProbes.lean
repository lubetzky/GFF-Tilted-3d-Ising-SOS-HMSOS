-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeFixedWordLimit
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowConfinement
import all TiltedIsing.Impl.Reference.GMT17NativeKineticMomentBound
import all TiltedIsing.Impl.Reference.GMT17NativeBareChargedLegs
import TiltedIsing.Impl.Reference.GMT17NativeFixedPlacementLimit
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorEndpointResponse
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import TiltedIsing.Impl.RG.ReferenceLatticeUVNaturality
import Mathlib.Tactic

/-! # Fixed lifted charged insertions and the ordered Majorana probe -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster
open Filter Topology

/-- Move the ordered output word to a fixed probe algebra, including
the seam sign of its lifted lattice sites. -/
noncomputable def topLiftedOutputProbe (n : ℕ) {m : ℕ} (w : Fin (2 * m) → Leg) :
    GeneratorSpace (2 * pairCount n) →ₗ[ℂ] GeneratorSpace m :=
  LinearMap.pi fun i =>
    seamSign n (w i).1 •
      (LinearMap.proj (fieldIndex (reduceSite n (w i).1) (w i).2)).comp
        (nativeChargedExternalReturn (pairCount n))

/-- The normalized ordered extraction is the top coefficient of the
common probe algebra, with the exterior factorial included. -/
theorem liftedKernel_chargedReturn_eq_topCoefficient (n : ℕ) {m : ℕ}
    (w : Fin (2 * m) → Leg) (Y : Algebra (2 * pairCount n)) :
    liftedKernel n w (ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n)) Y) =
      ((2 * m).factorial : ℂ)⁻¹ *
        topCoefficient m (ExteriorAlgebra.map (topLiftedOutputProbe n w) Y) := by
  let P := nativeChargedExternalReturn (pairCount n)
  let Q := topLiftedOutputProbe n w
  let L := (liftedKernel n w).comp (ExteriorAlgebra.map P).toLinearMap
  let R := (((2 * m).factorial : ℂ)⁻¹) •
    (topCoefficient m).comp (ExteriorAlgebra.map Q).toLinearMap
  have hword (k : ℕ) (u : Fin k → GeneratorSpace (2 * pairCount n)) :
      liftedKernel n w (ExteriorAlgebra.ιMulti ℂ k (P ∘ u)) =
        ((2 * m).factorial : ℂ)⁻¹ * topCoefficient m (ExteriorAlgebra.ιMulti ℂ k (Q ∘ u)) := by
    by_cases he : k = 2 * m
    · subst k
      rw [liftedKernel_ιMulti_same, topCoefficient_ιMulti]
      rfl
    · rw [liftedKernel_ιMulti_ne _ _ _ he, topCoefficient, coord_ιMulti_eq_zero_of_card_ne, mul_zero]
      simpa only [Finset.card_univ, Fintype.card_fin] using Ne.symm he
  have h : L = R := by
    apply (monomialBasis (2 * pairCount n)).ext
    intro U
    simp only [L, R, LinearMap.comp_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
      smul_eq_mul]
    rw [SiteCluster.monomialBasis_eq_ιMulti U, ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.map_apply_ιMulti]
    exact hword U.card _
  exact LinearMap.congr_fun h Y

/-- At coincident lifted input and output positions the source vector
is the plane site coefficient. Other reduced positions are rejected. -/
theorem topLiftedOutputProbe_chargedBareLeg {n m N : ℕ} (hN : N < n + 2)
    (w : Fin (2 * m) → Leg) (x : Position)
    (hx : |x.1| ≤ (N : ℤ) ∧ |x.2| ≤ (N : ℤ))
    (hw : ∀ i, |(w i).1.1| ≤ (N : ℤ) ∧ |(w i).1.2| ≤ (N : ℤ)) :
    topLiftedOutputProbe n w (chargedBareLeg n x) =
      fun i => if x = (w i).1 then constantSiteVector x (w i).2 else 0 := by
  classical
  funext i
  have h : nativeChargedExternalReturn (pairCount n) (chargedBareLeg n x) = siteVector n x := by
    rw [chargedBareLeg_eq]
    simp only [map_sum, map_smul, map_add, nativeChargedExternalReturn, LinearMap.comp_apply,
      blackCoordinates_black, blackCoordinates_white, map_zero, add_zero]
    unfold siteVector majoranaVector
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [smul_smul]
    conv_lhs =>
      rw [← Pi.basisFun_apply, Module.Basis.constr_basis]
    rfl
  change liftedLegEval n (w i) (nativeChargedExternalReturn (pairCount n) (chargedBareLeg n x)) = _
  rw [h]
  exact liftedSiteEvaluation_eq_plane_in_box n N hN x (w i).1 hx (hw i) (w i).2

/-- The fixed occurrence probes reproduce the actual integrated vector
with its phases and its antiperiodic seam signs. -/
theorem topChargedLift_map_fastVector {q : ℕ} (n : ℕ) (a : Fin q → Leg)
    (x : Position) (f : Fin 4 → Fin q) (hf : ∀ γ, a (f γ) = (x, γ)) :
    firstStepGaussianLinearGeneratorMap (nativeChargedLiftProbes n a) (nativeChargedLiftProbes n a)
      (∑ γ, constantSiteVector x γ • duplicateMajorana q (Pi.single (f γ) 1)) =
      chargedBareLeg n x := by
  classical
  rw [chargedBareLeg_eq]
  simp only [map_sum, map_smul, duplicateMajorana_single, map_add,
    firstStepGaussianLinearGeneratorMap_black, firstStepGaussianLinearGeneratorMap_white]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hprobe :
      nativeChargedLiftProbes n a (f γ) =
        Pi.single (externalSlot n (reduceSite n x) γ) (seamSign n x) := by
    funext j
    have he : nativeFastSiteEquiv n (reduceSite n x, γ) =
        externalSlot n (reduceSite n x) γ :=
      Fin.ext (nativeFastSiteEquiv_val n _ _)
    simp only [nativeChargedLiftProbes, hf γ, he, Pi.single_apply, eq_comm]
  rw [hprobe]
  simp only [Finset.sum_ite_eq', Pi.single_apply, ite_smul, zero_smul,
    Finset.mem_univ, ite_true, constantSiteVector]
  rw [← smul_add, smul_smul]

/-- One fixed geometric insertion tuple has the physical lifted limit.
The chosen color labels are allowed to repeat across vertices. -/
theorem topLiftedContourCumulant_tendsto {r m q : ℕ}
    (k : Fin (r + 1) → ℕ) (p : ∀ i, Fin (k i) → Position) (w : Fin (2 * m) → Leg)
    (a : Fin q → Leg) (f : ∀ i j, Fin 4 → Fin q)
    (hf : ∀ i j γ, a (f i j γ) = (p i j, γ))
    (N : ℕ) (hp : ∀ i j, |(p i j).1| ≤ (N : ℤ) ∧ |(p i j).2| ≤ (N : ℤ))
    (hw : ∀ j, |(w j).1.1| ≤ (N : ℤ) ∧ |(w j).1.2| ≤ (N : ℤ)) :
    let W (i : Fin (r + 1)) := ExteriorAlgebra.ιMulti ℂ (k i) (fun j =>
      (∑ γ : Fin 4, constantSiteVector (p i j) γ • duplicateMajorana q (Pi.single (f i j γ) 1),
        fun t => if p i j = (w t).1 then constantSiteVector (p i j) (w t).2 else 0))
    Tendsto (fun n : ℕ => liftedKernel n w
      (ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
        (siteMixedLogCoefficient (nativeChargedCovariance n (finiteCovariance n 0 0))
          (fun i => ExteriorAlgebra.ιMulti ℂ (k i) (fun j => chargedBareLeg n (p i j))))))
      atTop (𝓝 ((((2 * m).factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹) *
        topCoefficient m (gaussianCovarianceJointCumulant
          (Matrix.of fun i j => planeCovariance 0 0 (a i) (a j) / 2) W))) := by
  classical
  intro W
  have hlim := nativeChargedLiftCumulant_tendsto_plane 0 a W Finset.univ
    (u := fun _ => (0 : ℂ)) (z := 0) tendsto_const_nhds (by simp)
  apply (hlim.const_mul (((2 * m).factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹)).congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  have hN : N < n + 2 := by omega
  let C := nativeChargedCovariance n (finiteCovariance n 0 0)
  let G := firstStepGaussianLinearGeneratorMap (nativeChargedLiftProbes n a) (nativeChargedLiftProbes n a)
  let Q := topLiftedOutputProbe n w
  let Y (i : Fin (r + 1)) := diagSub (2 * pairCount n)
    (ExteriorAlgebra.ιMulti ℂ (k i) (fun j => chargedBareLeg n (p i j)))
  have hY (i : Fin (r + 1)) :
      ExteriorAlgebra.map (G.prodMap (LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m)) (W i) =
        ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace (2 * pairCount n) →ₗ[ℂ]
          GeneratorSpace (2 * pairCount n)).prodMap Q) (Y i) := by
    simp only [W, Y, diagSub, ExteriorAlgebra.map_apply_ιMulti]
    congr 1
    funext j
    exact Prod.ext (topChargedLift_map_fastVector n a (p i j) (f i j) (hf i j))
      (topLiftedOutputProbe_chargedBareLeg hN w (p i j) (hp i j) hw).symm
  change (_ * (monomialBasis m).coord Finset.univ
    (gaussianCovarianceJointCumulant C (fun i => ExteriorAlgebra.map
      (G.prodMap (LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m)) (W i)))) = _
  simp_rw [hY]
  rw [referenceLatticeUV_jointCumulant_map]
  rw [liftedKernel_chargedReturn_eq_topCoefficient]
  change _ = ((2 * m).factorial : ℂ)⁻¹ * topCoefficient m
    (ExteriorAlgebra.map Q (((r + 1).factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant C Y))
  rw [map_smul, map_smul, smul_eq_mul, mul_assoc]
  rfl

end TiltedIsing.Impl.Reference.GMT17Native
