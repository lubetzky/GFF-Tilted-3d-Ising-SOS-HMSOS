-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitiveWindowMask
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionFastPlaneTags
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionPlaneFastRows
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedNativeRows
import Mathlib.Tactic

/-! # The masked outer window children as sums over original fast addresses (M1.1, step 1)

The masked child `physicalT3NativeUVPlanarOuterWindowRawMask ... (uvPlanarFitsIn Z) k` of primitive
order `k+1` is, at every ordered word whose support lies in the output window, the sum over the
original fast addresses `UVPlaneFastRawAddress Z {k} d` of their weights, with the compensator
address `.inl` removed. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

attribute [local instance] nativeUVPlanarOuterImagesOrder

/-- The planar window amplitude at zero source is the allocated amplitude at the empty source
word. -/
theorem vacuumPlanarWindowAmplitude_zero_eq_allocated
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (e : Fin 2 → CoefficientRgEdge) :
    vacuumPlanarWindowAmplitude D β ξ w e 0 =
      fun P => vacuumPlanarAllocatedAmplitude D β ξ w P [] := by
  funext P
  by_cases hP : P.isRight
  · simp [vacuumPlanarWindowAmplitude, vacuumPlanarAllocatedAmplitude, hP]
  · simp [vacuumPlanarWindowAmplitude, vacuumPlanarAllocatedAmplitude, hP]

/-- **The masked child as a sum of fast addresses.** At an ordered word `(α, z)` of at least two
legs whose original support lies in the window of `d` output sites, the masked child of primitive
order `k+1` is the sum of the weights of the fast addresses `.inr` on the pattern set `Z`. -/
theorem physicalT3_outerWindowRawMask_eq_sum_fastRows
    {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (e : Fin 2 → CoefficientRgEdge)
    (sites : ℕ ≃ HexCoord) (patch : Finset HexVertex) (Z : Finset TorusFirstTreesPlanarInput)
    (hZ : ∀ a ∈ Z, a.support ⊆ patch) {n d : ℕ}
    (loc : HexVertex → Fin n) (x : Fin n → Pt)
    (hsite : ∀ v ∈ patch, x (loc v) = torusFirstStepModeCoordinates v.1)
    (J : JetKernel (P.O i y).shell.p) (k m : ℕ) (α : Fin m → JetLeg) (z : Fin m → Pt)
    (hm : 2 ≤ m)
    (hS : Finset.univ.image (initialEndpoint_originalTuple (fun j => (α j).1) (fun j => -z j)) ⊆
      firstTreeWindowSupport sites d) :
    let F := P.K i
    let site (j : Fin d) := -firstTreeWindowSite sites d j
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v => F.covariance.kernel y (x u - x v)
    let B (u : Fin n) (j : Fin d) := (Real.sqrt P.C.scale : ℂ) * F.externalKernel y (x u - site j)
    let A (u : Fin n) (j : Fin d) := (Real.sqrt P.C.scale : ℂ)⁻¹ * F.externalKernel y (site j - x u)
    let emit := firstStepGaussianLinearGeneratorMap B A
    let amp := vacuumPlanarWindowAmplitude D β ξ F.weights e 0
    physicalT3NativeUVPlanarOuterWindowRawMask Q P i y sites (uvPlanarFitsIn Z) k m α z =
      ∑ h : UVPlaneFastRawAddress Z {k} d,
        if h.isRight then h.weight fast loc emit amp sites J [] m α z else 0 := by
  classical
  intro F site fast B A emit amp
  let tag : TorusFirstTreesPlanarInput → Unit := fun _ => ()
  let t : Option Unit → ℂ := fun o => o.elim 0 (fun _ => 1)
  have hEval := physicalT3_taggedPlaneFastRaw_eval fast loc emit Z amp tag {k} sites J [] m α z t
  have hSum := physicalT3TaggedPlaneFastRaw_eq_sum_monomials fast loc emit Z amp tag {k} sites J [] m α z
  rw [hSum, map_sum] at hEval
  -- the evaluation of the monomials removes the compensator address
  have hTerm (h : UVPlaneFastRawAddress Z {k} d) :
      MvPolynomial.eval t (MvPolynomial.monomial (UVPlaneFastRawAddress.multidegree tag h)
        (UVPlaneFastRawAddress.weight fast loc emit amp sites J [] m α z h)) =
        if h.isRight then h.weight fast loc emit amp sites J [] m α z else 0 := by
    rcases h with h | ⟨k', I, P, hist⟩
    · simp [UVPlaneFastRawAddress.multidegree, MvPolynomial.eval_monomial, t]
    · simp only [UVPlaneFastRawAddress.multidegree, childTagMonomial_eval, Sum.isRight_inr,
        ite_true]
      simp [t, tag]
  simp only [hTerm] at hEval
  rw [hEval]
  simp only [↓reduceIte]
  have hsmall : 2 * P.C.scale < firstIntegrationBoundaryScale F.weights := by
    simpa only [F, P.scale_eq, P.weight_eq] using P.small i
  have hprofile : ∀ q, F.externalMultiplier y q =
      firstStepFamilyPeriodicExternal F.weights firstParametersProfile.toFun (2 * P.C.scale) q := by
    simpa only [F, P.weight_eq] using P.external_eq i y
  have heven := F.movingExternalKernel_even_of_profile y hsmall hprofile
  have hNe : (Finset.univ.image (initialEndpoint_originalTuple (fun j => (α j).1)
      (fun j => -z j))).Nonempty := by
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    exact Finset.univ_nonempty.image _
  have hK := physicalT3_nativeUVPlanarOuterWindow_eq_siteLogCoordinate_of_subset Q F y heven
    P.packingSize (P.packing i) e sites patch Z hZ loc x hsite _ hS hNe k
  dsimp only at hK
  have hLog : physicalT3PlaneFastTagLog fast loc emit Z amp tag k t =
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
        ((externalCovarianceFunctional fast).comp
          (ExteriorAlgebra.map (LinearMap.id.prod (LinearMap.id.comp emit))).toLinearMap)
        (∑ p ∈ Z, vacuumPlanarWindowInput loc amp p)) (k+1) := by
    simp only [physicalT3PlaneFastTagLog]
    have hY : (∑ P : Z, vacuumPlanarWindowInput loc (fun p => t (some (tag p)) * amp p) P.val) =
        ∑ p ∈ Z, vacuumPlanarWindowInput loc amp p := by
      rw [← Finset.sum_coe_sort Z (vacuumPlanarWindowInput loc amp)]
      refine Finset.sum_congr rfl fun P _ => ?_
      simp [t, tag]
    rw [hY]
    congr 1
    apply PowerSeries.ext
    intro j
    simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, map_pow, LinearMap.id_comp]
  have hKern (S : Finset FieldOccurrence) (hS' : S = Finset.univ.image
      (initialEndpoint_originalTuple (fun j => (α j).1) (fun j => -z j))) :
      physicalT3NativeUVPlanarOuterWindowMask Q (P.K i) P.packingSize (P.packing i) sites y S
        (uvPlanarFitsIn Z) (k+1) =
      ∑ k' : ↥({k} : Finset ℕ), physicalT3PlaneOuterSupport sites
        (fun I => (monomialBasis d).coord I
          (physicalT3PlaneFastTagLog fast loc emit Z amp tag k'.val t)) S := by
    subst hS'
    rw [Finset.sum_coe_sort ({k} : Finset ℕ) (fun k' => physicalT3PlaneOuterSupport sites
        (fun I => (monomialBasis d).coord I
          (physicalT3PlaneFastTagLog fast loc emit Z amp tag k' t)) _),
      Finset.sum_singleton, physicalT3PlaneOuterSupport_eq_coordinate, hLog]
    exact hK.symm
  have hJ : (JetKernel.smul (t none) J).value m α z = 0 := by
    simp [JetKernel.smul, t]
  unfold physicalT3PlaneOuterRaw physicalT3NativeUVPlanarOuterWindowRawMask
  simp only [sourceRGRawAdd, coefficientRgZeroJetRaw, coefficientRgTorusFirstStepOrderedBulkKernel,
    initialEndpoint_orderedSupport, ↓reduceIte, hJ, add_zero]
  by_cases hj : 2 ≤ m ∧ ∀ i, (α i).2 = JetMultiIndex.zero
  · simp only [ite_eq_left hj]
    congr 2
    exact hKern _ (by ext; simp)
  · simp only [ite_eq_right hj]

end TiltedIsing.Impl.RG.Packet3
