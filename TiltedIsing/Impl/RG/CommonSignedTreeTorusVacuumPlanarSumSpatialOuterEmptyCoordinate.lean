-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterEmpty
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterCoordinates
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterCoordinates
import TiltedIsing.Impl.RG.FirstSourcesWindowInputs
import Mathlib.Tactic

/-! # Summing the ordinary outer coordinate under its absolute reserve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Weak51
open scoped ENNReal FirstSourceGaussianBanach

/-- The ordinary outer logarithmic orders sum to the original window
coefficient at every nonempty support. This is the positive-field
part of the empty-source subword, before adjoining the local jet. -/
theorem vacuumPlanarSpatial_outerEmpty_hasSum_coord_of_outputBounds
    [LinearOrder FieldOccurrence] {I : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (heven : ∀ q, K.externalKernel z (-q) = K.externalKernel z q)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (e : Fin 2 → CoefficientRgEdge) (sites : ℕ ≃ HexCoord)
    (W : Finset HexVertex) {n d : ℕ} (loc : HexVertex → Fin n) (s : Fin n → Pt)
    (hsite : ∀ x ∈ W, s (loc x) = torusFirstStepModeCoordinates x.1)
    (S : Finset FieldOccurrence) (hS : S ⊆ firstTreeWindowSupport sites d) (hne : S.Nonempty)
    (a c : {x : ℝ // 0 < x}) (U : ℝ≥0∞) (hU : U ≠ ⊤)
    (hbound : ∀ f (root : Fin (2*f)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q L M K z (fun _ => 1) c.val
            (firstTreeWindowSite sites f) i) (firstTreeWindowOutput sites f) a.val root) ≤ U) :
    let site (j : Fin d) := -firstTreeWindowSite sites d j
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v => K.covariance.kernel z (s u - s v)
    let B (u : Fin n) (j : Fin d) := (Real.sqrt C.scale : ℂ) * K.externalKernel z (s u - site j)
    let A (u : Fin n) (j : Fin d) := (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel z (site j - s u)
    let F := firstStepGaussianLinearGeneratorMap B A
    let E := (externalCovarianceFunctional fast).comp
      (ExteriorAlgebra.map (LinearMap.id.prod (LinearMap.id.comp F))).toLinearMap
    let X := ∑ p ∈ vacuumPlanarWindowInputs W,
      vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ K.weights e 0) p
    let log (r : ℕ) := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X) (r+1)
    let read (Y : Algebra d) := (initialEndpoint_exteriorBasis.coord S)
      (ExteriorAlgebra.map (initialEndpoint_windowGeneratorMap sites d) Y)
    HasSum (fun r => read (log r))
      (vacuumPlanarOuterOrdinaryWindow Q K L M sites z S (W.image firstTreePatchVertexEquiv)) := by
  classical
  intro site fast B A F E X log read
  let I' := FirstTreeInputTupleIndex FirstTreeCanonicalInput
  let fits (p : FirstTreeCanonicalInput) :=
    firstTreePatchSupport (firstTreeCanonicalInputData L M p).2.2 ⊆ W.image firstTreePatchVertexEquiv
  let term (i : I') := firstStepFamilyCanonicalSourceSeriesTerm Q L M K z 1 1
    (firstTreeWindowSite sites d) i
  let coeff (i : I') := firstStepFamilySourceGlobalCoefficient Q L M K z 1 1 sites i S
  let f (i : I') := if ∀ v, fits (i.2 v) then read (term i) else 0
  have hphys := firstTreeWindowSupport_physical sites d S hS
  obtain ⟨_, _, hcoeff⟩ := firstStepFamilySourceEffectiveKernel_bound_of_marked
    Q L M K z (fun _ => 1) sites a c U hU hbound
  have hRead (i : I') : read (term i) = initialEndpoint_supportSign sites S * coeff i := by
    let d₀ := firstTreeSupportWindowSize sites S
    let j := Fin.castLE (firstTreeSupportWindowSize_le sites d S hS)
    have hproj : ExteriorAlgebra.map (firstTreeOutputRestriction j) (term i) =
        firstStepFamilyCanonicalSourceSeriesTerm Q L M K z 1 1 (firstTreeWindowSite sites d₀) i :=
      firstStepFamilyCanonicalSourceSeriesTerm_restrict Q L M K z 1 1 _ j i
    unfold read coeff
    simp only [firstStepFamilySourceGlobalCoefficient, hphys, ite_true, firstStepFamilySourceWindowCoefficient]
    rw [← vacuumPlanarSpatial_supportCoordinate sites S hphys, ← hproj,
      initialEndpoint_windowInteraction_restrict sites sites j
        (Fin.castLE_injective (firstTreeSupportWindowSize_le sites d S hS)) (fun _ => rfl)]
    exact (initialEndpoint_supportProjection_coordinate (firstTreeWindowSupport sites d₀) S
      (firstTreePhysicalSupport_subset_window sites S hphys) _).symm
  have hsum : Summable f := by
    apply Summable.of_norm_bounded ((hcoeff S hne).1.mul_left ‖initialEndpoint_supportSign sites S‖)
    intro i
    unfold f
    split
    · rw [hRead, norm_mul]
      exact le_rfl
    · rw [norm_zero]
      positivity
  have hFibre (r : ℕ) : read (log r) = ∑' b, f ⟨r,b⟩ := by
    have h := vacuumPlanarSpatial_outerOrder_empty_eq_canonical Q K z heven L M e
      W loc s hsite site LinearMap.id r
    change log r = ∑' v : Fin (r+1) → {p : FirstTreeCanonicalInput // fits p},
      ExteriorAlgebra.map LinearMap.id
        (firstStepFamilyCanonicalSourceSeriesTerm Q L M K z 1 1 (fun j => -site j) ⟨r, fun j => (v j).val⟩)
      at h
    let C' := {p : FirstTreeCanonicalInput // fits p}
    let ins (p : C') : ↥(vacuumPlanarWindowInputs W) × Bool := by
      refine (⟨.inl p.val.1, (mem_vacuumPlanarWindowInputs W _).mpr ?_⟩, p.val.2)
      have hp := p.property
      change firstTreePatchSupport (firstTreeCanonicalInputData L M p.val).2.2 ⊆ _ at hp
      rw [firstTreeCanonicalInputData_support] at hp
      intro x hx
      obtain ⟨y,hy,he⟩ := Finset.mem_image.mp (hp (Finset.mem_image_of_mem _ hx))
      exact firstTreePatchVertexEquiv.injective he ▸ hy
    have hinj : Function.Injective ins := by
      intro p p' he
      have hp := congrArg (fun u => u.2) he
      have hq := congrArg (fun u : ↥(vacuumPlanarWindowInputs W) × Bool => u.1.val) he
      exact Subtype.ext (Prod.ext (Sum.inl.inj hq) hp)
    letI canonicalWindowFinite : Finite C' := Finite.of_injective ins hinj
    letI canonicalWindowFintype : Fintype C' := Fintype.ofFinite C'
    let allowed := {b : Fin (r+1) → FirstTreeCanonicalInput // ∀ v, fits (b v)}
    let toAllowed : (Fin (r+1) → C') ≃ allowed :=
      ⟨fun b => ⟨fun v => (b v).val, fun v => (b v).property⟩,
       fun b v => ⟨b.val v,b.property v⟩, fun _ => rfl, fun _ => rfl⟩
    have hsite' : (fun j => -site j) = firstTreeWindowSite sites d := funext fun i => neg_neg _
    have hEq : log r = ∑ b : Fin (r+1) → C', term ⟨r, fun v => (b v).val⟩ := by
      rw [h, tsum_fintype]
      simp only [ExteriorAlgebra.map_id, AlgHom.id_apply, hsite', term]
      rfl
    calc
      read (log r) = ∑ b : Fin (r+1) → C', read (term ⟨r, fun v => (b v).val⟩) := by
        rw [hEq]
        unfold read
        simp only [map_sum]
      _ = ∑' b : allowed, read (term ⟨r,b.val⟩) := by
        rw [← toAllowed.tsum_eq, tsum_fintype]
        rfl
      _ = ∑' b, f ⟨r,b⟩ := by
        let allowedSet : Set (Fin (r+1) → FirstTreeCanonicalInput) := {b | ∀ v, fits (b v)}
        have hSub : (∑' b : allowed, read (term ⟨r,b.val⟩)) =
            ∑' b, allowedSet.indicator (fun b => read (term ⟨r,b⟩)) b :=
          tsum_subtype allowedSet (fun b => read (term ⟨r,b⟩))
        rw [hSub]
        apply tsum_congr
        intro b
        by_cases hb : ∀ v, fits (b v)
        · rw [Set.indicator_of_mem (show b ∈ allowedSet from hb)]
          exact (ite_eq_left hb).symm
        · rw [Set.indicator_of_notMem (show b ∉ allowedSet from hb)]
          exact (ite_eq_right hb).symm
  rw [vacuumPlanarSpatial_ordinaryWindow_eq_signedCoordinates Q K L M sites z S _ d hS hne]
  exact (hsum.hasSum.sigma (fun r => (hsum.sigma_factor r).hasSum)).congr_fun hFibre

end TiltedIsing.Impl.RG.Packet3

