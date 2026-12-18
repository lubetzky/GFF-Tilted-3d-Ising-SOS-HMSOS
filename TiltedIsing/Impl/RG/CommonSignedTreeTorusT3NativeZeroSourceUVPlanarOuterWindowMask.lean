-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOuterSiteCoordinate
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterEmptyMask
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOuterOrders
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOuterSiteCoordinate
import Mathlib.Tactic

/-! # The masked planar outer window and its site logarithm (M1, step 2)

`physicalT3NativeUVPlanarOuterWindowMask` is `physicalT3NativeUVPlanarOuterWindow` with the patch
mask `firstTreePatchSupport ... ⊆ window` replaced by an arbitrary predicate `fits` on canonical
inputs. For the predicate "the pattern lies in the finite set `Z` of original inputs supported in
`W`" the coordinate and positive-part identities with the site logarithm hold verbatim. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Weak51
open scoped Classical ENNReal FirstSourceGaussianBanach

section Def

variable [LinearOrder FieldOccurrence]
  {ι : Type*} {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
  {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
  {C : FirstStepFamilyConstants}
  (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
  (K : FirstStepFamilyData ι C) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
  (sites : ℕ ≃ HexCoord) (y : ι)

/-- The original ordinary coefficient with each complete input restricted by the predicate
`fits`. The primitive order is retained. -/
@[expose] noncomputable def physicalT3NativeUVPlanarOuterWindowMask
    (S : Finset FieldOccurrence) (fits : FirstTreeCanonicalInput → Prop) : ℕ → ℂ
  | 0 => 0
  | k+1 => if S.Nonempty then
      ∑' i : Fin (k+1) → FirstTreeCanonicalInput,
        if ∀ v, fits (i v) then
          movingFirstStepSignedGlobalCoefficient Q L M K y 1 sites ⟨k,i⟩ S
        else 0
    else 0

end Def

/-- The masked version of `physicalT3_nativeUVPlanarOuterWindow_eq_siteLogCoordinate`. -/
theorem physicalT3_nativeUVPlanarOuterWindow_eq_siteLogCoordinate_of_subset
    [LinearOrder FieldOccurrence] {I : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (heven : ∀ q, K.externalKernel z (-q) = K.externalKernel z q)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (e : Fin 2 → CoefficientRgEdge) (sites : ℕ ≃ HexCoord)
    (W : Finset HexVertex) (Z : Finset TorusFirstTreesPlanarInput)
    (hZ : ∀ a ∈ Z, a.support ⊆ W) {n d : ℕ} (loc : HexVertex → Fin n) (s : Fin n → Pt)
    (hsite : ∀ x ∈ W, s (loc x) = torusFirstStepModeCoordinates x.1)
    (S : Finset FieldOccurrence) (hS : S ⊆ firstTreeWindowSupport sites d) (hne : S.Nonempty)
    (r : ℕ) :
    let site (j : Fin d) := -firstTreeWindowSite sites d j
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v => K.covariance.kernel z (s u - s v)
    let B (u : Fin n) (j : Fin d) := (Real.sqrt C.scale : ℂ) * K.externalKernel z (s u - site j)
    let A (u : Fin n) (j : Fin d) := (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel z (site j - s u)
    let F := firstStepGaussianLinearGeneratorMap B A
    let E := (externalCovarianceFunctional fast).comp
      (ExteriorAlgebra.map (LinearMap.id.prod (LinearMap.id.comp F))).toLinearMap
    let X := ∑ p ∈ Z,
      vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ K.weights e 0) p
    let log (r : ℕ) := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X) (r+1)
    let read (Y : Algebra d) := (initialEndpoint_exteriorBasis.coord S)
      (ExteriorAlgebra.map (initialEndpoint_windowGeneratorMap sites d) Y)
    read (log r) =
      physicalT3NativeUVPlanarOuterWindowMask Q K L M sites z S
        (fun p : FirstTreeCanonicalInput => (Sum.inl p.1 : TorusFirstTreesPlanarInput) ∈ Z) (r+1) := by
  classical
  intro site fast B A F E X log read
  let I' := FirstTreeInputTupleIndex FirstTreeCanonicalInput
  let fits (p : FirstTreeCanonicalInput) := (Sum.inl p.1 : TorusFirstTreesPlanarInput) ∈ Z
  let term (i : I') := firstStepFamilyCanonicalSourceSeriesTerm Q L M K z 1 1
    (firstTreeWindowSite sites d) i
  let f (i : I') := if ∀ v, fits (i.2 v) then read (term i) else 0
  have hphys := firstTreeWindowSupport_physical sites d S hS
  have hRead (i : I') : read (term i) =
      movingFirstStepSignedGlobalCoefficient Q L M K z 1 sites i S := by
    have hle := firstTreeSupportWindowSize_le sites d S hS
    change movingFirstStepSignedWindowCoefficient Q L M K z 1 sites d i S = _
    rw [movingFirstStepSignedGlobalCoefficient, ite_eq_left hphys]
    exact (movingFirstStepSignedWindowCoefficient_include Q L M K z 1 sites sites
      (Fin.castLE hle) (Fin.castLE_injective hle) (fun _ => rfl) i S
      (firstTreePhysicalSupport_subset_window sites S hphys)).symm
  have hFibre : read (log r) = ∑' b, f ⟨r,b⟩ := by
    have h := vacuumPlanarSpatial_outerOrder_empty_eq_canonical_of_subset Q K z heven L M e
      W Z hZ loc s hsite site LinearMap.id r
    change log r = ∑' v : Fin (r+1) → {p : FirstTreeCanonicalInput // fits p},
      ExteriorAlgebra.map LinearMap.id
        (firstStepFamilyCanonicalSourceSeriesTerm Q L M K z 1 1 (fun j => -site j) ⟨r, fun j => (v j).val⟩)
      at h
    let C' := {p : FirstTreeCanonicalInput // fits p}
    let ins (p : C') : ↥Z × Bool := (⟨.inl p.val.1, p.property⟩, p.val.2)
    have hinj : Function.Injective ins := by
      intro p p' he
      have hp := congrArg (fun u => u.2) he
      have hq := congrArg (fun u : ↥Z × Bool => u.1.val) he
      exact Subtype.ext (Prod.ext (Sum.inl.inj hq) hp)
    let canonicalWindowFinite : Finite C' := Finite.of_injective ins hinj
    let canonicalWindowFintype : Fintype C' := Fintype.ofFinite C'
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
  rw [hFibre]
  simp only [physicalT3NativeUVPlanarOuterWindowMask, ite_eq_left hne, f, fits, hRead]
  refine tsum_congr fun b => ?_
  by_cases hb : ∀ v, (Sum.inl (b v).1 : TorusFirstTreesPlanarInput) ∈ Z <;> simp [hb]

private theorem nativeUVPlanarOuterWindowMask_eq_zero_of_odd
    [LinearOrder FieldOccurrence] {I : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (S : Finset FieldOccurrence) (fits : FirstTreeCanonicalInput → Prop)
    (hS : ¬ Even S.card) (r : ℕ) :
    physicalT3NativeUVPlanarOuterWindowMask Q K L M sites z S fits (r+1) = 0 := by
  classical
  by_cases hne : S.Nonempty
  · rw [physicalT3NativeUVPlanarOuterWindowMask, ite_eq_left hne]
    rw [tsum_congr (g := fun _ => 0)]
    swap
    · intro i
      split_ifs with h
      · rw [nativeUV_outerSignedTerm_eq]
        by_cases hp : FirstTreePhysicalSupport S
        · have hz := firstStepFamilyCanonicalSourceSeriesTerm_unbalanced Q K z L M (fun _ => 1) 1
            (firstTreeWindowSite sites (firstTreeSupportWindowSize sites S)) ⟨r,i⟩
            (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S)
            (vacuumPlanarSpatial_oddSupport_unbalanced sites S hp hS)
          simp only [firstStepFamilySourceGlobalCoefficient, hp, ite_true,
            firstStepFamilySourceWindowCoefficient, hz, mul_zero]
        · simp [firstStepFamilySourceGlobalCoefficient, hp]
      · rfl
    exact tsum_zero
  · simp [physicalT3NativeUVPlanarOuterWindowMask, hne]

/-- The masked version of `physicalT3_nativeUVPlanarOuterWindow_eq_siteLogPositive`. -/
theorem physicalT3_nativeUVPlanarOuterWindow_eq_siteLogPositive_of_subset
    [LinearOrder FieldOccurrence] {I : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (heven : ∀ q, K.externalKernel z (-q) = K.externalKernel z q)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (e : Fin 2 → CoefficientRgEdge) (sites : ℕ ≃ HexCoord)
    (W : Finset HexVertex) (Z : Finset TorusFirstTreesPlanarInput)
    (hZ : ∀ a ∈ Z, a.support ⊆ W) {n d : ℕ} (loc : HexVertex → Fin n) (s : Fin n → Pt)
    (hsite : ∀ x ∈ W, s (loc x) = torusFirstStepModeCoordinates x.1)
    (V : Finset Pt) (p : Fin 2 → ℝ × ℝ) {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (hV : ∀ x : Fin 2 × V,
      vacuumPlanarSpatial_originalOccurrence V x ∈ firstTreeWindowSupport sites d)
    (cut : ℕ) (hcut : Fintype.card (Fin 2 × V) ≤ cut) (r : ℕ) :
    let site (j : Fin d) := -firstTreeWindowSite sites d j
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v => K.covariance.kernel z (s u - s v)
    let B (u : Fin n) (j : Fin d) := (Real.sqrt C.scale : ℂ) * K.externalKernel z (s u - site j)
    let A (u : Fin n) (j : Fin d) := (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel z (site j - s u)
    let F := firstStepGaussianLinearGeneratorMap B A
    let g := vacuumPlanarSpatial_jetGenerator ix
    let map := vacuumPlanarSpatial_outerSubstitution V p g
    let project := map.comp (initialEndpoint_windowGeneratorMap sites d)
    let E := (externalCovarianceFunctional fast).comp
      (ExteriorAlgebra.map (LinearMap.id.prod (project.comp F))).toLinearMap
    let X := ∑ p ∈ Z,
      vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ K.weights e 0) p
    let U (S : Finset FieldOccurrence) :=
      physicalT3NativeUVPlanarOuterWindowMask Q K L M sites z S
        (fun p : FirstTreeCanonicalInput => (Sum.inl p.1 : TorusFirstTreesPlanarInput) ∈ Z) (r+1)
    vacuumPlanarSpatial_positivePart m
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X) (r+1)) =
      vacuumPlanarSpatial_rawPolynomial V cut ix
        (coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel U p)) := by
  classical
  intro site fast B A F g map project E X U
  let E₀ := (externalCovarianceFunctional fast).comp
    (ExteriorAlgebra.map (LinearMap.id.prod F)).toLinearMap
  let log := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E₀ X) (r+1)
  let Y := ExteriorAlgebra.map (initialEndpoint_windowGeneratorMap sites d) log
  let b := initialEndpoint_exteriorBasis (X := FieldOccurrence)
  let occ := vacuumPlanarSpatial_originalOccurrence V
  have hOdd (S : Finset FieldOccurrence) (hS : ¬ Even S.card) : U S = 0 :=
    nativeUVPlanarOuterWindowMask_eq_zero_of_odd Q K z L M sites S _ hS r
  have hOne (x : Fin 2 × V) : U {occ x} = 0 := hOdd _ (by simp)
  have hCoord (S : Finset (Fin 2 × V)) (hne : S.Nonempty) :
      b.coord (S.image occ) Y = U (S.image occ) := by
    have hsub : S.image occ ⊆ firstTreeWindowSupport sites d := by
      intro x hx
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
      exact hV u
    exact physicalT3_nativeUVPlanarOuterWindow_eq_siteLogCoordinate_of_subset Q K z heven L M e sites
      W Z hZ loc s hsite (S.image occ) hsub (hne.image occ) r
  rw [← vacuumPlanarSpatial_zeroJetPolynomial_eq_rawPolynomial V p ix cut U hcut hOdd,
    ← vacuumPlanarSpatial_outerLogCoeff_map fast F project X (r+1)]
  change vacuumPlanarSpatial_positivePart m (ExteriorAlgebra.map project log) = _
  rw [← vacuumPlanarSpatial_outerPositive_eq_projectedPositive sites map log]
  have hSum := vacuumPlanarSpatial_outerHasSum_of_coordinates V p g
    (fun j : ℕ => if j = 0 then Y else 0) U hOne
    (fun S hne => by
      have h := hasSum_ite_eq (0 : ℕ) (U (S.image occ))
      refine h.congr_fun (fun j => ?_)
      by_cases hj : j = 0
      · simpa only [ite_eq_left hj] using hCoord S hne
      · simp only [ite_eq_right hj, map_zero])
  exact (hSum.unique ((hasSum_ite_eq (0 : ℕ) (ExteriorAlgebra.map map
    (Y - b.coord ∅ Y • b ∅))).congr_fun (fun j => by by_cases hj : j = 0 <;> simp [hj, b, map]))).symm

end TiltedIsing.Impl.RG.Packet3

