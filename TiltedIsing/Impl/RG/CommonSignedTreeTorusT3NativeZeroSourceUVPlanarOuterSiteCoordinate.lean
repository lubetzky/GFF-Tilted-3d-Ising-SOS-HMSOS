-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOuterExhaustion
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterEmpty
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionProjection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterLift
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOuterOrders
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterParity
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterRawPolynomial
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterSectionLog
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterSection

/-! # Original site coordinates of a fixed ordinary UV order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Weak51
open scoped FirstSourceGaussianBanach

/-- The independent finite original-site logarithm and the order-tagged
ordinary outer window give the same nonempty exterior coordinate.
The input support mask is applied to the complete original tuple, and
the factorial belongs to its primitive connected order. -/
theorem physicalT3_nativeUVPlanarOuterWindow_eq_siteLogCoordinate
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
    (r : ℕ) :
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
    read (log r) =
      physicalT3NativeUVPlanarOuterWindow Q K L M sites z S (W.image firstTreePatchVertexEquiv) (r+1) := by
  classical
  intro site fast B A F E X log read
  let I' := FirstTreeInputTupleIndex FirstTreeCanonicalInput
  let fits (p : FirstTreeCanonicalInput) :=
    firstTreePatchSupport (firstTreeCanonicalInputData L M p).2.2 ⊆ W.image firstTreePatchVertexEquiv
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
  simp only [physicalT3NativeUVPlanarOuterWindow, ite_eq_left hne, f, fits, hRead]

private theorem nativeUVPlanarOuterWindow_eq_zero_of_odd
    [LinearOrder FieldOccurrence] {I : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (S : Finset FieldOccurrence) (W : Finset HexVertex)
    (hS : ¬ Even S.card) (r : ℕ) :
    physicalT3NativeUVPlanarOuterWindow Q K L M sites z S W (r+1) = 0 := by
  classical
  by_cases hne : S.Nonempty
  · rw [physicalT3NativeUVPlanarOuterWindow, ite_eq_left hne]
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
  · simp [physicalT3NativeUVPlanarOuterWindow, hne]

/-- On the finite jet section, the entire positive part of the original
site logarithm at one ordinary order is the ordered polynomial of the
same masked primitive order. The finite lift transports the original
exterior order and Fermi phases. -/
theorem physicalT3_nativeUVPlanarOuterWindow_eq_siteLogPositive
    [LinearOrder FieldOccurrence] {I : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (heven : ∀ q, K.externalKernel z (-q) = K.externalKernel z q)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (e : Fin 2 → CoefficientRgEdge) (sites : ℕ ≃ HexCoord)
    (W : Finset HexVertex) {n d : ℕ} (loc : HexVertex → Fin n) (s : Fin n → Pt)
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
    let X := ∑ p ∈ vacuumPlanarWindowInputs W,
      vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ K.weights e 0) p
    let U (S : Finset FieldOccurrence) :=
      physicalT3NativeUVPlanarOuterWindow Q K L M sites z S (W.image firstTreePatchVertexEquiv) (r+1)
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
    nativeUVPlanarOuterWindow_eq_zero_of_odd Q K z L M sites S _ hS r
  have hOne (x : Fin 2 × V) : U {occ x} = 0 := hOdd _ (by simp)
  have hCoord (S : Finset (Fin 2 × V)) (hne : S.Nonempty) :
      b.coord (S.image occ) Y = U (S.image occ) := by
    have hsub : S.image occ ⊆ firstTreeWindowSupport sites d := by
      intro x hx
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
      exact hV u
    exact physicalT3_nativeUVPlanarOuterWindow_eq_siteLogCoordinate Q K z heven L M e sites
      W loc s hsite (S.image occ) hsub (hne.image occ) r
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
      · simpa only [if_pos hj] using hCoord S hne
      · simp only [if_neg hj, map_zero])
  exact (hSum.unique ((hasSum_ite_eq (0 : ℕ) (ExteriorAlgebra.map map
    (Y - b.coord ∅ Y • b ∅))).congr_fun (fun j => by by_cases hj : j = 0 <;> simp [hj, b, map]))).symm

end TiltedIsing.Impl.RG.Packet3
