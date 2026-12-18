-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterProjection
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOuterOrdinaryRaw
import Mathlib.Tactic

/-! # The compensated empty subword on the finite jet section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach

noncomputable local instance vacuumPlanarSpatialOuterSectionRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance vacuumPlanarSpatialOuterSectionSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

private theorem vacuumPlanarSpatial_ordinaryWindow_singleton
    [LinearOrder FieldOccurrence] {I : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (W : Finset HexVertex) (x : FieldOccurrence) (hx : x.1 = 0 ∨ x.1 = 1)
    (a c : {x : ℝ // 0 < x}) (U : ℝ≥0∞) (hU : U ≠ ⊤)
    (hbound : ∀ f (root : Fin (2*f)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q L M K z 1 c.val
            (firstTreeWindowSite sites f) i) (firstTreeWindowOutput sites f) a.val root) ≤ U) :
    vacuumPlanarOuterOrdinaryWindow Q K L M sites z {x} W = 0 := by
  have hbalance : ¬ InitialEndpointBalancedSupport {x} := by
    rcases hx with h | h <;> simp [InitialEndpointBalancedSupport, Finset.filter_singleton, h]
  have hz := vacuumPlanarOuterOrdinaryEnvelope_unbalanced Q K L M sites z {x} hbalance
  have h := ((vacuumPlanarOuterOrdinaryWindow_bounds_of_outputBounds Q K L M
     sites z a c U hU hbound).2 {x}).1 W
  change ‖vacuumPlanarOuterOrdinaryWindow Q K L M sites z {x} W‖ ≤
    ‖vacuumPlanarOuterOrdinaryEnvelope Q K L M sites z {x}‖ at h
  rw [hz, norm_zero] at h
  exact norm_le_zero_iff.mp h

/-- The ordered support polynomial of a signed table on the finite jet
section. The source amplitudes, if present, are already in the table. -/
@[expose] noncomputable def vacuumPlanarSpatial_zeroJetPolynomial
    [LinearOrder FieldOccurrence] {m : ℕ} (V : Finset Pt) (p : Fin 2 → ℝ × ℝ)
    (g : JetLeg × V → GeneratorSpace m) (k : Finset FieldOccurrence → ℂ) : Algebra m :=
  ∑ degree ∈ Finset.range (Fintype.card (Fin 2 × V) + 1), if 2 ≤ degree then
    (degree.factorial : ℂ)⁻¹ • ∑ α : Fin degree → Fin 4, ∑ x : Fin degree → V,
      coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel k p) degree
        (fun i => (α i, JetMultiIndex.zero)) (fun i => (x i).val) •
      ExteriorAlgebra.ιMulti ℂ degree (fun i => g ((α i, JetMultiIndex.zero),x i))
  else 0

/-- A signed coordinate sum on every nonempty retained support is enough
for a sum of the positive-degree exterior polynomials on that section. -/
theorem vacuumPlanarSpatial_outerHasSum_of_coordinates
    [LinearOrder FieldOccurrence] {m : ℕ} (V : Finset Pt) (p : Fin 2 → ℝ × ℝ)
    (g : JetLeg × V → GeneratorSpace m)
    (Y : ℕ → ExteriorAlgebra ℂ (FieldOccurrence →₀ ℂ)) (k : Finset FieldOccurrence → ℂ)
    (hOne : ∀ x : Fin 2 × V, k {vacuumPlanarSpatial_originalOccurrence V x} = 0)
    (hcoord : ∀ S : Finset (Fin 2 × V), S.Nonempty →
      HasSum (fun r => initialEndpoint_exteriorBasis.coord
        (S.image (vacuumPlanarSpatial_originalOccurrence V)) (Y r))
        (k (S.image (vacuumPlanarSpatial_originalOccurrence V)))) :
    let b := initialEndpoint_exteriorBasis (X := FieldOccurrence)
    HasSum (fun r => ExteriorAlgebra.map (vacuumPlanarSpatial_outerSubstitution V p g)
      (Y r - b.coord ∅ (Y r) • b ∅)) (vacuumPlanarSpatial_zeroJetPolynomial V p g k) := by
  classical
  intro b
  let occ := vacuumPlanarSpatial_originalOccurrence V
  let Lh := vacuumPlanarSpatial_outerSubstitution V p g
  let f (S : Finset (Fin 2 × V)) : Algebra m := ExteriorAlgebra.map Lh (b (S.image occ))
  have hs : HasSum (fun r => ExteriorAlgebra.map Lh (Y r - b.coord ∅ (Y r) • b ∅))
      (∑ S : Finset (Fin 2 × V), if S.Nonempty then k (S.image occ) • f S else 0) := by
    have hd (S : Finset (Fin 2 × V)) :
        HasSum (fun r => if S.Nonempty then b.coord (S.image occ) (Y r) • f S else 0)
          (if S.Nonempty then k (S.image occ) • f S else 0) := by
      by_cases h : S.Nonempty
      · simpa only [ite_eq_left h] using (hcoord S h).smul_const (f S)
      · simpa only [ite_eq_right h] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : Algebra m)) 0)
    refine (hasSum_sum fun S (_ : S ∈ Finset.univ) => hd S).congr_fun (fun r => ?_)
    exact vacuumPlanarSpatial_outerSubstitution_positive V p g (Y r)
  let sectionOccurrenceOrder : LinearOrder (Fin 2 × V) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hl := vacuumPlanarSpatial_liftPositiveSupport occ k Lh hOne
  have hdec : (fun a b : FieldOccurrence => LinearOrder.toDecidableEq a b) =
      (fun a b : FieldOccurrence => instDecidableEqProd a b) :=
    funext fun a => funext fun b => Subsingleton.elim _ _
  rw [hdec] at hl
  have hEq : (∑ S : Finset (Fin 2 × V), if S.Nonempty then k (S.image occ) • f S else 0) =
      vacuumPlanarSpatial_zeroJetPolynomial V p g k := by
    refine hl.trans ?_
    apply Finset.sum_congr rfl
    intro degree _
    by_cases hd : 2 ≤ degree
    · simp only [ite_eq_left hd, Lh, occ]
      exact congrArg ((degree.factorial : ℂ)⁻¹ • ·)
        (vacuumPlanarSpatial_outerSubstitution_order V p g k hd)
    · simp only [ite_eq_right hd]
  exact hEq ▸ hs

/-- The projected outer logarithmic orders at the empty source subword,
with the onsite insertion once, sum to the finite ordered exterior
polynomial of the compensated raw window. The finite projection acts on
emitted jet occurrences. The pattern window only restricts the children. -/
theorem vacuumPlanarSpatial_outerEmpty_hasSum_polynomial_of_outputBounds
    [LinearOrder FieldOccurrence] {I : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (heven : ∀ q, K.externalKernel z (-q) = K.externalKernel z q)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (e : Fin 2 → CoefficientRgEdge) (sites : ℕ ≃ HexCoord)
    (W : Finset HexVertex) {n d m : ℕ} (loc : HexVertex → Fin n) (s : Fin n → Pt)
    (hsite : ∀ x ∈ W, s (loc x) = torusFirstStepModeCoordinates x.1)
    (V : Finset Pt) (g : JetLeg × V → GeneratorSpace m)
    (hV : ∀ x : Fin 2 × V,
      vacuumPlanarSpatial_originalOccurrence V x ∈ firstTreeWindowSupport sites d)
    (P : PhysicalDispersionSetup) (p : Fin 2 → ℝ × ℝ)
    (a c : {x : ℝ // 0 < x}) (U : ℝ≥0∞) (hU : U ≠ ⊤)
    (hbound : ∀ f (root : Fin (2*f)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q L M K z 1 c.val
            (firstTreeWindowSite sites f) i) (firstTreeWindowOutput sites f) a.val root) ≤ U) :
    let site (j : Fin d) := -firstTreeWindowSite sites d j
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v => K.covariance.kernel z (s u - s v)
    let B (u : Fin n) (j : Fin d) := (Real.sqrt C.scale : ℂ) * K.externalKernel z (s u - site j)
    let A (u : Fin n) (j : Fin d) := (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel z (site j - s u)
    let F := firstStepGaussianLinearGeneratorMap B A
    let E := (externalCovarianceFunctional fast).comp
      (ExteriorAlgebra.map (LinearMap.id.prod (LinearMap.id.comp F))).toLinearMap
    let X := ∑ x ∈ vacuumPlanarWindowInputs W,
      vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ K.weights e 0) x
    let Y (r : ℕ) := ExteriorAlgebra.map (initialEndpoint_windowGeneratorMap sites d)
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X) (r+1))
    let b := initialEndpoint_exteriorBasis (X := FieldOccurrence)
    let W' := W.image firstTreePatchVertexEquiv
    let k (S : Finset FieldOccurrence) := vacuumPlanarOuterOrdinaryWindow Q K L M sites z S W'
    let J := (JetKernel.localize p P.s0.val (coefficientRgCompensatingJet P.y)).value
    let onsite := ∑ j : Fin 2 × Option (Fin 2), ∑ x : V,
      lastMode_compensatingJetCoefficient P j.1 j.2 • ExteriorAlgebra.ιMulti ℂ 2
        (fun i => g (jetQuadraticWord j.1 (j.2.elim JetMultiIndex.zero JetMultiIndex.unit) i,x))
    HasSum (fun r => ExteriorAlgebra.map (vacuumPlanarSpatial_outerSubstitution V p g)
        (Y r - b.coord ∅ (Y r) • b ∅) + if r = 0 then onsite else 0)
      (vacuumPlanarSpatial_zeroJetPolynomial V p g k +
        ((2 : ℕ).factorial : ℂ)⁻¹ • (∑ α : Fin 2 → JetLeg, ∑ x : Fin 2 → V,
          J 2 α (fun i => (x i).val) • ExteriorAlgebra.ιMulti ℂ 2 (fun i => g (α i,x i)))) := by
  classical
  intro site fast B A F E X Y b W' k J onsite
  let occ := vacuumPlanarSpatial_originalOccurrence V
  have hcoord (S : Finset (Fin 2 × V)) (hne : S.Nonempty) :
      HasSum (fun r => b.coord (S.image occ) (Y r)) (k (S.image occ)) := by
    have hsub : S.image occ ⊆ firstTreeWindowSupport sites d := by
      intro x hx
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
      exact hV u
    exact vacuumPlanarSpatial_outerEmpty_hasSum_coord_of_outputBounds Q K z heven L M e sites
      W loc s hsite (S.image occ) hsub (hne.image occ) a c U hU hbound
  have hOne (x : Fin 2 × V) : k {occ x} = 0 := by
    apply vacuumPlanarSpatial_ordinaryWindow_singleton Q K z L M sites W' (occ x) _ a c U hU hbound
    have hx := firstTreeWindowSupport_physical sites d {occ x}
      (Finset.singleton_subset_iff.mpr (hV x))
    exact hx _ (Finset.mem_singleton_self _)
  rw [show ((2 : ℕ).factorial : ℂ)⁻¹ • (∑ α : Fin 2 → JetLeg, ∑ x : Fin 2 → V,
      J 2 α (fun i => (x i).val) • ExteriorAlgebra.ιMulti ℂ 2 (fun i => g (α i,x i))) =
      onsite from vacuumPlanarSpatial_compensatingJet_polynomial P p V g]
  exact (vacuumPlanarSpatial_outerHasSum_of_coordinates V p g Y k hOne hcoord).add
    (hasSum_ite_eq (0 : ℕ) onsite)

end TiltedIsing.Impl.RG.Packet3

