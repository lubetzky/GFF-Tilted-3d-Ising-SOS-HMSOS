-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterSource
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterOrder
import TiltedIsing.Impl.RG.TorusFirstTreesPlanarIndexComparison
import Mathlib.Tactic

/-! # The finite marked outer order in the original tuple index -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Weak51
open scoped FirstSourceGaussianBanach

private def vacuumPlanarSpatial_outerTag : FirstSourceCombinedInput → Bool
  | .inl p => p.2
  | .inr _ => false

private theorem vacuumPlanarSpatial_outerTag_inverse (q : FirstSourceCombinedInput) :
    (vacuumPlanarOriginalOuterInput q).combined (vacuumPlanarSpatial_outerTag q) = q := by
  cases q with
  | inl p => cases p; rfl
  | inr e =>
    change Sum.inr (e.1, edgeOrientation (blackVertex e.1)
      (whiteVertex (honeycombNeighborCoord e.1 e.2))) = Sum.inr e
    rw [edgeOrientation_blackNeighbor]

/-- The original supported child labels form a finite set on a finite
pattern window, with the original thin and fat labels present. -/
theorem vacuumPlanarSpatial_outerSupported_finite
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (W : Finset HexVertex) :
    Finite {a : FirstSourceCombinedInput //
      firstTreePatchSupport (firstSourceCombinedData L M a).2.2 ⊆
        W.image firstTreePatchVertexEquiv} := by
  classical
  let S := ↥(vacuumPlanarWindowInputs W) × Bool
  let f (a : {a : FirstSourceCombinedInput //
      firstTreePatchSupport (firstSourceCombinedData L M a).2.2 ⊆
        W.image firstTreePatchVertexEquiv}) : S :=
    (⟨vacuumPlanarOriginalOuterInput a.val, (mem_vacuumPlanarWindowInputs W _).mpr
      ((vacuumPlanarOuterPatch_fits_iff L M a.val W).mp a.property)⟩,
      vacuumPlanarSpatial_outerTag a.val)
  apply Finite.of_injective f
  intro a b h
  apply Subtype.ext
  have he := congrArg (fun a : S => a.1.val.combined a.2) h
  change (vacuumPlanarOriginalOuterInput a.val).combined (vacuumPlanarSpatial_outerTag a.val) =
    (vacuumPlanarOriginalOuterInput b.val).combined (vacuumPlanarSpatial_outerTag b.val) at he
  simpa only [vacuumPlanarSpatial_outerTag_inverse] using he

/-- The finite outer order with two labelled amplitude slots is an exact
sum of the moving source polynomials on the original supported tuples.
A free vertex has one label and the extra Boolean copy has coefficient zero. -/
theorem vacuumPlanarSpatial_outerOrder_eq_markedWindow
    {I : Type*} {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (heven : ∀ q, K.externalKernel z (-q) = K.externalKernel z q)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (e : Fin 2 → CoefficientRgEdge) (t : Fin 2 → ℂ)
    (W : Finset HexVertex) {n d m : ℕ} (loc : HexVertex → Fin n) (s : Fin n → Pt)
    (hsite : ∀ x ∈ W, s (loc x) = torusFirstStepModeCoordinates x.1)
    (site : Fin d → Pt) (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace m) (r : ℕ) :
    let J := Finset.univ.image e
    let A (j : J) := ∑ i, if e i = j.val then t i else 0
    let fits (q : FirstSourceCombinedInput) :=
      firstTreePatchSupport (firstSourceCombinedData L M q).2.2 ⊆ W.image firstTreePatchVertexEquiv
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v => K.covariance.kernel z (s u - s v)
    let B (u : Fin n) (j : Fin d) :=
      (Real.sqrt C.scale : ℂ) * K.externalKernel z (s u - site j)
    let W' (u : Fin n) (j : Fin d) :=
      (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel z (site j - s u)
    let F := firstStepGaussianLinearGeneratorMap B W'
    let E := (externalCovarianceFunctional fast).comp
      (ExteriorAlgebra.map (LinearMap.id.prod (P.comp F))).toLinearMap
    let X := ∑ q ∈ vacuumPlanarWindowInputs W,
      vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ K.weights e t) q
    firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X) (r+1) =
      ∑' a : Fin (r+1) → FirstSourceCombinedInput,
        if ∀ v, fits (a v) then ExteriorAlgebra.map P
          (movingFirstSourceSeriesTerm Q L M K z J A (fun j => -site j) ⟨r,a⟩) else 0 := by
  classical
  intro J A fits fast B W' F E X
  let S := ↥(vacuumPlanarWindowInputs W) × Bool
  let q (a : S) := a.1.val.combined a.2
  let c (a : S) := vacuumPlanarSpatialSplitSourceAmplitude Q K.weights e t a.1.val a.2
  let row (a : Fin (r+1) → S) :=
    (((r+1).factorial : ℂ)⁻¹) • ExteriorAlgebra.map P
      (movingFirstSourceCombinedCumulant L M K z 1 (fun j => -site j) (q ∘ a) (c ∘ a))
  let supported := {a : FirstSourceCombinedInput // fits a}
  let ins (a : supported) : S :=
    (⟨vacuumPlanarOriginalOuterInput a.val, (mem_vacuumPlanarWindowInputs W _).mpr
      ((vacuumPlanarOuterPatch_fits_iff L M a.val W).mp a.property)⟩, vacuumPlanarSpatial_outerTag a.val)
  have hq (a : supported) : q (ins a) = a.val := vacuumPlanarSpatial_outerTag_inverse a.val
  have hi : Function.Injective ins := fun a b h => Subtype.ext
    ((hq a).symm.trans ((congrArg q h).trans (hq b)))
  letI supportedFinite : Finite supported := Finite.of_injective ins hi
  letI supportedFintype : Fintype supported := Fintype.ofFinite supported
  let insTuple (a : Fin (r+1) → supported) : Fin (r+1) → S := ins ∘ a
  have hiTuple : Function.Injective insTuple := fun a b h =>
    funext fun v => hi (congrFun h v)
  have hbad (a : S) (ha : a ∉ Set.range ins) : c a = 0 := by
    have hf : fits (q a) := (vacuumPlanarOuterPatch_fits_iff L M (q a) W).mpr (by
      change (vacuumPlanarOriginalOuterInput (a.1.val.combined a.2)).support ⊆ W
      rw [vacuumPlanar_original_combined]
      exact (mem_vacuumPlanarWindowInputs W _).mp a.1.property)
    have hs : (ins ⟨q a,hf⟩).1 = a.1 := Subtype.ext
      (vacuumPlanar_original_combined a.1.val a.2)
    have ht : (ins ⟨q a,hf⟩).2 ≠ a.2 := fun h => ha ⟨⟨q a,hf⟩, Prod.ext hs h⟩
    rcases a with ⟨⟨p,hp⟩,b⟩
    cases p with
    | inl p => exact (ht rfl).elim
    | inr p =>
      cases b
      · exact (ht rfl).elim
      · rfl
  have hzero (a : Fin (r+1) → S)
      (ha : a ∉ Finset.univ.image insTuple) : row a = 0 := by
    have hmiss : ∃ v, a v ∉ Set.range ins := by
      by_contra! h
      choose b hb using h
      exact ha (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, funext hb⟩)
    obtain ⟨v,hv⟩ := hmiss
    have hprod : ∏ i, (c ∘ a) i = 0 := Finset.prod_eq_zero (Finset.mem_univ v) (hbad _ hv)
    unfold row
    rw [movingFirstSourceCombinedCumulant_coefficient, hprod, zero_smul, map_zero, smul_zero]
  have hterm (a : Fin (r+1) → supported) :
      row (insTuple a) = ExteriorAlgebra.map P
        (movingFirstSourceSeriesTerm Q L M K z J A (fun j => -site j) ⟨r,fun v => (a v).val⟩) := by
    have hc (u : supported) : c (ins u) = movingFirstSourceCoefficient Q K.weights J A u.val := by
      have heq := vacuumPlanarSpatial_splitSourceAmplitude_eq_moving Q K.weights e t
        (vacuumPlanarOriginalOuterInput u.val) (vacuumPlanarSpatial_outerTag u.val)
      change vacuumPlanarSpatialSplitSourceAmplitude Q K.weights e t
        (vacuumPlanarOriginalOuterInput u.val) (vacuumPlanarSpatial_outerTag u.val) = _
      rw [heq, vacuumPlanarSpatial_outerTag_inverse]
      cases u.val <;> rfl
    have hq' : q ∘ insTuple a = fun v => (a v).val := funext fun v => hq (a v)
    have hc' : c ∘ insTuple a = fun v => movingFirstSourceCoefficient Q K.weights J A (a v).val :=
      funext fun v => hc (a v)
    unfold row movingFirstSourceSeriesTerm
    rw [hq', hc', map_smul]
    rfl
  have ho := vacuumPlanarSpatial_outerOrder_eq_movingTuples Q K z heven L M e t
    W loc s hsite site P r
  change firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X) (r+1) = ∑ a, row a at ho
  rw [ho, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image insTuple))
    (fun a _ ha => hzero a ha), Finset.sum_image hiTuple.injOn]
  simp only [hterm]
  let allowed := {a : Fin (r+1) → FirstSourceCombinedInput // ∀ v, fits (a v)}
  let reindex : (Fin (r+1) → supported) ≃ allowed :=
    ⟨fun a => ⟨fun v => (a v).val,fun v => (a v).property⟩,
      fun a v => ⟨a.val v,a.property v⟩, fun _ => rfl, fun _ => rfl⟩
  let f (a : Fin (r+1) → FirstSourceCombinedInput) :=
    ExteriorAlgebra.map P (movingFirstSourceSeriesTerm Q L M K z J A (fun j => -site j) ⟨r,a⟩)
  calc
    _ = ∑' a : allowed, f a.val := by rw [← reindex.tsum_eq, tsum_fintype]; rfl
    _ = _ := by
      let allowedSet : Set (Fin (r+1) → FirstSourceCombinedInput) := {a | ∀ v, fits (a v)}
      have ha : (∑' a : allowed, f a.val) = ∑' a, allowedSet.indicator f a :=
        tsum_subtype allowedSet f
      rw [ha]
      apply tsum_congr
      intro a
      by_cases h : ∀ v, fits (a v)
      · rw [Set.indicator_of_mem (show a ∈ allowedSet from h), ite_eq_left h]
      · rw [Set.indicator_of_notMem (show a ∉ allowedSet from h), ite_eq_right h]

end TiltedIsing.Impl.RG.Packet3

