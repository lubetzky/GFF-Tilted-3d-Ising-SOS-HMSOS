-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterOrder
import TiltedIsing.Impl.RG.TorusFirstTreesPlanarIndexComparison
import Mathlib.Tactic

/-! # The original ordinary endpoint carrier at each outer order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Weak51
open scoped FirstSourceGaussianBanach

/-- At zero source, the fixed-order connected coefficient of the site
polynomial uses exactly the ordinary summands with original
support in the window. The two split labels survive and free-source
vertices give zero. The finite spatial projection is common to both
expressions. -/
theorem vacuumPlanarSpatial_outerOrder_empty_eq_canonical
    {I : Type*} {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData I C) (z : I)
    (heven : ∀ q, K.externalKernel z (-q) = K.externalKernel z q)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (e : Fin 2 → CoefficientRgEdge)
    (W : Finset HexVertex) {n d m : ℕ} (loc : HexVertex → Fin n) (s : Fin n → Pt)
    (hsite : ∀ x ∈ W, s (loc x) = torusFirstStepModeCoordinates x.1)
    (site : Fin d → Pt) (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace m) (r : ℕ) :
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v => K.covariance.kernel z (s u - s v)
    let B (u : Fin n) (j : Fin d) := (Real.sqrt C.scale : ℂ) * K.externalKernel z (s u - site j)
    let A (u : Fin n) (j : Fin d) := (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel z (site j - s u)
    let F := firstStepGaussianLinearGeneratorMap B A
    let E := (externalCovarianceFunctional fast).comp
      (ExteriorAlgebra.map (LinearMap.id.prod (P.comp F))).toLinearMap
    let X := ∑ a ∈ vacuumPlanarWindowInputs W,
      vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ K.weights e 0) a
    let fits (p : FirstTreeCanonicalInput) :=
      firstTreePatchSupport (firstTreeCanonicalInputData L M p).2.2 ⊆ W.image firstTreePatchVertexEquiv
    firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X) (r+1) =
      ∑' a : Fin (r+1) → {p : FirstTreeCanonicalInput // fits p},
        ExteriorAlgebra.map P (firstStepFamilyCanonicalSourceSeriesTerm Q L M K z 1 1
          (fun j => -site j) ⟨r, fun v => (a v).val⟩) := by
  classical
  intro fast B A F E X fits
  let S := ↥(vacuumPlanarWindowInputs W) × Bool
  let C' := {p : FirstTreeCanonicalInput // fits p}
  let q (a : S) := a.1.val.combined a.2
  let c (a : S) := vacuumPlanarSpatialSplitSourceAmplitude Q K.weights e 0 a.1.val a.2
  let row (a : Fin (r+1) → S) := (((r+1).factorial : ℂ)⁻¹) •
    ExteriorAlgebra.map P (movingFirstSourceCombinedCumulant L M K z 1
      (fun j => -site j) (q ∘ a) (c ∘ a))
  have hs (p : FirstTreeCanonicalInput) :
      fits p ↔ rgPlanarPatternSupportFinset p.1 ⊆ W := by
    unfold fits
    rw [firstTreeCanonicalInputData_support]
    constructor
    · intro h x hx
      obtain ⟨y,hy,he⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem _ hx))
      exact firstTreePatchVertexEquiv.injective he ▸ hy
    · exact Finset.image_subset_image
  let ins (p : C') : S :=
    (⟨.inl p.val.1, (mem_vacuumPlanarWindowInputs W _).mpr ((hs p.val).mp p.property)⟩, p.val.2)
  have hi : Function.Injective ins := by
    intro p p' h
    apply Subtype.ext
    have htag := congrArg (fun a : S => a.2) h
    exact Prod.ext (Sum.inl.inj (congrArg (fun a : S => a.1.val) h)) htag
  letI canonicalWindowFinite : Finite C' := Finite.of_injective ins hi
  letI canonicalWindowFintype : Fintype C' := Fintype.ofFinite C'
  let insTuple (a : Fin (r+1) → C') : Fin (r+1) → S := ins ∘ a
  have hiTuple : Function.Injective insTuple := fun a b h =>
    funext fun v => hi (congrFun h v)
  have hfree (a : S) (ha : a ∉ Set.range ins) : c a = 0 := by
    rcases a with ⟨⟨q,hq⟩,tag⟩
    cases q with
    | inl p =>
      have hp : fits (p,tag) := (hs _).mpr ((mem_vacuumPlanarWindowInputs W _).mp hq)
      exact (ha ⟨⟨(p,tag),hp⟩,rfl⟩).elim
    | inr edge =>
      cases tag <;> simp [c, vacuumPlanarSpatialSplitSourceAmplitude]
  have hzero (a : Fin (r+1) → S)
      (ha : a ∉ (Finset.univ : Finset (Fin (r+1) → C')).image insTuple) : row a = 0 := by
    have hmiss : ∃ v, a v ∉ Set.range ins := by
      by_contra! h
      choose b hb using h
      exact ha (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, funext hb⟩)
    obtain ⟨v,hv⟩ := hmiss
    have hprod : ∏ i, (c ∘ a) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (hfree _ hv)
    unfold row
    rw [movingFirstSourceCombinedCumulant_coefficient, hprod, zero_smul, map_zero, smul_zero]
  have hterm (a : Fin (r+1) → C') :
      row (insTuple a) = ExteriorAlgebra.map P (firstStepFamilyCanonicalSourceSeriesTerm Q L M K z 1 1
        (fun j => -site j) ⟨r, fun v => (a v).val⟩) := by
    have hq : q ∘ insTuple a = fun v => Sum.inl (a v).val := rfl
    have hc : c ∘ insTuple a = fun v => firstTreeCanonicalInputCoefficient Q K.weights 1 (a v).val := by
      funext v
      simp [c, insTuple, ins, vacuumPlanarSpatialSplitSourceAmplitude]
      rfl
    unfold row firstStepFamilyCanonicalSourceSeriesTerm
    rw [hq, hc, map_smul]
    rfl
  have ho := vacuumPlanarSpatial_outerOrder_eq_movingTuples Q K z heven L M e 0
    W loc s hsite site P r
  change firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X) (r+1) =
    ∑ a, row a at ho
  rw [ho, tsum_fintype]
  symm
  simp_rw [← hterm]
  rw [← Finset.sum_image hiTuple.injOn]
  exact Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => hzero a ha)

end TiltedIsing.Impl.RG.Packet3

