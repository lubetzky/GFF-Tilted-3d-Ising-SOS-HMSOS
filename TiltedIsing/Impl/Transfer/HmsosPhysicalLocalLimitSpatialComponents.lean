-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitSpatialMarks
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitMarkedStationarity
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitJointCriterion
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitSectionFaithful
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindingsInstance
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanarKernelSequence
import TiltedIsing.Impl.RG.CanonicalPeriodicFootprint
import TiltedIsing.Impl.RG.CanonicalTranslationGeometry

/-! # Translation of footprint-selected complete HMSOS components -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Hmsos
open TiltedIsing.Impl.Sos TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

private theorem sqStarAdj_sub_shift (x y : Square) (t : Square)
    (h : SqStarAdj x y) : SqStarAdj (x - t) (y - t) := by
  rcases h with ⟨hne, hdist⟩
  refine ⟨?_, ?_⟩
  · intro he
    apply hne
    ext <;> simp [Prod.sub_def] at he ⊢ <;> omega
  · simpa [SqStarAdj, Prod.sub_def] using hdist

private theorem sqStarAdj_add_shift (x y : Square) (t : Square)
    (h : SqStarAdj x y) : SqStarAdj (x + t) (y + t) := by
  rcases h with ⟨hne, hdist⟩
  refine ⟨?_, ?_⟩
  · intro he
    apply hne
    ext <;> simp [Prod.add_def] at he ⊢ <;> omega
  · simpa [SqStarAdj, Prod.add_def] using hdist

/-- Quotient star adjacency is invariant under a simultaneous spatial relabeling. -/
private theorem quotientSqStarAdj_add_iff (Q : FiniteTransverseQuotient) (t : Square)
    (a b : TransverseQuotientSites Q) :
    quotientSqStarAdj Q (a + QuotientAddGroup.mk t)
      (b + QuotientAddGroup.mk t) ↔ quotientSqStarAdj Q a b := by
  unfold quotientSqStarAdj
  constructor
  · rintro (hab | ⟨x, y, hx, hy, hxy⟩)
    · exact Or.inl (by
        calc
          a = (a + QuotientAddGroup.mk t) - QuotientAddGroup.mk t := by abel
          _ = (b + QuotientAddGroup.mk t) - QuotientAddGroup.mk t := congrArg
            (fun z : TransverseQuotientSites Q => z - QuotientAddGroup.mk t) hab
          _ = b := by abel)
    · right
      refine ⟨x - t, y - t, ?_, ?_, sqStarAdj_sub_shift x y t hxy⟩
      · calc
          QuotientAddGroup.mk (x - t) = QuotientAddGroup.mk x - QuotientAddGroup.mk t := by simp
          _ = (a + QuotientAddGroup.mk t) - QuotientAddGroup.mk t := congrArg
            (fun z : TransverseQuotientSites Q => z - QuotientAddGroup.mk t) hx
          _ = a := by simp
      · calc
          QuotientAddGroup.mk (y - t) = QuotientAddGroup.mk y - QuotientAddGroup.mk t := by simp
          _ = (b + QuotientAddGroup.mk t) - QuotientAddGroup.mk t := congrArg
            (fun z : TransverseQuotientSites Q => z - QuotientAddGroup.mk t) hy
          _ = b := by simp
  · rintro (hab | ⟨x, y, hx, hy, hxy⟩)
    · exact Or.inl (congrArg (fun z : TransverseQuotientSites Q => z + QuotientAddGroup.mk t) hab)
    · right
      refine ⟨x + t, y + t, ?_, ?_, sqStarAdj_add_shift x y t hxy⟩
      · calc
          QuotientAddGroup.mk (x + t) = QuotientAddGroup.mk x + QuotientAddGroup.mk t := by simp
          _ = a + QuotientAddGroup.mk t := congrArg
            (fun z : TransverseQuotientSites Q => z + QuotientAddGroup.mk t) hx
      · calc
          QuotientAddGroup.mk (y + t) = QuotientAddGroup.mk y + QuotientAddGroup.mk t := by simp
          _ = b + QuotientAddGroup.mk t := congrArg
            (fun z : TransverseQuotientSites Q => z + QuotientAddGroup.mk t) hy

private theorem componentFinset_mem_iff {Q : FiniteTransverseQuotient}
    (U : Finset (TransverseQuotientSites Q))
    (c : (QuotientSupportGraphOn Q U).ConnectedComponent)
    (v : TransverseQuotientSites Q) :
    v ∈ quotientSupportComponentFinset Q U c ↔
      ∃ hv : v ∈ U, (QuotientSupportGraphOn Q U).connectedComponentMk ⟨v, hv⟩ = c := by
  classical
  simp [quotientSupportComponentFinset]

/-- Translation is a graph automorphism of the quotient support graph. -/
private def supportGraphShiftIso (Q : FiniteTransverseQuotient) (t : Square) :
    quotientSupportGraph Q ≃g quotientSupportGraph Q := by
  let e : TransverseQuotientSites Q ≃ TransverseQuotientSites Q := {
    toFun := fun v => v + QuotientAddGroup.mk t
    invFun := fun v => v - QuotientAddGroup.mk t
    left_inv := by intro v; simp
    right_inv := by intro v; simp }
  refine {
    toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_rel_iff' := ?_ }
  intro a b
  change (e a ≠ e b ∧ quotientSqStarAdj _ (e a) (e b)) ↔
    (a ≠ b ∧ quotientSqStarAdj _ a b)
  constructor
  · rintro ⟨hne, hadj⟩
    exact ⟨fun h => hne (congrArg e h),
      (quotientSqStarAdj_add_iff _ t a b).mp hadj⟩
  · rintro ⟨hne, hadj⟩
    exact ⟨fun h => hne (e.injective h),
      (quotientSqStarAdj_add_iff _ t a b).mpr hadj⟩

/-- Translating each quotient site gives an isomorphism of the induced support graphs. -/
private def supportGraphOnShiftIso (Q : FiniteTransverseQuotient) (t : Square)
    (U : Finset (TransverseQuotientSites Q)) :
    QuotientSupportGraphOn Q U ≃g
      QuotientSupportGraphOn Q (U.image (fun v => v + QuotientAddGroup.mk t)) := by
  classical
  let f : TransverseQuotientSites Q → TransverseQuotientSites Q :=
    fun v => v + QuotientAddGroup.mk t
  let U' := U.image f
  have hf_inj : Function.Injective f := by
    intro x y h
    exact add_right_cancel h
  have hbij : Set.BijOn f (U : Set _) (U' : Set _) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    · intro x hx y hy hxy
      exact hf_inj hxy
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  exact (supportGraphShiftIso Q t).induce hbij

/-- Connected-component carriers commute with a spatial translation of a finite support. -/
private theorem supportComponentFinset_shift
    (Q : FiniteTransverseQuotient) (t : Square)
    (U : Finset (TransverseQuotientSites Q))
    (c : (QuotientSupportGraphOn Q U).ConnectedComponent) :
    (quotientSupportComponentFinset Q U c).image
        (fun v => v + QuotientAddGroup.mk t) =
      quotientSupportComponentFinset Q
        (U.image (fun v => v + QuotientAddGroup.mk t))
        ((supportGraphOnShiftIso Q t U).connectedComponentEquiv c) := by
  classical
  let f : TransverseQuotientSites Q → TransverseQuotientSites Q :=
    fun v => v + QuotientAddGroup.mk t
  let U' := U.image f
  let e := supportGraphOnShiftIso Q t U
  have he (x : TransverseQuotientSites Q) (hx : x ∈ U) :
      e ⟨x, hx⟩ = ⟨f x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩ := rfl
  ext y
  rw [Finset.mem_image]
  rw [componentFinset_mem_iff U' (e.connectedComponentEquiv c) y]
  constructor
  · rintro ⟨x, hxD, hxy⟩
    have hmem := (componentFinset_mem_iff U c x).mp hxD
    have hxU : x ∈ U := hmem.choose
    have hxC : (QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hxU⟩ = c :=
      hmem.choose_spec
    have hxU' : f x ∈ U' := Finset.mem_image.mpr ⟨x, hxU, rfl⟩
    have hmap : e.connectedComponentEquiv
        ((QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hxU⟩) =
        (QuotientSupportGraphOn Q U').connectedComponentMk ⟨f x, hxU'⟩ := by
      change ((QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hxU⟩).map
          (RelIso.toRelEmbedding e).toRelHom = _
      rw [SimpleGraph.ConnectedComponent.map_mk]
      have hvert : (RelIso.toRelEmbedding e).toRelHom ⟨x, hxU⟩ =
          ⟨f x, hxU'⟩ := by
        change e ⟨x, hxU⟩ = _
        exact he x hxU
      rw [hvert]
    refine ⟨?_, ?_⟩
    · exact hxy ▸ hxU'
    · calc
        (QuotientSupportGraphOn Q U').connectedComponentMk ⟨y, hxy ▸ hxU'⟩ =
            (QuotientSupportGraphOn Q U').connectedComponentMk ⟨f x, hxU'⟩ := by
              congr 1
              exact Subtype.ext hxy.symm
        _ = e.connectedComponentEquiv c := by rw [← hmap, hxC]
  · rintro ⟨hyU, hyC⟩
    obtain ⟨x, hxU, hxy⟩ := Finset.mem_image.mp hyU
    have hxU' : f x ∈ U' := Finset.mem_image.mpr ⟨x, hxU, rfl⟩
    have hmap : e.connectedComponentEquiv
        ((QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hxU⟩) =
        (QuotientSupportGraphOn Q U').connectedComponentMk ⟨f x, hxU'⟩ := by
      change ((QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hxU⟩).map
          (RelIso.toRelEmbedding e).toRelHom = _
      rw [SimpleGraph.ConnectedComponent.map_mk]
      have hvert : (RelIso.toRelEmbedding e).toRelHom ⟨x, hxU⟩ =
          ⟨f x, hxU'⟩ := by
        change e ⟨x, hxU⟩ = _
        exact he x hxU
      rw [hvert]
    have hfy : (QuotientSupportGraphOn Q U').connectedComponentMk ⟨f x, hxU'⟩ =
        (QuotientSupportGraphOn Q U').connectedComponentMk ⟨y, hyU⟩ := by
      congr 1
      exact Subtype.ext hxy
    have hxC : (QuotientSupportGraphOn Q U).connectedComponentMk ⟨x, hxU⟩ = c := by
      apply e.connectedComponentEquiv.injective
      rw [hmap, hfy]
      exact hyC
    refine ⟨x, (componentFinset_mem_iff U c x).mpr ⟨hxU, hxC⟩, hxy⟩

/-- The full finite family of support components is equivariant under spatial translation. -/
theorem quotientSupportComponentFamily_add
    (Q : FiniteTransverseQuotient) (t : Square)
    (U : Finset (TransverseQuotientSites Q)) :
    (quotientSupportComponentFamily Q U).image
        (fun D => D.image (fun v => v + QuotientAddGroup.mk t)) =
      quotientSupportComponentFamily Q
        (U.image (fun v => v + QuotientAddGroup.mk t)) := by
  classical
  let e := supportGraphOnShiftIso Q t U
  ext D
  simp only [Finset.mem_image, quotientSupportComponentFamily, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨D₀, ⟨c, hcD⟩, hD⟩
    subst D₀
    refine ⟨e.connectedComponentEquiv c, ?_⟩
    exact (supportComponentFinset_shift Q t U c).symm.trans hD
  · rintro ⟨c', hD⟩
    refine ⟨quotientSupportComponentFinset Q U (e.connectedComponentEquiv.symm c'), ?_, ?_⟩
    · exact ⟨e.connectedComponentEquiv.symm c', rfl⟩
    · have hcomp := supportComponentFinset_shift Q t U
        (e.connectedComponentEquiv.symm c')
      calc
        _ = quotientSupportComponentFinset Q (U.image (fun v => v + QuotientAddGroup.mk t))
            (e.connectedComponentEquiv (e.connectedComponentEquiv.symm c')) := hcomp
        _ = quotientSupportComponentFinset Q (U.image (fun v => v + QuotientAddGroup.mk t)) c' := by
            simp
        _ = D := hD

private theorem reference_eq_of_sortSpin {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicFootprintReference n Θ₁ Θ₂} (h : φ.sortSpin = ψ.sortSpin) :
    φ = ψ := by
  have hs : φ.spin = ψ.spin := by
    funext c
    exact congrFun h (c.2.1,c.2.2,c.1)
  cases φ
  cases ψ
  cases hs
  rfl

private theorem projectedWindow_shift {n Θ₁ Θ₂ : ℕ+}
    (p : HexCoord) (A : Finset HexVertex) :
    ((A.image (translateHex p)).image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)).image
        (canonicalVertexTranslation n Θ₁ Θ₂ (-p)) =
      A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂) := by
  simp only [Finset.image_image]
  apply Finset.image_congr
  intro x _
  have hrot : hmsosSortHex (translateHex p x) =
      translateHex (sortingTranslation p) (hmsosSortHex x) := by
    rcases x with ⟨⟨a,b⟩,c⟩
    rcases p with ⟨u,v⟩
    simp only [hmsosSortHex, translateHex, sortingTranslation, Prod.add_def, Prod.mk.injEq,
      and_true]
    cases c <;> simp <;> constructor <;> ring
  have hn : sortingTranslation (-p) = -sortingTranslation p := by
    ext <;> simp [sortingTranslation] <;> omega
  simp only [Function.comp_apply, hmsosPlanarTriangleProjection, hrot,
    canonicalVertexTranslation_mk, canonicalVertexTranslation, hn, QuotientAddGroup.mk_neg,
    add_neg_cancel_right]

private theorem footprintMeets_shift {n Θ₁ Θ₂ : ℕ+}
    (p : HexCoord) (A : Finset HexVertex) (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    (∃ t ∈ canonicalPatternTranslation (-p) P,
      t.1 ∈ A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂) ∨
        quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 ∈
          A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) ↔
    (∃ t ∈ P,
      t.1 ∈ (A.image (translateHex p)).image (hmsosPlanarTriangleProjection n Θ₁ Θ₂) ∨
        quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 ∈
          (A.image (translateHex p)).image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) := by
  let T := canonicalVertexTranslation n Θ₁ Θ₂ (-p)
  let B := (A.image (translateHex p)).image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)
  have hT : Function.Injective T := by
    intro x y h
    apply Prod.ext
    · exact add_right_cancel (congrArg Prod.fst h)
    · change (T x).2 = (T y).2
      rw [h]
  have hmem (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
      T x ∈ A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂) ↔ x ∈ B := by
    rw [← projectedWindow_shift p A]
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
      exact hT he ▸ hy
    · exact Finset.mem_image_of_mem T
  have hend (t : PeriodicTile n Θ₁ Θ₂) :
      quotientNeighbor (diagonalLattice n Θ₁ Θ₂) (T t.1) t.2 =
        T (quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2) := by
    simp [T, quotientNeighbor, canonicalVertexTranslation, add_assoc, add_comm, add_left_comm]
  simp only [canonicalPatternTranslation, Equiv.finsetCongr_apply, Finset.map_eq_image,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_, ht, h⟩
    obtain ⟨t, hPt, rfl⟩ := Finset.mem_image.mp ht
    change T t.1 ∈ _ ∨ quotientNeighbor _ (T t.1) t.2 ∈ _ at h
    rw [hend, hmem, hmem] at h
    exact ⟨t, hPt, h⟩
  · rintro ⟨t, ht, h⟩
    refine ⟨_, Finset.mem_image.mpr ⟨t, ht, rfl⟩, ?_⟩
    change T t.1 ∈ _ ∨ quotientNeighbor _ (T t.1) t.2 ∈ _
    rwa [hend, hmem, hmem]

set_option backward.isDefEq.respectTransparency false in
/-- The actual footprint filter commutes with translation of the complete
fiber. Both incidence endpoints are moved in the quotient, so the
conclusion covers components crossing a period seam (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosObservedSupports_spatialShift_of_fields {n Θ₁ Θ₂ : ℕ+}
    (p : HexCoord) (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (τ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (A : Finset HexVertex)
    (hφ : ∀ c, ψ.sortSpin c = φ.sortSpin (c + (p.1,p.2,0)))
    (hσ : ∀ c, τ.val c = σ.val (c + (p.1,p.2,0))) :
    hmsosObservedSupports ψ τ (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) =
      (hmsosObservedSupports φ σ
        ((A.image (translateHex p)).image (hmsosPlanarTriangleProjection n Θ₁ Θ₂))).image
          (fun D => D.image (fun x => x - QuotientAddGroup.mk p)) := by
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let U := quotientFiberDefectSupportFinset Q φ.quotientHeight σ
  have hψ : ψ = periodicReferenceSortedShift φ (p.1,p.2,0) := by
    apply reference_eq_of_sortSpin
    rw [periodicReferenceSortedShift_spin]
    exact funext hφ
  have hmove (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
      periodicFootprintPattern ψ (D.image (fun x => x - QuotientAddGroup.mk p)) =
        canonicalPatternTranslation (-p) (periodicFootprintPattern φ D) := by
    have he : D.image (fun x => x - QuotientAddGroup.mk p) =
        canonicalSupportTranslation (p.1,p.2,0) D := by
      apply Finset.ext
      intro x
      rw [mem_canonicalSupportTranslation, Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa only [Prod.eta, sub_add_cancel] using hy
      · intro hx
        exact ⟨_, by simpa only [Prod.eta] using hx, add_sub_cancel_right _ _⟩
    rw [hψ, he, periodicFootprintPattern_latticeShift]
    congr 1
    ext <;> simp [diagProj]
  let C : Finset (Finset (TransverseTorus n Θ₁ Θ₂)) := quotientSupportComponentFamily Q U
  let move (D : Finset (TransverseTorus n Θ₁ Θ₂)) :=
    D.image (fun x => x - QuotientAddGroup.mk p)
  let hit (χ : PeriodicFootprintReference n Θ₁ Θ₂) (W : Finset HexVertex)
      (D : Finset (TransverseTorus n Θ₁ Θ₂)) :=
    ∃ t ∈ periodicFootprintPattern χ D,
      t.1 ∈ W.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂) ∨
        quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 ∈
          W.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)
  have hfilter (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
      hit ψ A (move D) ↔ hit φ (A.image (translateHex p)) D := by
    dsimp [hit, move]
    rw [hmove D]
    exact footprintMeets_shift p A _
  have hfamily := quotientSupportComponentFamily_add Q (-p) U
  simp only [QuotientAddGroup.mk_neg, ← sub_eq_add_neg] at hfamily
  let C' : Finset (Finset (TransverseTorus n Θ₁ Θ₂)) :=
    quotientSupportComponentFamily Q (quotientFiberDefectSupportFinset Q ψ.quotientHeight τ)
  have hc : C' = C.image move := by
    have hs := hmsosQuotientFiberDefectSupportFinset_spatialShift_of_fields p φ ψ σ τ hφ hσ
    exact (congrArg (quotientSupportComponentFamily Q) hs).trans hfamily.symm
  change C'.filter (hit ψ A) = (C.filter (hit φ (A.image (translateHex p)))).image move
  rw [hc, Finset.filter_image]
  exact congrArg (fun F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)) => F.image move)
    (Finset.filter_congr (fun D _ => hfilter D))

/-- The faithful complete observation translates with both actual spin
fields, including the wrapping branch (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosFaithfulObservation_spatialShift_of_fields {n Θ₁ Θ₂ : ℕ+}
    (p : HexCoord) (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (τ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (A : Finset HexVertex)
    (hφ : ∀ c, ψ.sortSpin c = φ.sortSpin (c + (p.1,p.2,0)))
    (hσ : ∀ c, τ.val c = σ.val (c + (p.1,p.2,0))) :
    hmsosFaithfulObservation ψ τ A = hmsosCommonMarkedSpatialShift p
      (hmsosFaithfulObservation φ σ (A.image (translateHex p))) :=
  hmsosFaithfulObservation_spatialShift_of_rawList p φ ψ σ τ A hφ
    (hmsosDefectListRepresentative_spatialShift_of_supports p φ ψ σ τ _ _ hφ hσ
      (hmsosObservedSupports_spatialShift_of_fields p φ ψ σ τ A hφ hσ))

private theorem orbitObservation_mk {n Θ₁ Θ₂ : ℕ+}
    (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) (A : Finset HexVertex) :
    hmsosFaithfulObservationSystem n Θ₁ Θ₂ (Quotient.mk _ H) A =
      hmsosFaithfulObservation (physicalHmsosReferenceOfHeight H)
        (physicalHmsosReferenceFiber_toQuotient (physicalHmsosReferenceOfHeight H)
          ⟨H,rfl⟩).val A := by
  let q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ := Quotient.mk _ H
  obtain ⟨k, hk⟩ := Quotient.exact (Quotient.out_eq q)
  change H.val = physicalHmsosTranslate (k,k,k) q.out.val at hk
  have hclass : q.out.val ∈ physicalHmsosHeights n Θ₁ Θ₂ :=
    physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂ ▸ q.out.property
  have hr : rootingT1Config H.val =
      physicalHmsosCubeTranslate (k,k,k) (rootingT1Config q.out.val) := by
    rw [hk]
    exact ((physicalHmsos_class_identification n Θ₁ Θ₂ q.out.val).2 _ hclass).2
  have e := hmsosPhysicalReference_commonShift q.out H k hr
  have hf := hmsosPhysicalFiber_commonShift q.out H k hk hr
  have hcast {φ ψ : PeriodicFootprintReference n Θ₁ Θ₂} (he : φ = ψ)
      (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight) :
      hmsosFaithfulObservation φ σ A = hmsosFaithfulObservation ψ (he ▸ σ) A := by
    cases he
    rfl
  change hmsosFaithfulObservation (physicalHmsosReferenceOfHeight q.out) _ A = _
  rw [hcast e, hf, hmsosFaithfulObservation_commonShift]
  rfl

/-- The complete faithful marks intertwine physical translation on every
periodic Gibbs atom. The representatives are compared by a common diagonal
translation after the spatial translation (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosFaithfulObservationSystem_translate {n Θ₁ Θ₂ : ℕ+}
    (z : HexCoord) (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) :
    hmsosFaithfulObservationSystem n Θ₁ Θ₂ (physicalDiagonalTranslate (-z.1,-z.2,0) q) =
      (hmsosCommonDiagonalTranslate z
        (physicalPalmDiagonalObservation (hmsosFaithfulObservationSystem n Θ₁ Θ₂) q)).2 := by
  let p : HexCoord := (z.2-z.1,-z.1)
  let v : Cube := (0,-p.1,-p.2)
  let H := q.out
  let K : PhysicalHmsosHeightClass n Θ₁ Θ₂ :=
    ⟨physicalHmsosTranslate v H.val, physicalHmsosTranslate_mem n Θ₁ Θ₂ H.val H.property v⟩
  have he : (Quotient.mk _ K : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) =
      physicalDiagonalTranslate (-z.1,-z.2,0) q := by
    rw [← Quotient.out_eq q]
    apply Quotient.sound
    refine ⟨-z.1, ?_⟩
    change physicalHmsosTranslate (-z.1,-z.2,0) H.val =
      physicalHmsosTranslate (-z.1,-z.1,-z.1) K.val
    funext x
    rcases x with ⟨x,y⟩
    simp [K, v, p, physicalHmsosTranslate, show y + z.1 - (z.1-z.2) = y+z.2 by omega]
  funext A
  rw [← he, orbitObservation_mk]
  obtain ⟨hr, hf⟩ := hmsosPhysicalFiber_spatialShift_fields p H K rfl
  change hmsosFaithfulObservation (physicalHmsosReferenceOfHeight K) _ A =
    hmsosCommonMarkedSpatialShift p
      (hmsosFaithfulObservation (physicalHmsosReferenceOfHeight H) _ (A.image (translateHex p)))
  exact hmsosFaithfulObservation_spatialShift_of_fields p _ _ _ _ A hr hf

/-- The actual complete marked diagonal Gibbs law is stationary under
the geometric action used in the limiting statement. -/
theorem hmsosFaithfulDiagonalMeasure_stationary {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (z : HexCoord) :
    (physicalPalmDiagonalMeasure β (hmsosFaithfulObservationSystem n Θ₁ Θ₂)).map
        (hmsosCommonDiagonalTranslate z) =
      physicalPalmDiagonalMeasure β (hmsosFaithfulObservationSystem n Θ₁ Θ₂) :=
  hmsosDiagonalMeasure_stationary_of_markCovariance β _ z
    (hmsosFaithfulObservationSystem_translate z)

/-- Geometric translation is continuous in the complete-list cylinder
topology. Each output coordinate reads just one input coordinate. -/
theorem hmsosCommonDiagonalTranslate_continuous (z : HexCoord) :
    Continuous (hmsosCommonDiagonalTranslate z) := by
  refine Continuous.prodMk (continuous_pi fun e => ?_) (continuous_pi fun A => ?_)
  · exact (continuous_apply _).comp continuous_fst
  · exact (continuous_of_discreteTopology :
      Continuous (hmsosCommonMarkedSpatialShift (z.2-z.1,-z.1))).comp
      ((continuous_apply _).comp continuous_snd)

/-- Stationarity of the faithful finite laws passes to their actual
winding-independent limit, §6.3.1 [`sec:hmsos-reconstruction`]. -/
theorem hmsosCommonDiagonalConverges_stationary_faithful
    {β θ₁ θ₂ : ℝ} (hβ : 0 < β) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Q : ProbabilityMeasure HmsosCommonDiagonalData)
    (hQ : HmsosCommonDiagonalConverges β θ₁ θ₂ hmsosFaithfulObservationSystem Q)
    (z : HexCoord) :
    MeasurePreserving (hmsosCommonDiagonalTranslate z)
      (Q : Measure HmsosCommonDiagonalData) Q := by
  obtain ⟨n,a,b,hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  let P (k : ℕ) := physicalPalmDiagonalLaw β hβ (hmsosFaithfulObservationSystem (n k) (a k) (b k))
  have hP : Tendsto P atTop (𝓝 Q) := (hQ.2 hβ n a b hw).1
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P Q hP
    (hmsosCommonDiagonalTranslate_continuous z)
  have hp (k : ℕ) : (P k).map (hmsosCommonDiagonalTranslate z) = P k := by
    apply Subtype.ext
    change (physicalPalmDiagonalMeasure β _).map _ = physicalPalmDiagonalMeasure β _
    exact hmsosFaithfulDiagonalMeasure_stationary β z
  simp only [hp] at ht
  have he := tendsto_nhds_unique ht hP
  refine ⟨hmsosCommonDiagonalTranslate_measurable z, ?_⟩
  rw [← ProbabilityMeasure.toMeasure_map, he]

end
end TiltedIsing.Impl.Transfer
end
