-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRealizationGlue
import TiltedIsing.Impl.Lozenge.GeometryPeriodicBudgetFootprint
import TiltedIsing.Impl.Interface.AxisNeighborhoodPaths

/-! # Compatible subwindow selection of whole HMSOS marks

§6.3.1 [`sec:hmsos-reconstruction`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. An embedded list in a smaller
window selects the very same full support and changed cubes as the
larger window, whenever both lists use the planar branch.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Hmsos
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

private theorem project_footprint (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (E : Finset Square) (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hE : ∀ x ∈ E, (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂) ∈ D)
    (q : HexVertex × HexVertex) (hq : q ∈ footprintStackPattern ψ.sortSpin E) :
    ∃ t ∈ periodicFootprintPattern ψ D,
      t.1 = hmsosPlanarTriangleProjection n Θ₁ Θ₂ q.1 ∧
      quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 =
        hmsosPlanarTriangleProjection n Θ₁ Θ₂ q.2 := by
  have hq' : q ∈ footprintTileSet ψ.sortSpin (nbhd2 (E : Set Square)) := by
    rw [← footprintStackPattern_coe _ ψ.sortSpin_graph E]
    exact hq
  clear hq
  obtain ⟨q, hq, rfl⟩ := hq'
  let p := ψ.sortFace q
  have hn := nbhd2_mono_of_subset (D := (E : Set Square))
    (E := quotientSupportLift (periodicFootprintQuotient n Θ₁ Θ₂)
      (D : Set (TransverseTorus n Θ₁ Θ₂))) (fun x hx => hE x hx)
  have hp : p ∈ periodicFootprintFaces ψ D := by
    apply ψ.sortFace_mem_periodicFootprint D q
    rcases q with ⟨⟨c,i⟩, hc⟩
    fin_cases i
    · exact ⟨hn hq.1, hn hq.2⟩
    · exact ⟨hn hq.1, hn hq.2⟩
    · exact hn hq
  refine ⟨projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge ψ.spin p), ?_, ?_⟩
  · rw [← Finset.mem_coe, periodicFootprintPattern_coe]
    exact ⟨p, hp, rfl⟩
  · have he := surfaceFace_project_endpoints n Θ₁ Θ₂ ψ.spin p
    have hs :
        (hmsosSortHex (surfacePlaquetteEdge _ q).1, hmsosSortHex (surfacePlaquetteEdge _ q).2) =
          surfacePlaquetteEdge ψ.spin p := by
      rcases q with ⟨⟨c,i⟩,hc⟩
      have hs := hmsosSortHex_plaquetteEdge c i
      fin_cases i <;> exact hs
    exact ⟨he.1.trans (congrArg (fun e => quotientHex _ e.1) hs.symm),
      he.2.trans (congrArg (fun e => quotientHex _ e.2) hs.symm)⟩

/-- Restrict a large embedded sheet by the planar footprint test. This
gives exactly the complete marks of the smaller embedded observation. -/
theorem hmsosEmbeddedPeriodicList_subwindow
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (A B : Finset HexVertex) (hBA : B ⊆ A) (S T : Finset Square)
    (hS : HmsosObservationSheet ψ σ A S) (hT : HmsosObservationSheet ψ σ B T) :
    (hmsosEmbeddedPeriodicList ψ σ (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S).filter
        (fun d => ∃ v ∈ B, ∃ q ∈ footprintStackPattern ψ.sortSpin d.1, v = q.1 ∨ v = q.2) =
      hmsosEmbeddedPeriodicList ψ σ (B.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) T := by
  let π := hmsosPlanarTriangleProjection n Θ₁ Θ₂
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let C := quotientSupportComponentFamily Q (quotientFiberDefectSupportFinset Q ψ.quotientHeight σ)
  let selected (W : Finset HexVertex) (D : Finset (TransverseTorus n Θ₁ Θ₂)) :=
    D ∈ C ∧ ∃ t ∈ periodicFootprintPattern ψ D,
      t.1 ∈ W.image π ∨ quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 ∈ W.image π
  have mono (D) (hd : selected B D) : selected A D := by
    obtain ⟨hD, t, ht, hv⟩ := hd
    exact ⟨hD, t, ht, hv.imp (fun h => Finset.image_subset_image hBA h) (fun h => Finset.image_subset_image hBA h)⟩
  have datum (W D) (hd : selected W D) :
      (⟨D, hmsosIsolatedSpinChange ψ σ D⟩ : HmsosLocalDefectDatum n Θ₁ Θ₂) ∈
        hmsosDefectListRepresentative ψ (W.image π) σ :=
    Finset.mem_image.mpr ⟨D, Finset.mem_filter.mpr hd, rfl⟩
  have same (D) (hd : selected B D) :
      hmsosEmbeddedPeriodicMark ψ σ D S = hmsosEmbeddedPeriodicMark ψ σ D T := by
    have hE := (hS _ (datum A D (mono D hd))).2 _ (by
      obtain ⟨h₁,h₂,h₃,h₄,v,hv,q,hq,he⟩ := (hT _ (datum B D hd)).1
      exact ⟨h₁,h₂,h₃,h₄,v,hBA hv,q,hq,he⟩)
    have he :
        (hmsosEmbeddedPeriodicMark ψ σ D S).1 = (hmsosEmbeddedPeriodicMark ψ σ D T).1 :=
      hE.symm
    apply Prod.ext he
    ext c
    simp only [hmsosEmbeddedPeriodicMark, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have mem_support (X : Finset Square) :
        squareOfCube c ∈ (hmsosEmbeddedPeriodicMark ψ σ D X).1 ↔
          squareOfCube c ∈ X ∧ (QuotientAddGroup.mk (squareOfCube c) :
            TransverseTorus n Θ₁ Θ₂) ∈ D := by
      unfold hmsosEmbeddedPeriodicMark
      exact Finset.mem_filter
    have hm (hc : hmsosIsolatedSpinChange ψ σ D c = true) :
        (QuotientAddGroup.mk (squareOfCube c) : TransverseTorus n Θ₁ Θ₂) ∈ D := by
      by_contra hn
      have hz := hmsosIsolatedSpinChange_eq_false_of_not_mem ψ σ D c hn
      simp [hz] at hc
    constructor <;> rintro ⟨hs,hc⟩
    · have hmem := (mem_support S).mpr ⟨hs, hm hc⟩
      rw [he] at hmem
      exact ⟨((mem_support T).mp hmem).1, hc⟩
    · have hmem := (mem_support T).mpr ⟨hs, hm hc⟩
      rw [← he] at hmem
      exact ⟨((mem_support S).mp hmem).1, hc⟩
  ext d
  constructor
  · intro hd
    obtain ⟨hm, v, hv, q, hq, he⟩ := Finset.mem_filter.mp hd
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hm
    have hA := Finset.mem_filter.mp hD
    obtain ⟨t, ht, h₁, h₂⟩ := project_footprint ψ _ D
      (fun x hx => (Finset.mem_filter.mp hx).2) q hq
    have hB : selected B D := by
      refine ⟨hA.1, t, ht, ?_⟩
      rcases he with rfl | rfl
      · exact Or.inl (h₁ ▸ Finset.mem_image_of_mem π hv)
      · exact Or.inr (h₂ ▸ Finset.mem_image_of_mem π hv)
    exact Finset.mem_image.mpr ⟨D, Finset.mem_filter.mpr hB, (same D hB).symm⟩
  · intro hd
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hd
    have hB := Finset.mem_filter.mp hD
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_image.mpr ⟨D, Finset.mem_filter.mpr (mono D hB), same D hB⟩,
      (hT _ (datum B D hB)).1.2.2.2.2⟩

private theorem component_eq_of_overlap (Q : FiniteTransverseQuotient)
    (U D E : Finset (TransverseQuotientSites Q))
    (hD : D ∈ quotientSupportComponentFamily Q U)
    (hE : E ∈ quotientSupportComponentFamily Q U)
    (x : TransverseQuotientSites Q) (hxD : x ∈ D) (hxE : x ∈ E) : D = E := by
  simp only [quotientSupportComponentFamily, Finset.mem_image, Finset.mem_univ, true_and]
    at hD hE
  obtain ⟨C, rfl⟩ := hD
  obtain ⟨J, rfl⟩ := hE
  simp only [quotientSupportComponentFinset, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hxD hxE
  obtain ⟨a, ha, hax⟩ := hxD
  obtain ⟨b, hb, hbx⟩ := hxE
  have hab : a = b := Subtype.ext (hax.trans hbx.symm)
  rw [← ha, ← hb, hab]

private theorem component_subset (Q : FiniteTransverseQuotient)
    (U D : Finset (TransverseQuotientSites Q))
    (hD : D ∈ quotientSupportComponentFamily Q U) : D ⊆ U := by
  simp only [quotientSupportComponentFamily, Finset.mem_image, Finset.mem_univ, true_and] at hD
  obtain ⟨C, rfl⟩ := hD
  intro x hx
  simp only [quotientSupportComponentFinset, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hx
  obtain ⟨a, _, ha⟩ := hx
  exact ha ▸ a.property

/-- A simultaneous planar realization for the subwindows of an embedded
periodic observation. The family consists exactly of the whole marks of
the largest window. -/
theorem hmsosEmbeddedPeriodicList_realizes_subwindows
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (hmono : HMSOSLocalMonotonicity σ.val)
    (A : Finset HexVertex) (D : HmsosCommonDecoration)
    (hfaith : ∀ B ⊆ A, HmsosCommonObservationFaithful ψ σ B (D B))
    (hplanar : ∀ B ⊆ A, ∃ L, D B = .inl L) :
    ∃ τ : HmsosPlanarDefectConfiguration (hmsosPeriodicPlanarReference ψ),
      (∀ B ⊆ A, D B = hmsosCommonPlanarObservation _ τ B) ∧
      τ.present = (hmsosPlanarDefectList _ τ A : Set HmsosPlanarDefectMark) := by
  let φ := hmsosPeriodicPlanarReference ψ
  let π := hmsosPlanarTriangleProjection n Θ₁ Θ₂
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let U := quotientFiberDefectSupportFinset Q ψ.quotientHeight σ
  obtain ⟨L, hL⟩ := hplanar A (Finset.Subset.refl A)
  have hA := hfaith A (Finset.Subset.refl A)
  rw [hL] at hA
  obtain ⟨S, hS, _⟩ := hA
  let F := hmsosEmbeddedPeriodicList ψ σ (A.image π) S
  have spec (d : HmsosPlanarDefectMark) (hd : d ∈ F) :
      ∃ E : Finset (TransverseTorus n Θ₁ Θ₂),
        E ∈ quotientSupportComponentFamily Q U ∧
        d = hmsosEmbeddedPeriodicMark ψ σ E S ∧ HmsosEmbeddedSupport ψ A E d.1 := by
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hd
    have hm : (⟨E, hmsosIsolatedSpinChange ψ σ E⟩ : HmsosLocalDefectDatum n Θ₁ Θ₂) ∈
        hmsosDefectListRepresentative ψ (A.image π) σ := Finset.mem_image.mpr ⟨E,hE,rfl⟩
    exact ⟨E, (Finset.mem_filter.mp hE).1, rfl, (hS _ hm).1⟩
  let τ : HmsosPlanarDefectConfiguration φ :=
    { present := (F : Set HmsosPlanarDefectMark)
      admissible := by
        intro d hd
        obtain ⟨E, hE, rfl, hE'⟩ := spec d hd
        exact hmsosEmbeddedPeriodicMark_admissible ψ σ hmono E hE A S hE'
      separated := by
        intro d hd e he hne
        rintro ⟨x,hx,y,hy,hxy⟩
        obtain ⟨E, hE, rfl, _⟩ := spec d hd
        obtain ⟨G, hG, rfl, _⟩ := spec e he
        have hxE : (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂) ∈ E :=
          (Finset.mem_filter.mp hx).2
        have hyG : (QuotientAddGroup.mk y : TransverseTorus n Θ₁ Θ₂) ∈ G :=
          (Finset.mem_filter.mp hy).2
        have hyU : (QuotientAddGroup.mk y : TransverseTorus n Θ₁ Θ₂) ∈ U :=
          component_subset Q U G hG hyG
        have ha : quotientSqStarAdj Q (QuotientAddGroup.mk x) (QuotientAddGroup.mk y) :=
          hxy.imp (congrArg QuotientAddGroup.mk) (fun h => ⟨x,y,rfl,rfl,h⟩)
        have hyE := hmsosQuotientComponent_neighbor_mem Q U E hE _ _ hxE hyU ha
        exact hne (congrArg (fun C => hmsosEmbeddedPeriodicMark ψ σ C S)
          (component_eq_of_overlap Q U E G hE hG _ hyE hyG)) }
  refine ⟨τ, ?_, ?_⟩
  · intro B hBA
    obtain ⟨LB,hLB⟩ := hplanar B hBA
    have hfb := hfaith B hBA
    rw [hLB] at hfb
    obtain ⟨T,hT,rfl⟩ := hfb
    have hlist : hmsosPlanarDefectList φ τ B =
        hmsosEmbeddedPeriodicList ψ σ (B.image π) T := by
      rw [← hmsosEmbeddedPeriodicList_subwindow ψ σ A B hBA S T hS hT]
      ext d
      rw [mem_hmsosPlanarDefectList, Finset.mem_filter]
      rfl
    rw [hLB]
    exact congrArg (fun x => Sum.inl (Quotient.mk hmsosPlanarCommonListSetoid x)) hlist.symm
  · ext d
    change d ∈ F ↔ d ∈ hmsosPlanarDefectList φ τ A
    rw [mem_hmsosPlanarDefectList]
    exact ⟨fun hd => ⟨hd, (spec d hd).choose_spec.2.2.2.2.2.2⟩, And.left⟩

end
end TiltedIsing.Impl.Transfer
end
