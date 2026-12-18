-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitDiagonalAction
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanarKernelSequence
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitObservationShift
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitFaithfulObservation
import TiltedIsing.Impl.Lozenge.GeometryLatticeFootprintPattern
public import TiltedIsing.Impl.Transfer.PhysicalHmsosQuotientFibers

/-! # Arbitrary spatial translation of complete HMSOS marks -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

private theorem mem_shiftedColumns {n Θ₁ Θ₂ : ℕ+}
    (p : HexCoord) (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (x : TransverseTorus n Θ₁ Θ₂) :
    x ∈ D.image (fun y => y - QuotientAddGroup.mk p) ↔
      x + QuotientAddGroup.mk p ∈ D := by
  constructor
  · rintro h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    simpa only [sub_add_cancel] using hy
  · intro h
    exact Finset.mem_image.mpr ⟨_, h, add_sub_cancel_right _ _⟩

/-- The raw relative spin changes of an entire periodic component
commute with arbitrary transverse translation. The full cube function
is compared, so the result also applies at a wrapping seam. -/
theorem hmsosIsolatedSpinChange_spatialShift_of_fields {n Θ₁ Θ₂ : ℕ+}
    (p : HexCoord) (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (τ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hφ : ∀ c, ψ.sortSpin c = φ.sortSpin (c + (p.1,p.2,0)))
    (hσ : ∀ c, τ.val c = σ.val (c + (p.1,p.2,0))) :
    hmsosIsolatedSpinChange ψ τ (D.image (fun x => x - QuotientAddGroup.mk p)) =
      fun c => hmsosIsolatedSpinChange φ σ D (c + (p.1,p.2,0)) := by
  funext c
  have hcols : (QuotientAddGroup.mk (squareOfCube c) : TransverseTorus n Θ₁ Θ₂) ∈
      D.image (fun x => x - QuotientAddGroup.mk p) ↔
      (QuotientAddGroup.mk (squareOfCube (c + (p.1,p.2,0))) :
        TransverseTorus n Θ₁ Θ₂) ∈ D := by
    have hz : squareOfCube (c + (p.1,p.2,0)) = squareOfCube c + p := by
      cases p
      rfl
    rw [hz, QuotientAddGroup.mk_add]
    exact mem_shiftedColumns p D _
  have hspin : sosSpin ψ.quotientHeight.val c =
      sosSpin φ.quotientHeight.val (c + (p.1,p.2,0)) := by
    rw [ψ.quotientHeight_spin, φ.quotientHeight_spin]
    exact hφ c
  unfold hmsosIsolatedSpinChange
  simp only [Finset.mem_coe, hcols, hσ, hspin]

/-- Arbitrary translation carries the entire quotient disagreement
support to the translated support, before splitting it into components. -/
theorem hmsosQuotientFiberDefectSupportFinset_spatialShift_of_fields {n Θ₁ Θ₂ : ℕ+}
    (p : HexCoord) (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (τ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (hφ : ∀ c, ψ.sortSpin c = φ.sortSpin (c + (p.1,p.2,0)))
    (hσ : ∀ c, τ.val c = σ.val (c + (p.1,p.2,0))) :
    quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight τ =
      (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight σ).image
        (fun x => x - QuotientAddGroup.mk p) := by
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let D := quotientFiberDefectSupportFinset Q φ.quotientHeight σ
  let E := quotientFiberDefectSupportFinset Q ψ.quotientHeight τ
  have hcol (x : Square) : x ∈ PlaneDiffSupport τ.val ψ.quotientHeight.val ↔
      x + p ∈ PlaneDiffSupport σ.val φ.quotientHeight.val := by
    have hs : column τ.val x = column σ.val (x + p) := by
      funext k
      change τ.val (x.1,x.2,k) = σ.val ((x+p).1,(x+p).2,k)
      simpa [Prod.add_def] using hσ (x.1,x.2,k)
    have hg : column (sosSpin ψ.quotientHeight.val) x =
        column (sosSpin φ.quotientHeight.val) (x + p) := by
      funext k
      change sosSpin ψ.quotientHeight.val (x.1,x.2,k) =
        sosSpin φ.quotientHeight.val ((x+p).1,(x+p).2,k)
      rw [ψ.quotientHeight_spin, φ.quotientHeight_spin]
      simpa [Prod.add_def] using hφ (x.1,x.2,k)
    change (column τ.val x ≠ column (sosSpin ψ.quotientHeight.val) x) ↔ _
    rw [hs, hg]
    rfl
  apply Finset.ext
  intro v
  let x := quotientSiteRepresentative Q v
  have hv : QuotientAddGroup.mk x = v := quotientSiteRepresentative_spec Q v
  have hD (z : Square) :
      z ∈ PlaneDiffSupport σ.val φ.quotientHeight.val ↔ QuotientAddGroup.mk z ∈ D := by
    rw [quotientFiberDefectSupport_lift]
    rfl
  have hE (z : Square) :
      z ∈ PlaneDiffSupport τ.val ψ.quotientHeight.val ↔ QuotientAddGroup.mk z ∈ E := by
    rw [quotientFiberDefectSupport_lift]
    rfl
  change v ∈ E ↔ v ∈ D.image (fun y => y - QuotientAddGroup.mk p)
  rw [← hv]
  exact (hE x).symm.trans ((hcol x).trans ((hD (x+p)).trans (by
    rw [QuotientAddGroup.mk_add]
    exact (mem_shiftedColumns p D _).symm)))

/-- Once the footprint-selected component supports are reindexed by
translation, the complete raw list transports with them. This uses the
entire isolated spin change at every cube, including wrapping defects. -/
theorem hmsosDefectListRepresentative_spatialShift_of_supports {n Θ₁ Θ₂ : ℕ+}
    (p : HexCoord) (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (τ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (A B : HmsosReferenceWindow n Θ₁ Θ₂)
    (hφ : ∀ c, ψ.sortSpin c = φ.sortSpin (c + (p.1,p.2,0)))
    (hσ : ∀ c, τ.val c = σ.val (c + (p.1,p.2,0)))
    (hsupp : hmsosObservedSupports ψ τ A =
      (hmsosObservedSupports φ σ B).image
        (fun D => D.image (fun x => x - QuotientAddGroup.mk p))) :
    hmsosDefectListRepresentative ψ A τ =
      (hmsosDefectListRepresentative φ B σ).image (hmsosPeriodicDefectDatumSpatialShift p) := by
  change (hmsosObservedSupports ψ τ A).image
      (fun D => (⟨D, hmsosIsolatedSpinChange ψ τ D⟩ : HmsosLocalDefectDatum n Θ₁ Θ₂)) =
    ((hmsosObservedSupports φ σ B).image
      (fun D => (⟨D, hmsosIsolatedSpinChange φ σ D⟩ : HmsosLocalDefectDatum n Θ₁ Θ₂))).image
        (hmsosPeriodicDefectDatumSpatialShift p)
  rw [hsupp, Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro D hD
  apply congrArg (fun f => (⟨D.image (fun x => x - QuotientAddGroup.mk p), f⟩ :
    HmsosLocalDefectDatum n Θ₁ Θ₂))
  exact hmsosIsolatedSpinChange_spatialShift_of_fields p φ ψ σ τ D hφ hσ

private theorem image_sub_preimage (p : HexCoord) (E : Finset Square) :
    ((E.image (fun x => x - p) : Finset Square) : Set Square) =
      (fun x => x + p) ⁻¹' (E : Set Square) := by
  ext x
  simp only [Finset.mem_coe, Finset.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [sub_add_cancel] using hy
  · intro h
    exact ⟨x+p, h, add_sub_cancel_right _ _⟩

/-- A complete embedded mark moves with its finite window under the
actual transverse shift. This includes neighbourhood injectivity and
literal reference-plaquette incidence (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosEmbeddedSupport_spatialShift_of_fields {n Θ₁ Θ₂ : ℕ+}
    (p : HexCoord) (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : Finset HexVertex) (D : Finset (TransverseTorus n Θ₁ Θ₂)) (E : Finset Square)
    (hφ : ∀ c, ψ.sortSpin c = φ.sortSpin (c + (p.1,p.2,0)))
    (hE : HmsosEmbeddedSupport φ (A.image (translateHex p)) D E) :
    HmsosEmbeddedSupport ψ A (D.image (fun x => x - QuotientAddGroup.mk p))
      (E.image (fun x => x - p)) := by
  obtain ⟨hne, hconn, hinj, himg, hv, hvA, he, heE, hve⟩ := hE
  refine ⟨Finset.image_nonempty.mpr hne, ?_, ?_, ?_, ?_⟩
  · rw [image_sub_preimage]
    exact TiltedIsing.Impl.Sos.planarHistory_connected_shift p _ hconn
  · rw [image_sub_preimage, TiltedIsing.Impl.Sos.sosLocality_nbhd2_shift]
    intro x hx y hy hxy
    have hxy' : (QuotientAddGroup.mk (x + p) : TransverseTorus n Θ₁ Θ₂) =
        QuotientAddGroup.mk (y + p) := by
      simp only [QuotientAddGroup.mk_add, hxy]
    exact add_right_cancel (hinj hx hy hxy')
  · rw [← himg, Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro x hx
    exact QuotientAddGroup.mk_sub (transverseLattice n Θ₁ Θ₂) x p
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hvA
    let v : Cube := (p.1,p.2,0)
    have hp : diagProj v = p := by ext <;> simp [v, diagProj]
    let P := hmsosPeriodicPlanarReference φ
    have hh := footprintStackPattern_latticeShift v P E
    have hspin : (latticeShiftReference v P).spin = ψ.sortSpin := by
      funext c
      exact (hφ c).symm
    change footprintStackPattern (latticeShiftReference v P).spin (E.image (fun x => x-p)) =
      _ at hh
    rw [hspin, hp] at hh
    refine ⟨u, hu, translatedEdge (-p) he, ?_, ?_⟩
    · rw [hh]
      change translatedEdge (-p) he ∈
        (footprintStackPattern φ.sortSpin E).map (edgeTranslationEquiv (-p)).toEmbedding
      exact Finset.mem_map.mpr ⟨he, heE, rfl⟩
    · rcases hve with h | h
      · left
        have h' := congrArg (translateHex (-p)) h
        simpa [translatedEdge, translateHex, Prod.add_def] using h'
      · right
        have h' := congrArg (translateHex (-p)) h
        simpa [translatedEdge, translateHex, Prod.add_def] using h'

private theorem shiftColumnFinset_cancel (p : HexCoord) (S : Finset Square) :
    (S.image (fun x => x - p)).image (fun x => x - (-p)) = S := by
  rw [Finset.image_image]
  have h : (fun x : Square => (x - p) - (-p)) = id := by
    funext x
    simp
  rw [show (fun x => x - (-p)) ∘ (fun x => x - p) = id from h, Finset.image_id]

/-- Translation of complete raw periodic marks transports the
certificate that selects the unique embedded sheet. All subwindows use
the same transverse shift, including at the two-neighbourhood boundary. -/
theorem hmsosObservationSheet_spatialShift_of_rawList {n Θ₁ Θ₂ : ℕ+}
    (p : HexCoord) (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (τ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (A : Finset HexVertex) (S : Finset Square)
    (hφ : ∀ c, ψ.sortSpin c = φ.sortSpin (c + (p.1,p.2,0)))
    (hlist : hmsosDefectListRepresentative ψ (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) τ =
      (hmsosDefectListRepresentative φ
        ((A.image (translateHex p)).image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) σ).image
          (hmsosPeriodicDefectDatumSpatialShift p))
    (hS : HmsosObservationSheet φ σ (A.image (translateHex p)) S) :
    HmsosObservationSheet ψ τ A (S.image (fun x => x - p)) := by
  have hback (c : Cube) : φ.sortSpin c = ψ.sortSpin (c + ((-p).1,(-p).2,0)) := by
    rw [hφ]
    congr 1
    ext <;> simp [Prod.add_def]
  have hA : (A.image (translateHex p)).image (translateHex (-p)) = A := by
    rw [Finset.image_image]
    have hf : (fun x => translateHex (-p) (translateHex p x)) = id := by
      funext x
      cases x
      simp [translateHex]
    rw [show translateHex (-p) ∘ translateHex p = id from hf, Finset.image_id]
  intro d hd
  rw [hlist] at hd
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
  let E := S.filter (fun x => (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂) ∈ e.support)
  obtain ⟨hE, hu⟩ := hS e he
  let D := e.support.image (fun x => x - QuotientAddGroup.mk p)
  have hfilter :
      (S.image (fun x => x - p)).filter
        (fun x => (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂) ∈ D) =
      E.image (fun x => x - p) := by
    rw [Finset.filter_image]
    apply congrArg (Finset.image (fun x => x - p))
    apply Finset.filter_congr
    intro x hx
    rw [mem_shiftedColumns p e.support, QuotientAddGroup.mk_sub, sub_add_cancel]
  let S' := (S.image (fun x => x - p)).filter
    (fun x => (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂) ∈ D)
  change HmsosEmbeddedSupport ψ A D S' ∧
    ∀ E', HmsosEmbeddedSupport ψ A D E' → E' = S'
  dsimp only [S']
  rw [hfilter]
  refine ⟨hmsosEmbeddedSupport_spatialShift_of_fields p φ ψ A e.support E hφ hE, ?_⟩
  intro T hT
  have hT' := hmsosEmbeddedSupport_spatialShift_of_fields (-p) ψ φ
    (A.image (translateHex p)) D T hback (hA.symm ▸ hT)
  have hD : D.image (fun x => x - QuotientAddGroup.mk (-p)) = e.support := by
    unfold D
    rw [Finset.image_image]
    have hf : (fun x : TransverseTorus n Θ₁ Θ₂ =>
      (x - QuotientAddGroup.mk p) - QuotientAddGroup.mk (-p)) = id := by
      funext x
      simp
    rw [show (fun x : TransverseTorus n Θ₁ Θ₂ => x - QuotientAddGroup.mk (-p)) ∘
      (fun x => x - QuotientAddGroup.mk p) = id from hf, Finset.image_id]
  rw [hD] at hT'
  have hEq := congrArg (fun E : Finset Square => E.image (fun x => x - p)) (hu _ hT')
  have hcancel : (T.image (fun x => x - (-p))).image (fun x => x - p) = T := by
    simpa only [neg_neg] using shiftColumnFinset_cancel (-p) T
  exact hcancel.symm.trans hEq

private def expandedSpatialShift (p : HexCoord) (x : Finset Square × (Cube → Bool)) :
    Finset Square × (Cube → Bool) :=
  (x.1.image (fun y => y - p), fun c => x.2 (c + (p.1,p.2,0)))

private theorem expandedSpatialShift_mark (p : HexCoord) (d : HmsosPlanarDefectMark) :
    hmsosExpandPlanarMark (hmsosPlanarMarkSpatialShift p d) =
      expandedSpatialShift p (hmsosExpandPlanarMark d) := by
  apply Prod.ext
  · rfl
  · funext c
    apply Bool.decide_congr
    change c ∈ d.2.image (fun x => x - (p.1,p.2,0)) ↔ c + (p.1,p.2,0) ∈ d.2
    constructor
    · intro h
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      simpa only [sub_add_cancel] using he
    · intro h
      exact Finset.mem_image.mpr ⟨_, h, add_sub_cancel_right _ _⟩

private theorem expandedSpatialShift_pullback {n Θ₁ Θ₂ : ℕ+}
    (p : HexCoord) (S : Finset Square) (d : HmsosLocalDefectDatum n Θ₁ Θ₂) :
    hmsosPullbackPeriodicDatum (S.image (fun y => y - p))
      (hmsosPeriodicDefectDatumSpatialShift p d) =
        expandedSpatialShift p (hmsosPullbackPeriodicDatum S d) := by
  apply Prod.ext
  · change ((S.image (fun y => y - p)).filter (fun x =>
        (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂) ∈ d.support.image
          (fun y => y - QuotientAddGroup.mk p))) =
      (S.filter (fun x => (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂) ∈ d.support)).image
        (fun y => y - p)
    rw [Finset.filter_image]
    apply congrArg (Finset.image (fun y => y-p))
    apply Finset.filter_congr
    intro x hx
    rw [mem_shiftedColumns p d.support, QuotientAddGroup.mk_sub, sub_add_cancel]
  · funext c
    have hc : squareOfCube c ∈ S.image (fun y => y - p) ↔
        squareOfCube (c + (p.1,p.2,0)) ∈ S := by
      rw [← Finset.mem_coe, image_sub_preimage]
      cases p
      rfl
    change (decide _ && d.spinChange (c + (p.1,p.2,0))) = (decide _ && _)
    rw [show decide (squareOfCube c ∈ S.image (fun y => y - p)) =
      decide (squareOfCube (c + (p.1,p.2,0)) ∈ S) from Bool.decide_congr hc]

private theorem spatialDatum_cancel {n Θ₁ Θ₂ : ℕ+}
    (p : HexCoord) (d : HmsosLocalDefectDatum n Θ₁ Θ₂) :
    hmsosPeriodicDefectDatumSpatialShift (-p) (hmsosPeriodicDefectDatumSpatialShift p d) = d := by
  apply congrArg₂ HmsosLocalDefectDatum.mk
  · change (d.support.image (fun x => x - QuotientAddGroup.mk p)).image
      (fun x => x - QuotientAddGroup.mk (-p)) = d.support
    rw [Finset.image_image]
    have h : (fun x : TransverseTorus n Θ₁ Θ₂ => x - QuotientAddGroup.mk (-p)) ∘
        (fun x => x - QuotientAddGroup.mk p) = id := by
      funext x
      simp [Function.comp_apply]
    rw [h, Finset.image_id]
  · funext c
    change d.spinChange (c + ((-p).1,(-p).2,0) + (p.1,p.2,0)) = d.spinChange c
    congr 1
    ext <;> simp [Prod.add_def]

/-- The faithful observation commutes with spatial translation once
the raw selected periodic marks are identified. The proof covers both
the embedded sheet and the wrapping code on their full carriers. -/
theorem hmsosFaithfulObservation_spatialShift_of_rawList {n Θ₁ Θ₂ : ℕ+}
    (p : HexCoord) (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (τ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (A : Finset HexVertex)
    (hφ : ∀ c, ψ.sortSpin c = φ.sortSpin (c + (p.1,p.2,0)))
    (hlist : hmsosDefectListRepresentative ψ (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) τ =
      (hmsosDefectListRepresentative φ
        ((A.image (translateHex p)).image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) σ).image
          (hmsosPeriodicDefectDatumSpatialShift p)) :
    hmsosFaithfulObservation ψ τ A = hmsosCommonMarkedSpatialShift p
      (hmsosFaithfulObservation φ σ (A.image (translateHex p))) := by
  let W := A.image (translateHex p)
  let π := hmsosPlanarTriangleProjection n Θ₁ Θ₂
  have hlist' : hmsosDefectListRepresentative ψ (A.image π) τ =
      (hmsosDefectListRepresentative φ (W.image π) σ).image
        (hmsosPeriodicDefectDatumSpatialShift p) := hlist
  by_cases hS : ∃ S : Finset Square, HmsosObservationSheet φ σ W S
  · obtain ⟨S, hS⟩ := hS
    have hT := hmsosObservationSheet_spatialShift_of_rawList p φ ψ σ τ A S hφ hlist hS
    rw [hmsosFaithfulObservation_eq_of_observationSheet ψ τ A _ hT,
      hmsosFaithfulObservation_eq_of_observationSheet φ σ W S hS]
    change Sum.inl (Quotient.mk hmsosPlanarCommonListSetoid
      (hmsosEmbeddedPeriodicList ψ τ (A.image π) (S.image (fun x => x - p)))) =
        Sum.inl (Quotient.mk hmsosPlanarCommonListSetoid
          ((hmsosEmbeddedPeriodicList φ σ (W.image π) S).image (hmsosPlanarMarkSpatialShift p)))
    apply congrArg Sum.inl
    apply congrArg (Quotient.mk _)
    apply Finset.image_injective hmsosExpandPlanarMark_injective
    rw [hmsosEmbeddedPeriodicList_eq_pullback, hlist']
    simp only [Finset.image_image]
    have hcomp : hmsosExpandPlanarMark ∘ hmsosPlanarMarkSpatialShift p =
        expandedSpatialShift p ∘ hmsosExpandPlanarMark := funext (expandedSpatialShift_mark p)
    rw [hcomp, ← Finset.image_image (f := hmsosExpandPlanarMark)
      (g := expandedSpatialShift p), hmsosEmbeddedPeriodicList_eq_pullback]
    simp only [Finset.image_image]
    apply Finset.image_congr
    intro d hd
    exact expandedSpatialShift_pullback p S d
  · have hT : ¬ ∃ S : Finset Square, HmsosObservationSheet ψ τ A S := by
      rintro ⟨S, hT⟩
      have hback (c : Cube) : φ.sortSpin c = ψ.sortSpin (c + ((-p).1,(-p).2,0)) := by
        rw [hφ]
        congr 1
        ext <;> simp [Prod.add_def]
      have hA : W.image (translateHex (-p)) = A := by
        change (A.image (translateHex p)).image (translateHex (-p)) = A
        rw [Finset.image_image]
        have he : translateHex (-p) ∘ translateHex p = id := by
          funext x
          cases x
          simp [Function.comp_apply, translateHex]
        rw [he, Finset.image_id]
      have hrev : hmsosDefectListRepresentative φ (W.image π) σ =
          (hmsosDefectListRepresentative ψ ((W.image (translateHex (-p))).image π) τ).image
            (hmsosPeriodicDefectDatumSpatialShift (-p)) := by
        rw [hA, hlist']
        have he : hmsosPeriodicDefectDatumSpatialShift (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) (-p) ∘
            hmsosPeriodicDefectDatumSpatialShift p = id := funext (spatialDatum_cancel p)
        simp only [Finset.image_image, he, Finset.image_id]
      have hh := hmsosObservationSheet_spatialShift_of_rawList (-p) ψ φ τ σ W S
        hback hrev (hA.symm ▸ hT)
      exact hS ⟨_, hh⟩
    rw [hmsosFaithfulObservation, dite_eq_right hT, hmsosFaithfulObservation, dite_eq_right hS]
    change Sum.inr (Quotient.mk _ (hmsosPeriodicObservationCode ψ τ A)) =
      Sum.inr (hmsosPeriodicCommonListSpatialShift p (Quotient.mk _ (hmsosPeriodicObservationCode φ σ W)))
    apply congrArg Sum.inr
    apply (hmsosPeriodicCommonList_eq_iff _ _).mpr
    change hmsosPeriodicCommonListDecode (Quotient.mk _ (hmsosPeriodicObservationCode ψ τ A)) =
      hmsosPeriodicCommonListDecode
        (hmsosPeriodicCommonListSpatialShift p (Quotient.mk _ (hmsosPeriodicObservationCode φ σ W)))
    rw [hmsosPeriodicCommonListDecode_spatialShift]
    let shift (d : Σ n : ℕ+, Σ a : ℕ+, Σ b : ℕ+, HmsosLocalDefectList n a b) :
        Σ n : ℕ+, Σ a : ℕ+, Σ b : ℕ+, HmsosLocalDefectList n a b :=
      ⟨d.1, d.2.1, d.2.2.1, hmsosPeriodicDefectListSpatialShift p d.2.2.2⟩
    change hmsosDecodePeriodicList (hmsosPeriodicObservationCode ψ τ A) =
      shift (hmsosDecodePeriodicList (hmsosPeriodicObservationCode φ σ W))
    rw [hmsosPeriodicObservationCode_decode,
      congrArg shift (hmsosPeriodicObservationCode_decode φ σ W)]
    change (⟨n, Θ₁, Θ₂, Quotient.mk hmsosDefectListSetoid
      (hmsosDefectListRepresentative ψ (A.image π) τ)⟩ :
        Σ n : ℕ+, Σ Θ₁ : ℕ+, Σ Θ₂ : ℕ+, HmsosLocalDefectList n Θ₁ Θ₂) =
      ⟨n, Θ₁, Θ₂, Quotient.mk hmsosDefectListSetoid
        ((hmsosDefectListRepresentative φ (W.image π) σ).image (hmsosPeriodicDefectDatumSpatialShift p))⟩
    exact congrArg (fun F => (⟨n, Θ₁, Θ₂, Quotient.mk hmsosDefectListSetoid F⟩ :
      Σ n : ℕ+, Σ Θ₁ : ℕ+, Σ Θ₂ : ℕ+, HmsosLocalDefectList n Θ₁ Θ₂)) hlist

/-- Translating a physical height atom translates both of its actual
sorting-coordinate spin fields by the same transverse vector. This
uses the physical sorting intertwining before any common-lift recoding. -/
theorem hmsosPhysicalFiber_spatialShift_fields {n Θ₁ Θ₂ : ℕ+}
    (p : HexCoord) (H K : PhysicalHmsosHeightClass n Θ₁ Θ₂)
    (hK : K.val = physicalHmsosTranslate (0,-p.1,-p.2) H.val) :
    let φ := physicalHmsosReferenceOfHeight H
    let ψ := physicalHmsosReferenceOfHeight K
    let σ := (physicalHmsosReferenceFiber_toQuotient φ ⟨H,rfl⟩).val
    let τ := (physicalHmsosReferenceFiber_toQuotient ψ ⟨K,rfl⟩).val
    (∀ c, ψ.sortSpin c = φ.sortSpin (c + (p.1,p.2,0))) ∧
      ∀ c, τ.val c = σ.val (c + (p.1,p.2,0)) := by
  have hclass : H.val ∈ physicalHmsosHeights n Θ₁ Θ₂ :=
    physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂ ▸ H.property
  have href := ((physicalHmsos_class_identification n Θ₁ Θ₂ H.val).2
    (0,-p.1,-p.2) hclass).2
  change rootingT1Config (physicalHmsosTranslate (0,-p.1,-p.2) H.val) =
    physicalHmsosCubeTranslate (0,-p.1,-p.2) (rootingT1Config H.val) at href
  dsimp only
  constructor
  · intro c
    change rootingT1Config K.val (footprintSortCube c) =
      rootingT1Config H.val (footprintSortCube (c + (p.1,p.2,0)))
    rw [hK, href]
    change rootingT1Config H.val (footprintSortCube c - (0,-p.1,-p.2)) = _
    congr 1
    ext <;> simp [footprintSortCube, Prod.sub_def, Prod.add_def]
  · intro c
    change axisRotatedConfig 0 (occupiedCubeConfiguration K.val) c =
      axisRotatedConfig 0 (occupiedCubeConfiguration H.val) (c + (p.1,p.2,0))
    rw [hK]
    simp [axisRotatedConfig, occupiedCubeConfiguration, physicalHmsosTranslate,
      axisUnrotateCube, sub_eq_add_neg, Prod.add_def]

end
end TiltedIsing.Impl.Transfer
end
