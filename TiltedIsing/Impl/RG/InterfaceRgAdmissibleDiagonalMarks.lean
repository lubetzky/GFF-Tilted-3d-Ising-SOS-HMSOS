-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleDiagonalFaces
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasDiagonalLabels
import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualLabels
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAnchor

/-! # Reference-mark eligibility in diagonally aligned interface patterns -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical

noncomputable section

/-- On the common pattern, the alignment shift preserves membership in the
actual reference-mark carrier, including the test that the plaquette is a
contact of the reference. -/
theorem interfaceRgActualReference_markCarrier_of_alignment
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (K : ℤ)
    (hAlign : sosLocalityFaceShift (K,K,K) '' sosSmallLocality_faceWindow (interfaceReferenceSurface M) P =
      sosSmallLocality_faceWindow (interfaceReferenceSurface N) P) :
    let shift := fun f : InterfaceFaceOf n Θ₁ Θ₂ =>
      ((f.1.1 + QuotientAddGroup.mk (K,K,K), f.1.2), f.2)
    ∀ (x : InterfaceContactLabelOf U hn M) (q : InterfaceFaceOf n Θ₁ Θ₂),
          q ∈ interfaceRgPatternFaces M P →
          let y := interfaceMarkedGas_shiftLabelEquiv U hn M N (K,K,K) x
          interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q.1 ∈
              interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x ↔
            interfacePhysicalPlaquetteEquiv U hn N.1 N.2 (shift q).1 ∈
              interfaceInputReferenceCarrier (φ := interfaceReferenceSurface N) U hn N.1 N.2 y := by
  have hK := interfaceRgActualReference_decodedFaces_of_alignment M N P K hAlign
  intro shift x q hq
  have hq' : shift q ∈ interfaceRgPatternFaces N P := by
    apply Finset.mem_coe.mp
    rw [hK]
    exact ⟨q, hq, rfl⟩
  have href (A : RootingVolumeTorusTiling n Θ₁ Θ₂) (r : InterfaceFaceOf n Θ₁ Θ₂)
      (hr : r ∈ interfaceRgPatternFaces A P) :
      interfacePhysicalPlaquetteEquiv U hn A.1 A.2 r.1 ∈
        interfacePhysicalContactFaces U hn A.1 A.2 (interfaceReferenceSurface A) := by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hr
    apply Finset.mem_coe.mp
    rw [coe_interfacePhysicalContactFaces]
    exact ⟨s.1, s.2, rfl⟩
  dsimp only
  change _ ∈ interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x ↔
    interfacePhysicalPlaquetteEquiv U hn N.1 N.2 (shift q).1 ∈ _
  simp only [interfaceInputReferenceCarrier, Finset.mem_inter, href M q hq, href N (shift q) hq', true_and]
  exact (interfaceMarkedGas_shiftLabelEquiv_carrier U hn M N (K,K,K) x q.1).symm

/-- On the common pattern, the alignment shift preserves membership in the
actual reference-mark carrier, including the test that the plaquette is a
contact of the reference. -/
theorem interfaceRgActualReference_markCarrier_diagonal
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hM : P ∈ canonicalCompletionPatterns
      (physicalFootprintReference (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M)).matching.descend)
    (hN : P ∈ canonicalCompletionPatterns
      (physicalFootprintReference (interfaceReferenceSurface N)
        (sosPhysicalImageReference_monotone N)).matching.descend) :
    ∃ K : ℤ,
      let shift := fun f : InterfaceFaceOf n Θ₁ Θ₂ =>
        ((f.1.1 + QuotientAddGroup.mk (K,K,K), f.1.2), f.2)
      (↑(interfaceRgPatternFaces N P) : Set (InterfaceFaceOf n Θ₁ Θ₂)) =
          shift '' (↑(interfaceRgPatternFaces M P) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ∧
        ∀ (x : InterfaceContactLabelOf U hn M) (q : InterfaceFaceOf n Θ₁ Θ₂),
          q ∈ interfaceRgPatternFaces M P →
          let y := interfaceMarkedGas_shiftLabelEquiv U hn M N (K,K,K) x
          interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q.1 ∈
              interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x ↔
            interfacePhysicalPlaquetteEquiv U hn N.1 N.2 (shift q).1 ∈
              interfaceInputReferenceCarrier (φ := interfaceReferenceSurface N) U hn N.1 N.2 y := by
  obtain ⟨K, hAlign⟩ := interfaceRgActualReference_faceWindow_alignment M N P hM hN
  exact ⟨K, interfaceRgActualReference_decodedFaces_of_alignment M N P K hAlign,
    interfaceRgActualReference_markCarrier_of_alignment U hn M N P K hAlign⟩

private theorem markFaces_of_aligned_triangles
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (K : ℤ)
    (hAlign : sosLocalityFaceShift (K,K,K) '' sosSmallLocality_faceWindow (interfaceReferenceSurface M) P =
      sosSmallLocality_faceWindow (interfaceReferenceSurface N) P)
    (x : InterfaceContactLabelOf U hn M) (y : InterfaceContactLabelOf U hn N)
    (htriangles : interfacePerturbedMarkTriangles U hn N.1 N.2 y =
      interfacePerturbedMarkTriangles U hn M.1 M.2 x)
    (hx : interfaceMarkFaces U hn M x ⊆ interfaceRgPatternFaces M P) :
    interfaceMarkFaces U hn N y =
      (interfaceMarkFaces U hn M x).image (fun f : InterfaceFaceOf n Θ₁ Θ₂ =>
        ((f.1.1 + QuotientAddGroup.mk (K,K,K), f.1.2), f.2)) := by
  let shift := fun f : InterfaceFaceOf n Θ₁ Θ₂ =>
    ((f.1.1 + QuotientAddGroup.mk (K,K,K), f.1.2), f.2)
  have hK := interfaceRgActualReference_decodedFaces_of_alignment M N P K hAlign
  have href (q : InterfaceFaceOf n Θ₁ Θ₂) (hq : q ∈ interfaceMarkFaces U hn M x) :
      shift q ∈ interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface N).1 := by
    have hqP : shift q ∈ (↑(interfaceRgPatternFaces N P) : Set (InterfaceFaceOf n Θ₁ Θ₂)) := by
      rw [hK]
      exact ⟨q, hx hq, rfl⟩
    have hp := interfaceRgPatternFaces_subset_referencePatch N P hqP
    rwa [interfacePositiveBudgetReferencePatch_coe] at hp
  have htri (q : InterfaceFaceOf n Θ₁ Θ₂) :
      interfaceQuotientPlaquetteTriangles (shift q).1 = interfaceQuotientPlaquetteTriangles q.1 :=
    interfaceQuotientPlaquetteTriangles_diagonal K q.1
  rw [interfaceMarkedGas_actualMarkFaces_eq_projected U hn N,
    htriangles]
  apply Finset.Subset.antisymm
  · intro q hq
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨v, hv, hvs⟩ := (Finset.mem_filter.mp hs).2
    obtain ⟨w, rfl⟩ := quotientHex_surjective (diagonalLattice n Θ₁ Θ₂) v
    obtain ⟨r, hr, hwr⟩ := interfaceReferenceTilingClosure_covers
      (sosPhysicalImageReference_monotone M) ({w} : Set HexVertex) (Set.mem_singleton w)
    let qM := quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r
    have hqMtri : quotientHex (diagonalLattice n Θ₁ Θ₂) w ∈
        interfaceQuotientPlaquetteTriangles qM.1 :=
      quotientHex_mem_interfaceQuotientPlaquetteTriangles r.1 w
        (by simpa [projectedPlaquetteTriangles] using hwr)
    have hqM : qM ∈ interfaceMarkFaces U hn M x := by
      rw [interfaceMarkedGas_actualMarkFaces_eq_projected]
      exact Finset.mem_image.mpr ⟨⟨qM, ⟨r, hr.1, rfl⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, hv, hqMtri⟩⟩, rfl⟩
    have he : shift qM = s.1 := by
      by_contra hne
      apply Finset.disjoint_left.mp
        (interfaceReferenceFaces_triangles_disjoint (sosPhysicalImageReference_monotone N)
          (href qM hqM) s.2 hne) _ hvs
      rwa [htri]
    exact Finset.mem_image.mpr ⟨qM, hqM, he⟩
  · intro q hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    have hr' := hr
    rw [interfaceMarkedGas_actualMarkFaces_eq_projected] at hr'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr'
    obtain ⟨v, hv, hvs⟩ := (Finset.mem_filter.mp hs).2
    exact Finset.mem_image.mpr ⟨⟨shift s.1, href s.1 hr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, hv, by rwa [htri]⟩⟩, rfl⟩

/-- A label supported on an aligned window has exactly the shifted footprint
on the second actual reference. Each projected triangle has a unique reference face. -/
theorem interfaceRgActualReference_markFaces_of_alignment
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (K : ℤ)
    (hAlign : sosLocalityFaceShift (K,K,K) '' sosSmallLocality_faceWindow (interfaceReferenceSurface M) P =
      sosSmallLocality_faceWindow (interfaceReferenceSurface N) P)
    (x : InterfaceContactLabelOf U hn M)
    (hx : interfaceMarkFaces U hn M x ⊆ interfaceRgPatternFaces M P) :
    interfaceMarkFaces U hn N (interfaceMarkedGas_shiftLabelEquiv U hn M N (K,K,K) x) =
      (interfaceMarkFaces U hn M x).image (fun f : InterfaceFaceOf n Θ₁ Θ₂ =>
        ((f.1.1 + QuotientAddGroup.mk (K,K,K), f.1.2), f.2)) :=
  markFaces_of_aligned_triangles U hn M N P K hAlign x _
    (interfaceMarkedGas_shiftLabelEquiv_triangles U hn M N K x) hx

/-- The fixed shift identifies the labels whose entire mark footprints lie in
the two decoded windows. -/
theorem interfaceRgActualReference_markFaces_subset_iff_of_alignment
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (K : ℤ)
    (hAlign : sosLocalityFaceShift (K,K,K) '' sosSmallLocality_faceWindow (interfaceReferenceSurface M) P =
      sosSmallLocality_faceWindow (interfaceReferenceSurface N) P)
    (x : InterfaceContactLabelOf U hn M) :
    interfaceMarkFaces U hn M x ⊆ interfaceRgPatternFaces M P ↔
      interfaceMarkFaces U hn N (interfaceMarkedGas_shiftLabelEquiv U hn M N (K,K,K) x) ⊆
        interfaceRgPatternFaces N P := by
  constructor
  · intro hx
    rw [interfaceRgActualReference_markFaces_of_alignment U hn M N P K hAlign x hx]
    intro q hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    apply Finset.mem_coe.mp
    rw [interfaceRgActualReference_decodedFaces_of_alignment M N P K hAlign]
    exact ⟨r, hx hr, rfl⟩
  · intro hy
    have hInv := interfaceRgActualReference_faceWindow_alignment_symm M N P K hAlign
    rw [markFaces_of_aligned_triangles U hn N M P (-K) hInv _ x
      (interfaceMarkedGas_shiftLabelEquiv_triangles U hn M N K x).symm hy]
    intro q hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    apply Finset.mem_coe.mp
    rw [interfaceRgActualReference_decodedFaces_of_alignment N M P (-K) hInv]
    exact ⟨r, hy hr, rfl⟩

/-- For labels supported in the aligned pattern, reference marks correspond
bijectively and preserve the weight at every occurrence multiplicity. -/
theorem interfaceRgActualReference_refMarkWeight_of_alignment
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (K : ℤ)
    (hAlign : sosLocalityFaceShift (K,K,K) '' sosSmallLocality_faceWindow (interfaceReferenceSurface M) P =
      sosSmallLocality_faceWindow (interfaceReferenceSurface N) P) :
    ∀ (x : InterfaceContactLabelOf U hn M),
        let y := interfaceMarkedGas_shiftLabelEquiv U hn M N (K,K,K) x
        interfaceMarkFaces U hn M x ⊆ interfaceRgPatternFaces M P →
        ∃ e : InterfaceGasRefMark U hn M x ≃ InterfaceGasRefMark U hn N y,
          ∀ (β t : ℝ) (p : InterfaceGasRefMark U hn M x) (l : ℕ),
            (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨x, Sum.inl p⟩) l =
              (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨y, Sum.inl (e p)⟩) l := by
  have hK := interfaceRgActualReference_decodedFaces_of_alignment M N P K hAlign
  have hmark := interfaceRgActualReference_markCarrier_of_alignment U hn M N P K hAlign
  intro x y hx
  have hy := (interfaceRgActualReference_markFaces_subset_iff_of_alignment U hn M N P K hAlign x).mp hx
  let shift := fun f : InterfaceFaceOf n Θ₁ Θ₂ =>
    ((f.1.1 + QuotientAddGroup.mk (K,K,K), f.1.2), f.2)
  let shiftPlaquette := Equiv.prodCongr
    (Equiv.addRight (QuotientAddGroup.mk (K,K,K) :
      PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) (Equiv.refl (Fin 3))
  let e := (interfacePhysicalPlaquetteEquiv U hn M.1 M.2).symm.trans
    (shiftPlaquette.trans (interfacePhysicalPlaquetteEquiv U hn N.1 N.2))
  have he (q : InterfaceFaceOf n Θ₁ Θ₂) :
      e (interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q.1) =
        interfacePhysicalPlaquetteEquiv U hn N.1 N.2 (shift q).1 := by
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have hcarrier (p : _) : p ∈ interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M)
        U hn M.1 M.2 x ↔
      e p ∈ interfaceInputReferenceCarrier (φ := interfaceReferenceSurface N) U hn N.1 N.2 y := by
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := interfaceRefCarrier_face_mem_markFaces U hn M x p hp
      rw [he]
      exact (hmark x q (hx hq)).mp hp
    · intro hp
      obtain ⟨q', hq', hpq⟩ := interfaceRefCarrier_face_mem_markFaces U hn N y (e p) hp
      have hq'P : q' ∈ (interfaceRgPatternFaces N P : Set (InterfaceFaceOf n Θ₁ Θ₂)) := hy hq'
      rw [hK] at hq'P
      obtain ⟨q, hq, rfl⟩ := hq'P
      have hqp : interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q.1 = p :=
        e.injective ((he q).trans hpq)
      rw [← hqp]
      apply (hmark x q hq).mpr
      exact hpq.symm ▸ hp
  let f : InterfaceGasRefMark U hn M x ≃ InterfaceGasRefMark U hn N y :=
    Equiv.subtypeEquiv e hcarrier
  have hcard :
      (interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x).card =
        (interfaceInputReferenceCarrier (φ := interfaceReferenceSurface N) U hn N.1 N.2 y).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr f
  refine ⟨f, ?_⟩
  intro β t p l
  simp only [MarkedGas.GasData.objWeight, interfaceMarkedGasData]
  rw [(interfaceMarkedGas_shiftLabelEquiv_weights U hn M N (K,K,K) t x).2.1, hcard]

/-- For labels supported in the aligned pattern, reference marks correspond
bijectively and preserve the weight at every occurrence multiplicity. -/
theorem interfaceRgActualReference_refMarkWeight_diagonal_of_supported
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hM : P ∈ canonicalCompletionPatterns
      (physicalFootprintReference (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M)).matching.descend)
    (hN : P ∈ canonicalCompletionPatterns
      (physicalFootprintReference (interfaceReferenceSurface N)
        (sosPhysicalImageReference_monotone N)).matching.descend) :
    ∃ K : ℤ,
      (↑(interfaceRgPatternFaces N P) : Set (InterfaceFaceOf n Θ₁ Θ₂)) =
        (fun f : InterfaceFaceOf n Θ₁ Θ₂ =>
          ((f.1.1 + QuotientAddGroup.mk (K,K,K), f.1.2), f.2)) ''
            (↑(interfaceRgPatternFaces M P) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ∧
      ∀ (x : InterfaceContactLabelOf U hn M),
        let y := interfaceMarkedGas_shiftLabelEquiv U hn M N (K,K,K) x
        interfaceMarkFaces U hn M x ⊆ interfaceRgPatternFaces M P →
        interfaceMarkFaces U hn N y ⊆ interfaceRgPatternFaces N P →
        ∃ e : InterfaceGasRefMark U hn M x ≃ InterfaceGasRefMark U hn N y,
          ∀ (β t : ℝ) (p : InterfaceGasRefMark U hn M x) (l : ℕ),
            (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨x, Sum.inl p⟩) l =
              (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨y, Sum.inl (e p)⟩) l := by
  obtain ⟨K, hAlign⟩ := interfaceRgActualReference_faceWindow_alignment M N P hM hN
  exact ⟨K, interfaceRgActualReference_decodedFaces_of_alignment M N P K hAlign,
    fun x hx _ => interfaceRgActualReference_refMarkWeight_of_alignment U hn M N P K hAlign x hx⟩

/-- Reference-mark terms of actual gas configurations supported in the common
pattern have equal multiplicity weights when their labels correspond. -/
theorem interfaceRgActualReference_refMarkWeight_diagonal
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hM : P ∈ canonicalCompletionPatterns
      (physicalFootprintReference (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M)).matching.descend)
    (hN : P ∈ canonicalCompletionPatterns
      (physicalFootprintReference (interfaceReferenceSurface N)
        (sosPhysicalImageReference_monotone N)).matching.descend) :
    ∃ K : ℤ,
      (↑(interfaceRgPatternFaces N P) : Set (InterfaceFaceOf n Θ₁ Θ₂)) =
        (fun f : InterfaceFaceOf n Θ₁ Θ₂ =>
          ((f.1.1 + QuotientAddGroup.mk (K,K,K), f.1.2), f.2)) ''
            (↑(interfaceRgPatternFaces M P) : Set (InterfaceFaceOf n Θ₁ Θ₂)) ∧
      ∀ (β t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (g' : (interfaceMarkedGasData U hn N β t).Config),
        (interfaceMarkedGasData U hn M β t).pattern g ⊆ interfaceRgPatternFaces M P →
        (interfaceMarkedGasData U hn N β t).pattern g' ⊆ interfaceRgPatternFaces N P →
        ∀ (x : InterfaceContactLabelOf U hn M),
          let y := interfaceMarkedGas_shiftLabelEquiv U hn M N (K,K,K) x
          ∀ (p : InterfaceGasRefMark U hn M x) (p' : InterfaceGasRefMark U hn N y),
            Sum.inr ⟨x, Sum.inl p⟩ ∈ g.support →
            Sum.inr ⟨y, Sum.inl p'⟩ ∈ g'.support →
            ∀ l : ℕ,
              (interfaceMarkedGasData U hn M β t).objWeight (Sum.inr ⟨x, Sum.inl p⟩) l =
                (interfaceMarkedGasData U hn N β t).objWeight (Sum.inr ⟨y, Sum.inl p'⟩) l := by
  obtain ⟨K, hK, hweight⟩ :=
    interfaceRgActualReference_refMarkWeight_diagonal_of_supported U hn M N P hM hN
  refine ⟨K, hK, ?_⟩
  intro β t g g' hg hg' x y p p' hp hp' l
  have hx : interfaceMarkFaces U hn M x ⊆ interfaceRgPatternFaces M P := by
    intro a ha
    apply hg
    simp only [MarkedGas.GasData.pattern, Finset.mem_biUnion]
    exact ⟨Sum.inr ⟨x, Sum.inl p⟩, hp, ha⟩
  have hy : interfaceMarkFaces U hn N y ⊆ interfaceRgPatternFaces N P := by
    intro a ha
    apply hg'
    simp only [MarkedGas.GasData.pattern, Finset.mem_biUnion]
    exact ⟨Sum.inr ⟨y, Sum.inl p'⟩, hp', ha⟩
  obtain ⟨e, he⟩ := hweight x hx hy
  exact he β t p l

end

end TiltedIsing.Impl.RG
