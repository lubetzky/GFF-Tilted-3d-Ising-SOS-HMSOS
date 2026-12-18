-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneOuter
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneOuter

/-! # Primitive fibres in the original empty-word plane outer rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge

private noncomputable def planeOuterSupportIndexEquiv [LinearOrder FieldOccurrence] {d : ℕ}
    (sites : ℕ ≃ HexCoord) (R : Finset (Fin (2 * d)) → PhysicalT3PlaneRows)
    (support : Finset FieldOccurrence) :
    (outerSupportRows sites R support).Index ≃
      Σ U : {U : Finset (Fin (2 * d)) // U.image (firstTreeWindowOutput sites d) = support},
        (R U.val).Index := by
  let keeps (U : Finset (Fin (2 * d))) := U.image (firstTreeWindowOutput sites d) = support
  let rows (U : Finset (Fin (2 * d))) :=
    if keeps U then (R U).scale (initialEndpoint_orderingSign (initialEndpoint_windowTuple sites d U))
    else PhysicalT3PlaneRows.empty
  unfold outerSupportRows
  change (Σ U, (rows U).Index) ≃ Σ U : Subtype keeps, (R U.val).Index
  refine (Equiv.sigmaSubtypeEquivOfSubset (fun U => (rows U).Index) keeps ?_).symm.trans
    (Equiv.sigmaCongrRight fun U => Equiv.cast ?_)
  · intro U a
    by_contra h
    have he : (rows U).Index = PEmpty := by simp only [rows, ite_eq_right h, PhysicalT3PlaneRows.empty]
    exact PEmpty.elim (cast he a)
  · simp only [rows, ite_eq_left U.property, PhysicalT3PlaneRows.scale]

private theorem planeRows_amplitude_cast {R S : PhysicalT3PlaneRows} (h : R = S) (u : S.Index) :
    R.amplitude (cast (congrArg PhysicalT3PlaneRows.Index h.symm) u) = S.amplitude u := by
  subst S
  rfl

private theorem planeOuterSupportIndexEquiv_symm_amplitude [LinearOrder FieldOccurrence] {d : ℕ}
    (sites : ℕ ≃ HexCoord) (R : Finset (Fin (2 * d)) → PhysicalT3PlaneRows)
    (support : Finset FieldOccurrence)
    (U : {U : Finset (Fin (2 * d)) // U.image (firstTreeWindowOutput sites d) = support})
    (u : (R U.val).Index) :
    (outerSupportRows sites R support).amplitude
        ((planeOuterSupportIndexEquiv sites R support).symm ⟨U, u⟩) =
      initialEndpoint_orderingSign (initialEndpoint_windowTuple sites d U.val) *
        (R U.val).amplitude u := by
  let S := (R U.val).scale (initialEndpoint_orderingSign (initialEndpoint_windowTuple sites d U.val))
  let selected := if U.val.image (firstTreeWindowOutput sites d) = support then S else PhysicalT3PlaneRows.empty
  have hs : selected = S := ite_eq_left U.property
  change selected.amplitude (cast (congrArg PhysicalT3PlaneRows.Index hs.symm) u) = S.amplitude u
  exact planeRows_amplitude_cast hs u

private theorem planeOrdinaryOuterRows_eq
    [LinearOrder FieldOccurrence] {n d : ℕ} {p : Fin 2 → ℝ × ℝ} (J : JetKernel p)
    (sites : ℕ ≃ HexCoord) (orders : Finset ℕ)
    (R : ℕ → SourceWord → Finset (Fin (2 * d)) → PhysicalT3PlaneRows)
    (a : Fin n → JetLeg) (x : Fin n → Pt)
    (hn : 2 ≤ n) (ha : ∀ i, (a i).2 = JetMultiIndex.zero) :
    let v := initialEndpoint_originalTuple (fun i => (a i).1) (fun i => -x i)
    let support := Finset.univ.image v
    let phase := initialEndpoint_orderingSign v * infraredFermiPhase p (fun i => (a i).1) x
    physicalT3PlaneOuterRawRows J sites orders R [] n a x =
      (PhysicalT3PlaneRows.scale phase
        (PhysicalT3PlaneRows.bind fun k : ↥orders => outerSupportRows sites (R k.val []) support)).add
          (PhysicalT3PlaneRows.single (J.value n a x)) := by
  intro v support phase
  unfold physicalT3PlaneOuterRawRows
  simp only [ite_eq_left (And.intro hn ha), ite_true]
  have hSupport (decEq : DecidableEq FieldOccurrence) :
      @Finset.image _ _ decEq v Finset.univ = support := by
    ext y
    simp only [support, Finset.mem_image]
  rw [hSupport]

/-- For a zero-jet ordinary child in the primitive UV window, recover
the original connected order, the retained exterior support and its
original history from the actual plane fibre. The compensating jet has
its single original address. -/
noncomputable def physicalT3OrdinaryPlaneOuterFibreEquiv
    [LinearOrder FieldOccurrence] {n d : ℕ} {p : Fin 2 → ℝ × ℝ} (J : JetKernel p)
    (sites : ℕ ≃ HexCoord) (orders : Finset ℕ)
    (R : ℕ → SourceWord → Finset (Fin (2 * d)) → PhysicalT3PlaneRows)
    (a : Fin n → JetLeg) (x : Fin n → Pt)
    (hn : 2 ≤ n) (ha : ∀ i, (a i).2 = JetMultiIndex.zero) :
    let support := Finset.univ.image (initialEndpoint_originalTuple (fun i => (a i).1) (fun i => -x i))
    (physicalT3PlaneOuterRawRows J sites orders R [] n a x).Index ≃
      (Σ k : ↥orders,
        Σ U : {U : Finset (Fin (2 * d)) // U.image (firstTreeWindowOutput sites d) = support},
          (R k.val [] U.val).Index) ⊕ Unit := by
  intro support
  let hp := planeOrdinaryOuterRows_eq J sites orders R a x hn ha
  refine (Equiv.cast (congrArg PhysicalT3PlaneRows.Index hp)).trans ?_
  exact Equiv.sumCongr (Equiv.sigmaCongrRight fun k =>
    planeOuterSupportIndexEquiv sites (R k.val []) support) (Equiv.refl Unit)

/-- The inverse fibre map carries the original plane weight, with the
ordered support sign and Fermi phase from the native raw readout. -/
theorem physicalT3_ordinaryPlaneOuterFibreEquiv_symm_amplitude
    [LinearOrder FieldOccurrence] {n d : ℕ} {p : Fin 2 → ℝ × ℝ} (J : JetKernel p)
    (sites : ℕ ≃ HexCoord) (orders : Finset ℕ)
    (R : ℕ → SourceWord → Finset (Fin (2 * d)) → PhysicalT3PlaneRows)
    (a : Fin n → JetLeg) (x : Fin n → Pt)
    (hn : 2 ≤ n) (ha : ∀ i, (a i).2 = JetMultiIndex.zero) :
    let v := initialEndpoint_originalTuple (fun i => (a i).1) (fun i => -x i)
    let support := Finset.univ.image v
    let e := physicalT3OrdinaryPlaneOuterFibreEquiv J sites orders R a x hn ha
    ∀ (k : ↥orders) (U : {U : Finset (Fin (2 * d)) // U.image (firstTreeWindowOutput sites d) = support})
      (u : (R k.val [] U.val).Index),
      (physicalT3PlaneOuterRawRows J sites orders R [] n a x).amplitude (e.symm (.inl ⟨k, U, u⟩)) =
        (initialEndpoint_orderingSign v * infraredFermiPhase p (fun i => (a i).1) x) *
          (initialEndpoint_orderingSign (initialEndpoint_windowTuple sites d U.val) *
            (R k.val [] U.val).amplitude u) := by
  intro v support e k U u
  let phase := initialEndpoint_orderingSign v * infraredFermiPhase p (fun i => (a i).1) x
  have h := planeOuterSupportIndexEquiv_symm_amplitude sites (R k.val []) support U u
  have hcast := planeRows_amplitude_cast (planeOrdinaryOuterRows_eq J sites orders R a x hn ha)
    (.inl ⟨k, (planeOuterSupportIndexEquiv sites (R k.val []) support).symm ⟨U, u⟩⟩)
  exact hcast.trans (congrArg (phase * ·) h)

/-- The compensation branch of the same inverse reads the prescribed
jet directly at the original ordered query. -/
theorem physicalT3_ordinaryPlaneOuterFibreEquiv_symm_compensation
    [LinearOrder FieldOccurrence] {n d : ℕ} {p : Fin 2 → ℝ × ℝ} (J : JetKernel p)
    (sites : ℕ ≃ HexCoord) (orders : Finset ℕ)
    (R : ℕ → SourceWord → Finset (Fin (2 * d)) → PhysicalT3PlaneRows)
    (a : Fin n → JetLeg) (x : Fin n → Pt)
    (hn : 2 ≤ n) (ha : ∀ i, (a i).2 = JetMultiIndex.zero) :
    (physicalT3PlaneOuterRawRows J sites orders R [] n a x).amplitude
        ((physicalT3OrdinaryPlaneOuterFibreEquiv J sites orders R a x hn ha).symm (.inr ())) =
      J.value n a x :=
  planeRows_amplitude_cast (planeOrdinaryOuterRows_eq J sites orders R a x hn ha) (.inr ())

end TiltedIsing.Impl.RG.Packet3

