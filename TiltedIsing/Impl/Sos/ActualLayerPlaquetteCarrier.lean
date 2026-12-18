-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ActualLayerWindowCorrespondence
public import TiltedIsing.Impl.Interface.FirstFiberArrowFootprint
public import TiltedIsing.Impl.Interface.FirstFiberPatchBudget

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical

/-- Direction labels after undoing the coordinate rotation that makes axis `i` vertical. -/
def sosAxisUnrotateDirection (i j : Fin 3) : Fin 3 :=
  match i.val, j.val with
  | 0, 0 => 1
  | 0, 1 => 2
  | 0, _ => 0
  | 1, 0 => 0
  | 1, 1 => 2
  | 1, _ => 1
  | _, _ => j

private theorem sosAxisUnrotateDirection_injective (i : Fin 3) :
    Function.Injective (sosAxisUnrotateDirection i) := by
  intro a b hab
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [sosAxisUnrotateDirection] at hab ⊢

private theorem sosAxisUnrotate_step (i j : Fin 3) (c : Cube) :
    axisUnrotateCube i (c + TiltedIsing.unitVec j) =
      axisUnrotateCube i c + TiltedIsing.unitVec (sosAxisUnrotateDirection i j) := by
  fin_cases i <;> fin_cases j <;> rcases c with ⟨x, y, z⟩ <;>
    rfl

def sosAxisUnrotateEquiv (i : Fin 3) : Cube ≃+ Cube where
  toFun := axisUnrotateCube i
  invFun := axisRotateCube i
  left_inv := axisRotateCube_axisUnrotateCube i
  right_inv := axisUnrotateCube_axisRotateCube i
  map_add' := axisUnrotateCube_add i

theorem sosAxisPhysicalPeriods_map (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) :
    (quotientPhysicalPeriods (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)).map
        (sosAxisUnrotateEquiv i).toAddMonoidHom =
      quotientPhysicalPeriods (tiltedTorusQuotientCarrier n Θ₁ Θ₂) := by
  ext c
  constructor
  · intro hc
    rcases AddSubgroup.mem_map.mp hc with ⟨x, hx, hxc⟩
    change ∃ p : (axisFiniteTransverseQuotient n Θ₁ Θ₂ i).periods,
      quotientPhysicalPeriod (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) p = x at hx
    rcases hx with ⟨p, rfl⟩
    let q := (axisPeriodRangeEquiv n Θ₁ Θ₂ i).symm p
    have hxc' : physicalPeriods n Θ₁ Θ₂ q = c := by
      rw [← hxc, axisFiniteTransverseQuotient_physicalPeriod]
      simp [q, sosAxisUnrotateEquiv, axisUnrotateCube_axisRotateCube]
    rw [Interface.interface_quotientPhysicalPeriods]
    exact ⟨q, hxc'⟩
  · intro hc
    rw [Interface.interface_quotientPhysicalPeriods] at hc
    change ∃ q : Lozenge.HexCoord, physicalPeriods n Θ₁ Θ₂ q = c at hc
    rcases hc with ⟨q, hqc⟩
    let p : (axisFiniteTransverseQuotient n Θ₁ Θ₂ i).periods :=
      axisPeriodRangeEquiv n Θ₁ Θ₂ i q
    have hq : (axisPeriodRangeEquiv n Θ₁ Θ₂ i).symm p = q :=
      (axisPeriodRangeEquiv n Θ₁ Θ₂ i).symm_apply_apply q
    apply AddSubgroup.mem_map.mpr
    refine ⟨quotientPhysicalPeriod (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) p,
      ?_, ?_⟩
    · change ∃ r : (axisFiniteTransverseQuotient n Θ₁ Θ₂ i).periods,
        quotientPhysicalPeriod (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) r = _
      exact ⟨p, rfl⟩
    · change sosAxisUnrotateEquiv i (quotientPhysicalPeriod
        (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) p) = c
      rw [axisFiniteTransverseQuotient_physicalPeriod, hq]
      simpa [sosAxisUnrotateEquiv, axisUnrotateCube_axisRotateCube] using hqc

/-- The physical cube quotient in common coordinates is equivalent to the physical carrier of
an arbitrary sorting-axis quotient (§3.2 [`sec:sos`]). -/
noncomputable def sosAxisPhysicalCarrierEquiv (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) :
    PhysicalQuotientCarrier (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) ≃+
      PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) :=
  QuotientAddGroup.congr
    (quotientPhysicalPeriods (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))
    (quotientPhysicalPeriods (tiltedTorusQuotientCarrier n Θ₁ Θ₂))
    (sosAxisUnrotateEquiv i) (sosAxisPhysicalPeriods_map n Θ₁ Θ₂ i)

@[simp] theorem sosAxisPhysicalCarrierEquiv_mk (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (c : Cube) :
    sosAxisPhysicalCarrierEquiv n Θ₁ Θ₂ i (QuotientAddGroup.mk c) =
      QuotientAddGroup.mk (axisUnrotateCube i c) := rfl

/-- Carry a direction-labelled face orbit from an axis-rotated physical quotient to the source
physical quotient. -/
noncomputable def sosAxisFaceOrbitMap (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) :
    Interface.QuotientOrientedFace (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) →
      Interface.QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
  | ((c, j), b) =>
      ((sosAxisPhysicalCarrierEquiv n Θ₁ Θ₂ i c, sosAxisUnrotateDirection i j), b)

private theorem sosAxisFaceOrbitMap_injective (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) :
    Function.Injective (sosAxisFaceOrbitMap n Θ₁ Θ₂ i) := by
  intro a b hab
  rcases a with ⟨⟨a, j⟩, ba⟩
  rcases b with ⟨⟨b, k⟩, bb⟩
  have hc := congrArg (fun q : Interface.QuotientOrientedFace
      (tiltedTorusQuotientCarrier n Θ₁ Θ₂) => q.1.1) hab
  have hj := congrArg (fun q : Interface.QuotientOrientedFace
      (tiltedTorusQuotientCarrier n Θ₁ Θ₂) => q.1.2) hab
  have hb := congrArg (fun q : Interface.QuotientOrientedFace
      (tiltedTorusQuotientCarrier n Θ₁ Θ₂) => q.2) hab
  have hbase : a = b := (sosAxisPhysicalCarrierEquiv n Θ₁ Θ₂ i).injective hc
  have hdir : j = k := sosAxisUnrotateDirection_injective i hj
  exact Prod.ext (Prod.ext hbase hdir) hb

/-- The common-lift reference face indexed by a dot or directional arrow occurrence on the
axis quotient (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
noncomputable def sosAxisReferencePlaquetteFace (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) : QuotientReferencePlaquette Q h → OrientedReferenceFace
  | .dot v =>
      let x := quotientSiteRepresentative Q v
      (((x.1, x.2, h.1 x - 1), 2), true)
  | .arrow a => quotientArrowFace Q h a

theorem sosAxisReferencePlaquetteFace_mem (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (q : QuotientReferencePlaquette Q h) :
    sosAxisReferencePlaquetteFace Q h q ∈ orientedReferenceFaces (sosSpin h.1) := by
  cases q with
  | dot v =>
      let x := quotientSiteRepresentative Q v
      constructor
      · simp [sosAxisReferencePlaquetteFace, x, IsReferencePlaquette,
          sosSpin, TiltedIsing.unitVec]
      · simp [sosAxisReferencePlaquetteFace, x, sosSpin]
  | arrow a => exact quotientArrowFace_mem Q h a

/-- The quotient orbit of the source reference face represented by one axis plaquette. -/
noncomputable def sosAxisReferencePlaquetteOrbit (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (q : QuotientReferencePlaquette Q h) :
    Interface.QuotientOrientedFace Q :=
  Interface.quotientOrientedFace Q (sosAxisReferencePlaquetteFace Q h q)

private theorem sosAxisReferencePlaquetteOrbit_injective (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) :
    Function.Injective (sosAxisReferencePlaquetteOrbit Q h) := by
  intro a b hab
  cases a with
  | dot v =>
    cases b with
    | dot w =>
      have hc := congrArg (Interface.quotientFaceColumn Q) hab
      have hv := quotientSiteRepresentative_spec Q v
      have hw := quotientSiteRepresentative_spec Q w
      simpa [sosAxisReferencePlaquetteOrbit, sosAxisReferencePlaquetteFace,
        Interface.quotientFaceColumn, Interface.physicalQuotientColumn,
        Interface.quotientOrientedFace, squareOfCube, hv, hw] using hc
    | arrow x =>
      have hd := congrArg (fun q : Interface.QuotientOrientedFace Q => q.1.2.val) hab
      have hx : (2 : ℕ) = x.1.2.val := by
        simpa [sosAxisReferencePlaquetteOrbit, sosAxisReferencePlaquetteFace,
          Interface.quotientOrientedFace, quotientArrowFace] using hd
      omega
  | arrow a =>
    cases b with
    | dot v =>
      have hd := congrArg (fun q : Interface.QuotientOrientedFace Q => q.1.2.val) hab
      have ha : a.1.2.val = (2 : ℕ) := by
        simpa [sosAxisReferencePlaquetteOrbit, sosAxisReferencePlaquetteFace,
          Interface.quotientOrientedFace, quotientArrowFace] using hd
      omega
    | arrow b =>
      have hab' : Interface.quotientOrientedFace Q (quotientArrowFace Q h a) =
          Interface.quotientOrientedFace Q (quotientArrowFace Q h b) := by
        simpa [sosAxisReferencePlaquetteOrbit, sosAxisReferencePlaquetteFace] using hab
      apply congrArg QuotientReferencePlaquette.arrow
      exact quotientArrowFace_orbit_injective Q h hab'

/-- Each quotient reference plaquette has a unique common physical oriented-face orbit. -/
noncomputable def sosAxisReferencePlaquettePhysicalFace (n Θ₁ Θ₂ : ℕ+)
    (i : Fin 3) (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)) :
    QuotientReferencePlaquette (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h →
      Interface.QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) :=
  fun q => sosAxisFaceOrbitMap n Θ₁ Θ₂ i (sosAxisReferencePlaquetteOrbit
    (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h q)

theorem sosAxisReferencePlaquettePhysicalFace_injective (n Θ₁ Θ₂ : ℕ+)
    (i : Fin 3) (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)) :
    Function.Injective (sosAxisReferencePlaquettePhysicalFace n Θ₁ Θ₂ i h) := by
  exact (sosAxisFaceOrbitMap_injective n Θ₁ Θ₂ i).comp
    (sosAxisReferencePlaquetteOrbit_injective
      (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h)

end TiltedIsing.Impl.Sos

end
