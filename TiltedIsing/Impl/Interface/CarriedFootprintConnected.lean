-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.CarrierOrbitConnectivity
public import TiltedIsing.Impl.Interface.ConnectedCarrierUnion

/-! # Connected carried history footprints

The carrier replacement of §3.2.1 [`sec:sos-histories`] is performed on physical
face orbits. The intermediate graph may fold under diagonal projection.
All paths stay inside the assigned footprint. The source overlap graph
then joins connected assigned patches into connected history footprints.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Carrying an inner footprint preserves connectedness on the physical
quotient, including folds and noncontractible components (§3.2.1 [`sec:sos-histories`]). -/
theorem historyCarriedFootprint_quotientConnected (H : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (g : HistoryInnerDefect H) :
    ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
      (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        historyCarriedFootprint H g)).Connected := by
  let Q := tiltedTorusQuotientCarrier n Θ₁ Θ₂
  let f := quotientOrientedFace Q
  let A := f '' historyInnerFootprint H g
  let G := quotientPhysicalFaceGraph Q
  let rep (u : ↥A) : OrientedReferenceFace := u.property.choose
  have hm (u : ↥A) : rep u ∈ historyInnerFootprint H g ∧ f (rep u) = u.val :=
    u.property.choose_spec
  let P (u : ↥A) := f '' historyFaceCarrier H (rep u)
  have hP (u : ↥A) : (G.induce (P u)).Connected :=
    historyFaceCarrier_quotientConnected H (rep u) (hm u).1.1
  have hE {u v : ↥A} (huv : (G.induce A).Adj u v) :
      (G.induce (P u ∪ P v)).Connected := by
    obtain ⟨q,r,hqr,hqu,hrv⟩ := huv.2
    have heq : f (rep u) = f q := (hm u).2.trans hqu.symm
    have her : f (rep v) = f r := (hm v).2.trans hrv.symm
    have hq : q ∈ orientedReferenceFaces H.intermediate :=
      (orientedReferenceFaces_mem_of_orbit_eq n Θ₁ Θ₂ H.intermediatePeriodic.choose
        H.intermediate H.intermediatePeriodic.choose_spec (rep u) q heq).mp (hm u).1.1
    have hr : r ∈ orientedReferenceFaces H.intermediate :=
      (orientedReferenceFaces_mem_of_orbit_eq n Θ₁ Θ₂ H.intermediatePeriodic.choose
        H.intermediate H.intermediatePeriodic.choose_spec (rep v) r her).mp (hm v).1.1
    have hu : P u = f '' historyFaceCarrier H q :=
      historyFaceCarrier_orbit_eq H (rep u) q (hm u).1.1 hq heq
    have hv : P v = f '' historyFaceCarrier H r :=
      historyFaceCarrier_orbit_eq H (rep v) r (hm v).1.1 hr her
    rw [hu,hv]
    exact historyFaceCarrier_adjacent_unionConnected H q r hq hr hqr
  have hc := carrierUnion_connected_of_edgeUnions (G.induce A) G P
    (historyInnerFootprint_quotientConnected H g) hP hE
  have he : (⋃ u, P u) = f '' historyCarriedFootprint H g := by
    ext x
    constructor
    · intro hx
      obtain ⟨u,y,hy,hyx⟩ := Set.mem_iUnion.mp hx
      exact ⟨y,Set.mem_iUnion₂.mpr ⟨rep u,(hm u).1,hy⟩,hyx⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨q,hq,hy⟩ := Set.mem_iUnion₂.mp hy
      let u : ↥A := ⟨f q,q,hq,rfl⟩
      apply Set.mem_iUnion.mpr
      refine ⟨u,?_⟩
      have hu : P u = f '' historyFaceCarrier H q :=
        historyFaceCarrier_orbit_eq H (rep u) q (hm u).1.1 hq.1 (hm u).2
      rw [hu]
      exact ⟨y,hy,rfl⟩
  rw [he] at hc
  exact hc

/-- Each actual assigned footprint is connected on the physical quotient. -/
theorem historyAssignedFootprint_quotientConnected (H : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (d : HistoryDefect H) :
    ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
      (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        historyAssignedFootprint H d)).Connected := by
  cases d with
  | inl a => exact historyOuterFootprint_quotientConnected H a
  | inr g => exact historyCarriedFootprint_quotientConnected H g

/-- Unions along actual history overlap components are connected inside
their footprints on the physical quotient (§3.2.1 [`sec:sos-histories`]). -/
theorem historyFootprint_quotientConnected (H : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph H).ConnectedComponent) :
    ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
      (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        historyFootprint H C)).Connected := by
  let Q := tiltedTorusQuotientCarrier n Θ₁ Θ₂
  have hc := componentFootprint_connected_of_assigned (historyOverlapGraph H)
    (fun d => quotientOrientedFace Q '' historyAssignedFootprint H d)
    (quotientPhysicalFaceGraph Q) (historyAssignedFootprint_quotientConnected H)
    (fun {a b} hab => by
      obtain ⟨q,hqa,hqb⟩ := hab.2
      exact ⟨quotientOrientedFace Q q, ⟨q,hqa,rfl⟩, ⟨q,hqb,rfl⟩⟩) C
  change ((quotientPhysicalFaceGraph Q).induce
    (quotientOrientedFace Q '' ⋃ d ∈ C.supp, historyAssignedFootprint H d)).Connected
  rw [Set.image_iUnion₂]
  exact hc

/-- The proof of Lemma 3.16 [`lem:sos-carried-components`], §3.2.1 [`sec:sos-histories`]. Every outer, inner,
carried and history footprint is nonempty and connected on the physical
periodic quotient. Connectedness is in each footprint's induced graph. -/
theorem sosCarriedConnected (H : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (∀ a : HistoryOuterDefect H,
      (historyOuterFootprint H a).Nonempty ∧
      ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          historyOuterFootprint H a)).Connected) ∧
    (∀ g : HistoryInnerDefect H,
      (historyInnerFootprint H g).Nonempty ∧
      ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          historyInnerFootprint H g)).Connected ∧
      (historyCarriedFootprint H g).Nonempty ∧
      ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          historyCarriedFootprint H g)).Connected) ∧
    (∀ C : (historyOverlapGraph H).ConnectedComponent,
      (historyFootprint H C).Nonempty ∧
      ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          historyFootprint H C)).Connected) :=
  ⟨fun a => ⟨historyOuterFootprint_nonempty H a, historyOuterFootprint_quotientConnected H a⟩,
   fun g => ⟨historyInnerFootprint_nonempty H g, historyInnerFootprint_quotientConnected H g,
     historyCarriedFootprint_nonempty H g, historyCarriedFootprint_quotientConnected H g⟩,
   fun C => ⟨historyFootprint_nonempty H C, historyFootprint_quotientConnected H C⟩⟩

end
end TiltedIsing.Impl.Interface

/-!
## Statement

```lean
theorem sosCarriedConnected (H : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (∀ a : HistoryOuterDefect H,
      (historyOuterFootprint H a).Nonempty ∧
      ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          historyOuterFootprint H a)).Connected) ∧
    (∀ g : HistoryInnerDefect H,
      (historyInnerFootprint H g).Nonempty ∧
      ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          historyInnerFootprint H g)).Connected ∧
      (historyCarriedFootprint H g).Nonempty ∧
      ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          historyCarriedFootprint H g)).Connected) ∧
    (∀ C : (historyOverlapGraph H).ConnectedComponent,
      (historyFootprint H C).Nonempty ∧
      ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          historyFootprint H C)).Connected)
```

* Source two-step history over the fixed monotone periodic reference: `H` and implicit `n Θ₁ Θ₂ φ hφ`.
* Every outer defect: `∀ a : HistoryOuterDefect H`; nonemptiness and connectedness of `Pα` are its two conjuncts.
* Every inner defect: `∀ g : HistoryInnerDefect H`; the next four conjuncts assert nonemptiness and connectedness of `Qγ` and of its carried footprint `Rγ`.
* Every history component: `∀ C : (historyOverlapGraph H).ConnectedComponent`; nonemptiness and connectedness of its union footprint are the two conjuncts.
* Periodic quotient, including noncontractible components: the graph is `quotientPhysicalFaceGraph` on the prescribed physical face orbits.
* Paths inside each footprint: every connectedness assertion uses `SimpleGraph.induce` on exactly that footprint image; no ambient-path predicate occurs.
* No additional source hypothesis or numerical constant occurs. The additional inner-footprint clause is also the assertion proved explicitly in §3.2.1 [`sec:sos-histories`].
-/
