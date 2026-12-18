-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.QuotientGraphFootprint
public import TiltedIsing.Impl.Interface.ComponentConnectivity

/-! # Connected carriers on physical face orbits

§3.2.1 [`sec:sos-histories`]: a common face has its singleton carrier; a new face
has its creating defect's complete outer footprint. Periodically equivalent
faces have identical carrier images. Thus folding and wrapping do not
introduce a choice of carrier or an ambient path outside the footprint.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Carrier images do not depend on the common-lift representative. -/
theorem historyFaceCarrier_orbit_eq (H : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (q r : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces H.intermediate)
    (hr : r ∈ orientedReferenceFaces H.intermediate)
    (he : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' historyFaceCarrier H q =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' historyFaceCarrier H r := by
  have hφeq := orientedReferenceFaces_mem_of_orbit_eq n Θ₁ Θ₂ φ.property.choose
    φ.1 φ.property.choose_spec q r he
  by_cases hqφ : q ∈ orientedReferenceFaces φ.1
  · rw [historyFaceCarrier_eq_singleton H q ⟨hq,hqφ⟩,
      historyFaceCarrier_eq_singleton H r ⟨hr,hφeq.mp hqφ⟩,
      Set.image_singleton, Set.image_singleton, he]
  · have hrφ : r ∉ orientedReferenceFaces φ.1 := fun h => hqφ (hφeq.mpr h)
    obtain ⟨a,ha,_⟩ := history_unique_creator H q ⟨hq,hqφ⟩
    obtain ⟨M,hM,_⟩ := a.val.periodicBubbleFree
    have har : r ∈ axisDefectAddedFaces a.val :=
      ⟨(orientedReferenceFaces_mem_of_orbit_eq n Θ₁ Θ₂ M a.val.configuration hM q r he).mp
        ha.1, hrφ⟩
    rw [historyFaceCarrier_eq_outerFootprint H q ⟨hq,hqφ⟩ a ha,
      historyFaceCarrier_eq_outerFootprint H r ⟨hr,hrφ⟩ a har]

/-- Each carrier is connected after passing to physical face orbits. -/
theorem historyFaceCarrier_quotientConnected (H : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (q : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces H.intermediate) :
    ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
      (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        historyFaceCarrier H q)).Connected := by
  by_cases hqφ : q ∈ orientedReferenceFaces φ.1
  · rw [historyFaceCarrier_eq_singleton H q ⟨hq,hqφ⟩, Set.image_singleton]
    exact ⟨SimpleGraph.Preconnected.of_subsingleton⟩
  · obtain ⟨a,ha,_⟩ := history_unique_creator H q ⟨hq,hqφ⟩
    rw [historyFaceCarrier_eq_outerFootprint H q ⟨hq,hqφ⟩ a ha]
    exact historyOuterFootprint_quotientConnected H a

/-- Adjacent intermediate faces have carriers whose union is connected.
The path uses only those two carriers (§3.2.1 [`sec:sos-histories`]). -/
theorem historyFaceCarrier_adjacent_unionConnected (H : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (q r : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces H.intermediate)
    (hr : r ∈ orientedReferenceFaces H.intermediate)
    (hqr : TiltedIsing.PlaquetteAdj q.1 r.1) :
    ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce
      ((quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' historyFaceCarrier H q) ∪
       (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' historyFaceCarrier H r))).Connected := by
  let Q := tiltedTorusQuotientCarrier n Θ₁ Θ₂
  rcases historyFaceCarrier_adjacent H q r hq hr hqr with ⟨s,hs,hs'⟩ | ⟨heq,her⟩
  · exact SimpleGraph.induce_union_connected
      (historyFaceCarrier_quotientConnected H q hq).preconnected
      (historyFaceCarrier_quotientConnected H r hr).preconnected
      ⟨quotientOrientedFace Q s, ⟨s,hs,rfl⟩, ⟨s,hs',rfl⟩⟩
  · rw [heq,her,Set.image_singleton,Set.image_singleton]
    by_cases he : quotientOrientedFace Q q = quotientOrientedFace Q r
    · change ((quotientPhysicalFaceGraph Q).induce
        ({quotientOrientedFace Q q} ∪ {quotientOrientedFace Q r})).Connected
      rw [he, Set.union_self]
      exact ⟨SimpleGraph.Preconnected.of_subsingleton⟩
    · have ha : (quotientPhysicalFaceGraph Q).Adj (quotientOrientedFace Q q)
          (quotientOrientedFace Q r) := SimpleGraph.map_adj_apply' hqr he
      simpa only [Set.singleton_union] using SimpleGraph.induce_pair_connected_of_adj ha

end TiltedIsing.Impl.Interface
