-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryCreators
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockOwnerSliceReadout

/-! # Reading a carried footprint on chosen lifts of its inner and outer masks -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris

variable {L : Type} [AddCommGroup L] {G : L →+ Cube}
  {ρ : Cube → Bool} {hρ : IsMonotoneSurface ρ}

private theorem orientedFace_mem_iff_of_orbit_eq {σ : Cube → Bool}
    (hσ : CylPeriodic G σ) {f g : OrientedReferenceFace}
    (h : cylOrientedFace G f = cylOrientedFace G g) :
    f ∈ orientedReferenceFaces σ ↔ g ∈ orientedReferenceFaces σ := by
  constructor
  · intro hf
    obtain ⟨p, rfl⟩ := (liftFirst_cylOrientedFace_eq_iff_exists_shift G g f).mp h.symm
    exact orientedFace_shift_mem hσ p f hf
  · intro hg
    obtain ⟨p, rfl⟩ := (liftFirst_cylOrientedFace_eq_iff_exists_shift G f g).mp h
    exact orientedFace_shift_mem hσ p g hg

/-- The carried quotient mask is the union of the old inner faces and
the full outer masks of all actual creators. Each inner or outer mask
can be read from any lift with the prescribed quotient image. -/
theorem liftFirst_carriedFootprint_readout (H : CylTwoStepHistory G ρ hρ)
    (hper : CylPeriodic G ρ) (g : CylHistoryInnerDefect H)
    (F : Set OrientedReferenceFace) (D : CylHistoryOuterDefect H → Set OrientedReferenceFace)
    (hF : cylOrientedFace G '' cylLiftFirstHistoryInnerFootprint H g = cylOrientedFace G '' F)
    (hD : ∀ d, cylOrientedFace G '' cylLiftFirstHistoryOuterFootprint H d = cylOrientedFace G '' D d) :
    cylOrientedFace G '' cylLiftFirstHistoryCarriedFootprint H g =
      cylOrientedFace G '' ((F ∩ orientedReferenceFaces H.intermediate ∩ orientedReferenceFaces ρ) ∪
        ⋃ d, ⋃ (_ : ∃ f ∈ F, f ∈ cylAxisDefectAddedFaces d.val), D d) := by
  have intermediate {f q : OrientedReferenceFace} (h : cylOrientedFace G f = cylOrientedFace G q) :
      f ∈ orientedReferenceFaces H.intermediate ↔ q ∈ orientedReferenceFaces H.intermediate :=
    orientedFace_mem_iff_of_orbit_eq H.intermediatePeriodic.1 h
  have added (d : CylHistoryOuterDefect H) {f q : OrientedReferenceFace}
      (h : cylOrientedFace G f = cylOrientedFace G q) :
      f ∈ cylAxisDefectAddedFaces d.val ↔ q ∈ cylAxisDefectAddedFaces d.val :=
    and_congr (orientedFace_mem_iff_of_orbit_eq d.val.periodicBubbleFree.1 h)
      (not_congr (orientedFace_mem_iff_of_orbit_eq hper h))
  ext z
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨q, hq, hrq⟩ := Set.mem_iUnion₂.mp hr
    obtain ⟨f, hf, he⟩ := hF ▸ (show cylOrientedFace G q ∈
      cylOrientedFace G '' cylLiftFirstHistoryInnerFootprint H g from ⟨q, hq, rfl⟩)
    rcases hrq with ⟨rfl, hqi, hqρ⟩ | ⟨d, hqd, hrd⟩
    · exact ⟨f, Or.inl ⟨⟨hf, (intermediate he).mpr hqi⟩,
        (orientedFace_mem_iff_of_orbit_eq hper he).mpr hqρ⟩, he⟩
    · obtain ⟨u, hu, hue⟩ := hD d ▸ (show cylOrientedFace G r ∈
        cylOrientedFace G '' cylLiftFirstHistoryOuterFootprint H d from ⟨r, hrd, rfl⟩)
      exact ⟨u, Or.inr (Set.mem_iUnion₂.mpr ⟨d, ⟨f, hf, (added d he).mpr hqd⟩, hu⟩), hue⟩
  · rintro ⟨r, hr, rfl⟩
    rcases hr with ⟨⟨hrF, hri⟩, hrρ⟩ | hr
    · obtain ⟨q, hq, he⟩ := hF.symm ▸ (show cylOrientedFace G r ∈
        cylOrientedFace G '' F from ⟨r, hrF, rfl⟩)
      exact ⟨q, Set.mem_iUnion₂.mpr ⟨q, hq, Or.inl ⟨rfl, (intermediate he).mpr hri,
        (orientedFace_mem_iff_of_orbit_eq hper he).mpr hrρ⟩⟩, he⟩
    · obtain ⟨d, ⟨f, hf, hfd⟩, hrd⟩ := Set.mem_iUnion₂.mp hr
      obtain ⟨q, hq, he⟩ := hF.symm ▸ (show cylOrientedFace G f ∈
        cylOrientedFace G '' F from ⟨f, hf, rfl⟩)
      obtain ⟨u, hu, hue⟩ := (hD d).symm ▸ (show cylOrientedFace G r ∈
        cylOrientedFace G '' D d from ⟨r, hrd, rfl⟩)
      exact ⟨u, Set.mem_iUnion₂.mpr ⟨q, hq, Or.inr ⟨d, (added d he).mpr hfd, hu⟩⟩, hue⟩

end TiltedIsing.Impl.RG
