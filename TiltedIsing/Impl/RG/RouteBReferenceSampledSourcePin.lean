-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCompactSampledSourceMass

/-! # Source-pinned coordinates for the mixed endpoint mass -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference MeasureTheory
open scoped ENNReal

/-- Reanchor the mixed positions from the first source to the first
field. The inverse restores the source anchor and preserves every
ordered displacement, including zero displacement at repeated sources. -/
def routeB_sourcePinnedToFieldAnchored (f m : ℕ) (hf : 2 ≤ f) (u : Pt) :
    ((Fin f → Pt) × {z : Fin (m + 1) → Pt // z 0 = u}) ≃
      RGAnchoredPositionTuple (f + (m + 1) - 1) := by
  let E := nativeUVC3LatticeSlots f (m + 1) hf
  let root : Fin f := ⟨0, by omega⟩
  let src : Fin f ⊕ Fin (m + 1) := .inr 0
  have hRoot : E 0 = .inl root := nativeUVC3LatticeSlots_zero f (m + 1) hf
  let atField (p : (Fin f → Pt) × {z : Fin (m + 1) → Pt // z 0 = u}) :=
    fun i => Sum.elim p.1 p.2.val (E i) - p.1 root
  let atSource (p : RGAnchoredPositionTuple (f + (m + 1) - 1)) :=
    fun i => p.val (E.symm i) - p.val (E.symm src) + u
  refine ⟨fun p => ⟨atField p, by simp only [atField, hRoot, Sum.elim_inl, sub_self]; rfl⟩,
    fun p => (atSource p ∘ Sum.inl, ⟨atSource p ∘ Sum.inr, by simp [atSource, src]⟩), ?_, ?_⟩
  · intro p
    have hSrc := p.2.property
    apply Prod.ext
    · funext i
      simp [atSource, atField, src, hSrc]
    · apply Subtype.ext
      funext i
      simp [atSource, atField, src, hSrc]
  · intro p
    apply Subtype.ext
    funext i
    have hr : E.symm (.inl root) = 0 := by rw [← hRoot, Equiv.symm_apply_apply]
    have hp := p.property
    change Sum.elim (atSource p ∘ Sum.inl) (atSource p ∘ Sum.inr) (E i) -
      atSource p (.inl root) = p.val i
    rcases h : E i with l | r
    · have hl : E.symm (.inl l) = i := by rw [← h, Equiv.symm_apply_apply]
      simp [atSource, hr, hp, hl]
    · have hr' : E.symm (.inr r) = i := by rw [← h, Equiv.symm_apply_apply]
      simp [atSource, hr, hp, hr']

/-- The reindexing transfers the mixed sampled sum to the source pin
used by the Item 5 endpoint mass. The first source may be at any site. -/
theorem routeB_sourcePinnedMixedSample_tsum_eq
    (G : AdaptedInfraredCutoffData) (f m : ℕ) (hf : 2 ≤ f) (b : ℝ)
    (W : VectorMeasure ((Fin f ⊕ Fin (m + 1)) → ℝ × ℝ) ℂ)
    (κ : ℝ) (u : Pt) :
    (∑' p : (Fin f → Pt) × {z : Fin (m + 1) → Pt // z 0 = u},
      let y := fun i => Sum.elim p.1 p.2.val (nativeUVC3LatticeSlots f (m + 1) hf i) -
        p.1 ⟨0, by omega⟩
      referencePlanar_steinerWeight κ (fun i => rgIntegerDisplacement (y i)) *
        ‖routeBReferenceMixedSample G f (m + 1) hf b W y‖ₑ) =
    ∑' y : RGAnchoredPositionTuple (f + (m + 1) - 1),
      referencePlanar_steinerWeight κ (fun i => rgIntegerDisplacement (y.val i)) *
        ‖routeBReferenceMixedSample G f (m + 1) hf b W y.val‖ₑ :=
  (routeB_sourcePinnedToFieldAnchored f m hf u).tsum_eq (fun y =>
    referencePlanar_steinerWeight κ (fun i => rgIntegerDisplacement (y.val i)) *
      ‖routeBReferenceMixedSample G f (m + 1) hf b W y.val‖ₑ)

end TiltedIsing.Impl.RG.Packet3
