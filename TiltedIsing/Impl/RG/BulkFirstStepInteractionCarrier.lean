-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesInteractionWindow
public import TiltedIsing.Impl.RG.BulkFirstStepCanonicalAction
import Mathlib.Tactic

/-! # Canonical finite interaction patterns and the complete source family

Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]. This equivalence links the physical
interaction-window carrier to both canonical labels of every supported
planar pattern and all of the independent finite source set.
-/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- Precisely the original interaction patterns supported in Ω. -/
noncomputable def firstBulkInteractionPatterns (window : Finset HexVertex) : Finset RGPlanarPattern :=
  (firstSource_patterns_in_window_finite (window.image firstTreePatchVertexEquiv.symm)).toFinset

theorem firstBulkInteractionPatterns_mem (window : Finset HexVertex) (P : RGPlanarPattern) :
    P ∈ firstBulkInteractionPatterns window ↔
      (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv ⊆ window := by
  simp only [firstBulkInteractionPatterns,Set.Finite.mem_toFinset]
  constructor
  · intro h x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp (h hy)
    simpa only [← he,Equiv.apply_symm_apply] using hz
  · intro h y hy
    exact Finset.mem_image.mpr ⟨firstTreePatchVertexEquiv y,
      h (Finset.mem_image.mpr ⟨y,hy,rfl⟩),firstTreePatchVertexEquiv.symm_apply_apply y⟩

/-- Both labels of every original interaction pattern, with every source
retained independently of Ω, enumerate exactly the physical carrier. -/
noncomputable def firstBulkInteractionCarrierEquiv
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (J : Finset FirstSourceEdge) (window : Finset HexVertex) :
    FirstBulkFinitePhysicalInput (firstBulkInteractionPatterns window) J ≃
      firstSourceWindowInputSet L T J window where
  toFun
    | .inl (p,b) => ⟨.inl (p.val,b),by
        change firstTreePatchSupport (firstTreeCanonicalInputData L T (p.val,b)).2.2 ⊆ window
        rw [firstTreeCanonicalInputData_support]
        exact (firstBulkInteractionPatterns_mem window p.val).mp p.property⟩
    | .inr e => ⟨.inr e,firstSourceWindowInputSet_source_mem L T J window e⟩
  invFun
    | ⟨.inl (P,b),hp⟩ => .inl (⟨P,by
        apply (firstBulkInteractionPatterns_mem window P).mpr
        change firstTreePatchSupport (firstTreeCanonicalInputData L T (P,b)).2.2 ⊆ window at hp
        simpa only [firstTreeCanonicalInputData_support] using hp⟩,b)
    | ⟨.inr e,_⟩ => .inr e
  left_inv p := by
    cases p with
    | inl p => cases p; rfl
    | inr e => rfl
  right_inv p := by
    apply Subtype.ext
    rcases p with ⟨p,hp⟩
    cases p with
    | inl p => cases p; rfl
    | inr e => rfl

/-- The equivalence preserves the original combined input, so it changes
neither its source coefficient nor its Grassmann word or patch matrix. -/
theorem firstBulkInteractionCarrierEquiv_input
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (J : Finset FirstSourceEdge) (window : Finset HexVertex)
    (i : FirstBulkFinitePhysicalInput (firstBulkInteractionPatterns window) J) :
    firstSourceFiniteInputMap J (firstBulkInteractionCarrierEquiv L T J window i).val =
      firstBulkFinitePhysicalInputMap (firstBulkInteractionPatterns window) J i := by
  cases i with
  | inl p => cases p; rfl
  | inr e => rfl

end TiltedIsing.Impl.RG
