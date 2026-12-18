-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PositiveGroupingNodeFootprintInverse

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- A collection in the positive gas includes one actual one-component history at each
connected footprint, with no ordering or redundant host-history label (Step 3 of the proof of Proposition 3.19 [`st:sos-positive-grouping`]). -/
abbrev SosGroupingDecoratedCollection (W : Set (SosExpansionPlaquette φ hφ)) :=
  Σ F : SosExpansionCollection W, ∀ P : F.1, SosExpansionComponentHistory P.1

/-- Source component indices are in bijection with their distinct quotient footprint labels. -/
noncomputable def sosGrouping_footprintIndexEquiv
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (W : Set (SosExpansionPlaquette φ hφ))
    (hW : sosRestrictedHistoryAllowed φ hφ W h) :
    (historyOverlapGraph h).ConnectedComponent ≃ (sosGrouping_footprintCollection h W hW).1 := by
  let f : (historyOverlapGraph h).ConnectedComponent →
      (sosGrouping_footprintCollection h W hW).1 := fun C =>
    ⟨sosGrouping_componentFootprint h C, Finset.mem_image.mpr ⟨C, Finset.mem_univ _, rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro C D he
    exact sosGrouping_componentFootprint_injective h (congrArg Subtype.val he)
  · intro P
    obtain ⟨C, -, hC⟩ := Finset.mem_image.mp P.2
    exact ⟨C, Subtype.ext hC⟩

/-- The canonical component state indexed by its actual footprint in the source gas. -/
noncomputable def sosGrouping_footprintComponentState
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (W : Set (SosExpansionPlaquette φ hφ))
    (hW : sosRestrictedHistoryAllowed φ hφ W h)
    (P : (sosGrouping_footprintCollection h W hW).1) : SosExpansionComponentHistory P.1 := by
  let e := sosGrouping_footprintIndexEquiv h W hW
  let C := e.symm P
  have hP : sosGrouping_componentFootprint h C = P.1 :=
    congrArg Subtype.val (e.apply_symm_apply P)
  exact ⟨(sosGrouping_componentHistory h C).1,
    (sosGrouping_componentHistory h C).2.1,
    (sosGrouping_componentHistory h C).2.2.trans hP⟩

/-- Forward component decomposition of an actual restricted source history. -/
noncomputable def sosGrouping_decompose
    (W : Set (SosExpansionPlaquette φ hφ))
    (h : {h : twoStepHistory n Θ₁ Θ₂ φ hφ // sosRestrictedHistoryAllowed φ hφ W h}) :
    SosGroupingDecoratedCollection W :=
  ⟨sosGrouping_footprintCollection h.1 W h.2,
    sosGrouping_footprintComponentState h.1 W h.2⟩

/-- Exact weight of the forward decomposition, indexed by footprint patterns rather than
overlap-component names (Step 3 of the proof of Proposition 3.19 [`st:sos-positive-grouping`]). -/
theorem sosGrouping_decompose_weight
    (W : Set (SosExpansionPlaquette φ hφ)) (t : ℝ)
    (h : {h : twoStepHistory n Θ₁ Θ₂ φ hφ // sosRestrictedHistoryAllowed φ hφ W h}) :
    ENNReal.ofReal (Real.exp (-t * h.1.excess)) =
      ∏ P : (sosGrouping_decompose W h).1.1,
        ENNReal.ofReal (Real.exp (-t * ((sosGrouping_decompose W h).2 P).1.excess)) := by
  let e := sosGrouping_footprintIndexEquiv h.1 W h.2
  rw [sosGrouping_historyWeight_eq_isolatedComponents]
  exact (e.symm.prod_comp (fun C =>
    ENNReal.ofReal (Real.exp (-t * (sosGrouping_componentHistory h.1 C).1.excess)))).symm

end TiltedIsing.Impl.Sos

end
