-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageMI2Fibre
public import TiltedIsing.Impl.RG.TorusFirstStepPatternSystole
import TiltedIsing.Impl.V2.ContractibleLift
import TiltedIsing.Impl.V2.ContractibleLiftExistence

/-! # Rooted counts via contractible lifts -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- A contractible torus family obtained from a translation-invariant planar family has at
most the planar rooted count at any lift of the root (the proof of Theorem 2 [`thm:rg-typical`]). -/
theorem rgTorusRootedPatterns_ncard_le_planar {T : RGTorusShape}
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (root' : HexVertex)
    (hroot : quotientHex (rgPeriodLattice T.basis) root' = root) (m : ℕ)
    (S : RGPlanarPattern → Prop)
    (hS : ∀ Q Q', rgPlanarTranslationRelated Q Q' → S Q → S Q')
    (hfin : (rgPlanarRootedPatterns root' m S).Finite) :
    (rgTorusRootedPatterns T root m (fun P ↦ ¬ rgTorusPatternNoncontractible P ∧
        ∃ Q, torusFirstStepPlanarPatternProjection T Q = some P ∧ S Q)).ncard ≤
      (rgPlanarRootedPatterns root' m S).ncard := by
  classical
  let A := rgTorusRootedPatterns T root m (fun P ↦ ¬ rgTorusPatternNoncontractible P ∧
    ∃ Q, torusFirstStepPlanarPatternProjection T Q = some P ∧ S Q)
  let B := rgPlanarRootedPatterns root' m S
  have hex (P : A) : ∃ Q ∈ B, torusFirstStepPlanarPatternProjection T Q = some P.val := by
    obtain ⟨hsize, ⟨hc, Q, hQ, hSQ⟩, hmem⟩ := P.property
    obtain ⟨R, hR, hrootR⟩ :=
      rgTorusPattern_exists_planarLift_at_of_contractible P.val hc root hmem root' hroot
    obtain ⟨hi, hp⟩ := (torusFirstStepPlanarPatternProjection_eq_some_iff T R P.val).mp hR
    have hsizeR : rgPlanarPatternSize R = m := by
      rw [← torusFirstStep_projectPlanarPattern_size T R hi, hp]
      exact hsize
    have hSR := hS Q R (rgPlanarTranslationRelated_of_contractible hc hQ hR) hSQ
    exact ⟨R, ⟨hsizeR, hSR, hrootR⟩, hR⟩
  let lift (P : A) : B := ⟨Classical.choose (hex P), (Classical.choose_spec (hex P)).1⟩
  have hproj (P : A) : torusFirstStepPlanarPatternProjection T (lift P).val = some P.val :=
    (Classical.choose_spec (hex P)).2
  have hinj : Function.Injective lift := by
    intro P P' h
    apply Subtype.ext
    exact Option.some.inj ((hproj P).symm.trans (h ▸ hproj P'))
  exact @Nat.card_le_card_of_injective A B hfin.to_subtype lift hinj

end TiltedIsing.Impl.RG
