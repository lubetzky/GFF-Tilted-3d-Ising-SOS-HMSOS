-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityFamilyUniqueness

/-! # Two-step history uniqueness from the two surfaces

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The family decomposition carries no additional choices:
its supports are the separated connected components and its states are the
restrictions of the patched configuration. The inner reference is transported
along the equality of the intermediate surfaces.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- Reference-dependent families can be compared after identifying their
references. Proof fields and dependent transports do not change the states. -/
theorem sosSmallLocality_axisFamily_heq_of_patch_eq {φ ψ : Cube → Bool}
    (href : φ = ψ) (i : Fin 3)
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (G : Finset (AxisTorusDefect n Θ₁ Θ₂ i ψ))
    (hF : AxisDefectFamilySeparated F) (hG : AxisDefectFamilySeparated G)
    (hneF : ∀ d ∈ F, d.support.Nonempty) (hneG : ∀ e ∈ G, e.support.Nonempty)
    (hpatch : combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF =
      combineAxisDefectFamily n Θ₁ Θ₂ i ψ G hG) : HEq F G := by
  subst ψ
  exact heq_of_eq (sosSmallLocality_axisFamily_eq_of_patch_eq F G hF hG hneF hneG hpatch)

/-- The intermediate and final configurations determine both actual finite
defect families, including the dependent inner family. -/
theorem sosSmallLocality_history_families_eq
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h k : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (hH : h.intermediate = k.intermediate) (hS : h.finalSurface = k.finalSurface) :
    h.outerDefects = k.outerDefects ∧ HEq h.innerDefects k.innerDefects := by
  constructor
  · exact sosSmallLocality_axisFamily_eq_of_patch_eq _ _ h.outerSeparated k.outerSeparated
      h.outerSupportsNonempty k.outerSupportsNonempty
      (h.intermediateIsPatch.symm.trans (hH.trans k.intermediateIsPatch))
  · exact sosSmallLocality_axisFamily_heq_of_patch_eq hH 1 _ _
      h.innerSeparated k.innerSeparated h.innerSupportsNonempty k.innerSupportsNonempty
      (h.finalIsPatch.symm.trans (hS.trans k.finalIsPatch))

/-- The whole two-step history, rather than only its spin predicate, is
uniquely determined by the intermediate and final configurations. -/
theorem sosSmallLocality_history_eq_of_surfaces_eq
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h k : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (hH : h.intermediate = k.intermediate) (hS : h.finalSurface = k.finalSurface) : h = k := by
  obtain ⟨houter, hinner⟩ := sosSmallLocality_history_families_eq h k hH hS
  rcases h with ⟨F, hF, sF, H, pH, mH, cH, tH, K, hK, sK, S, pS, mS, cS, tS⟩
  rcases k with ⟨F', hF', sF', H', pH', mH', cH', tH', K', hK', sK',
    S', pS', mS', cS', tS'⟩
  dsimp only at houter hH hinner hS
  subst F'
  cases hH
  have hK' : K = K' := eq_of_heq hinner
  subst K'
  cases hS
  rfl

/-- Forgetting the canonical defect decomposition is injective. This allows
copy/lift round trips to be checked on the two physical surfaces. -/
theorem sosSmallLocality_history_surfaces_injective
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1} :
    Function.Injective (fun h : twoStepHistory n Θ₁ Θ₂ φ hφ =>
      (h.intermediate, h.finalSurface)) := by
  intro h k he
  exact sosSmallLocality_history_eq_of_surfaces_eq h k
    (congrArg Prod.fst he) (congrArg Prod.snd he)

end
end TiltedIsing.Impl.Sos
end
