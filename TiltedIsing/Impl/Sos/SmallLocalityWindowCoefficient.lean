-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityAtomTransport
public import TiltedIsing.Impl.Sos.SmallLocalityCoefficientReindex

/-! # Exact enlarged coefficient reindexing in a common physical window

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Restrict first to the actual atoms forced by the exact
union pattern. Transport these atoms, their compatibility and their selected
patterns, then reindex the complete coefficient series.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance windowCoefficientTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance windowCoefficientAtomEq {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1} :
    DecidableEq (SosEnlargedBaseAtom φ hφ) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
  {β : ℝ} (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
  (A : Set OrientedReferenceFace)
  (hAφ : A ⊆ orientedReferenceFaces φ.1) (hAψ : A ⊆ orientedReferenceFaces ψ.1)
  (hL : 1 < historyLength β) (P : Finset (PeriodicTile n Θ₁ Θ₂))
  (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
  (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)

/-- Candidate atoms in the common physical window with the selected-pattern test. -/
abbrev SosSelectedWindowAtom (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) :=
  {a : SosWindowBaseAtom φ hφ A // sosBaseAtomPattern S a.1 ⊆ P}

/-- The inverse atom transport is the same explicit construction with the references swapped. -/
theorem sosSmallLocality_atomWindowEquiv_symm :
    (sosSmallLocality_atomWindowEquiv (hφ := hφ) (hψ := hψ) A hAφ hAψ).symm =
      sosSmallLocality_atomWindowEquiv (hφ := hψ) (hψ := hφ) A hAψ hAφ := rfl

/-- Transport the exact selected-pattern candidates in both directions. -/
def sosSmallLocality_selectedWindowAtomEquiv :
    SosSelectedWindowAtom S A P φ hφ ≃ SosSelectedWindowAtom S A P ψ hψ := by
  let e := sosSmallLocality_atomWindowEquiv (hφ := hφ) (hψ := hψ) A hAφ hAψ
  refine e.subtypeEquiv (fun a => ?_)
  constructor
  · intro ha
    have he := sosSmallLocality_atomWindowEquiv_pattern (hφ := hφ) (hψ := hψ) A hAφ hAψ S hL P hPφ hPψ a ha
    exact he ▸ ha
  · intro hb
    have he := sosSmallLocality_atomWindowEquiv_pattern (hφ := hψ) (hψ := hφ) A hAψ hAφ S hL P hPψ hPφ (e a) hb
    have hs : sosSmallLocality_atomWindowEquiv (hφ := hψ) (hψ := hφ) A hAψ hAφ (e a) = a := by
      rw [← sosSmallLocality_atomWindowEquiv_symm]
      exact e.symm_apply_apply a
    rw [hs] at he
    exact he ▸ hb

/-- Every atom of an exact-union summand has its selected pattern in that union. -/
theorem sosSmallLocality_summandAtom_pattern_subset
    (B : EnlargedGas.SummandFiber (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
      (sosBaseAtomPattern S) P)
    (a : SosEnlargedBaseAtom φ hφ) (ha : a ∈ B.1) : sosBaseAtomPattern S a ⊆ P := by
  intro q hq
  rw [← B.2.2]
  exact Finset.mem_biUnion.mpr ⟨a, ha, hq⟩

/-- Restrict the source coefficient to the selected atoms in an actual enclosing physical
window. The window condition is proved on atoms, rather than imposed on the source states. -/
theorem sosEnlargedCoefficient_eq_selectedWindowCoefficient
    (hwindow : ∀ a : SosEnlargedBaseAtom φ hφ,
      sosBaseAtomPattern S a ⊆ P → sosBaseAtomPhysicalFootprint a ⊆ A) :
    sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P =
      EnlargedGas.coefficient
        (fun a : SosSelectedWindowAtom S A P φ hφ => sosBaseAtomFootprint a.1.1)
        (fun a => sosBaseAtomPattern S a.1.1)
        (fun a => ENNReal.ofReal (Real.exp (-β * a.1.1.1.excess))) P := by
  rw [sosEnlargedCoefficients_eq_atomCoefficient]
  rw [EnlargedGas.coefficient_eq_restrict _ _ _ P
    (fun a : SosEnlargedBaseAtom φ hφ => sosBaseAtomPhysicalFootprint a ⊆ A)
    (fun B a ha => hwindow a (sosSmallLocality_summandAtom_pattern_subset S P B a ha))]
  apply EnlargedGas.coefficient_eq_restrict
  intro B a ha q hq
  rw [← B.2.2]
  exact Finset.mem_biUnion.mpr ⟨a, ha, hq⟩

include hAφ hAψ hL hPφ hPψ in
/-- Reindex the complete enlarged coefficient, including compatibility, connectedness,
the exact selected-pattern union and all internal history sums. This helper isolates only
the geometric confinement in a common physical window; it assumes no sum identity. -/
theorem sosSmallLocality_enlargedCoefficient_eq_of_commonPhysicalWindow
    (hwindowφ : ∀ a : SosEnlargedBaseAtom φ hφ,
      sosBaseAtomPattern S a ⊆ P → sosBaseAtomPhysicalFootprint a ⊆ A)
    (hwindowψ : ∀ a : SosEnlargedBaseAtom ψ hψ,
      sosBaseAtomPattern S a ⊆ P → sosBaseAtomPhysicalFootprint a ⊆ A) :
    sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P =
      sosEnlargedCoefficients (φ := ψ) (hφ := hψ) S P := by
  rw [sosEnlargedCoefficient_eq_selectedWindowCoefficient S A P hwindowφ,
    sosEnlargedCoefficient_eq_selectedWindowCoefficient S A P hwindowψ]
  let e := sosSmallLocality_selectedWindowAtomEquiv (hφ := hφ) (hψ := hψ) S A hAφ hAψ hL P hPφ hPψ
  apply EnlargedGas.coefficient_eq_of_atomEquiv e
  · intro a
    exact sosSmallLocality_atomWindowEquiv_footprint A hAφ hAψ a.1
  · intro a
    exact sosSmallLocality_atomWindowEquiv_pattern (hφ := hφ) (hψ := hψ) A hAφ hAψ S hL P hPφ hPψ a.1 a.2
  · intro a
    congr 3
    exact sosSmallLocality_atomWindowEquiv_excess A hAφ hAψ a.1

end
end TiltedIsing.Impl.Sos
end
