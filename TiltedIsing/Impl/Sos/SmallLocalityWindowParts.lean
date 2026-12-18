-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityWindowCoefficient
public import TiltedIsing.Impl.Sos.SmallLocalityAtomMass

/-! # Separate reindexing of the full, thin and fat coefficient sums

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. A common physical window determines the complete
selected-atom family equivalence, including the high-excess footprint
statistic. The three source series therefore agree separately.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance windowPartsTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance windowPartsAtomEq {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} : DecidableEq (SosEnlargedBaseAtom φ hφ) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
  {β : ℝ} (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
  (A : Set OrientedReferenceFace) (P : Finset (PeriodicTile n Θ₁ Θ₂))

/-- Restriction to the actual candidate atoms preserves every test on the source
high-excess mass, in particular its thin/fat division. -/
theorem sosEnlargedTestedCoefficient_eq_selectedWindowCoefficient
    (hwindow : ∀ a : SosEnlargedBaseAtom φ hφ,
      sosBaseAtomPattern S a ⊆ P → sosBaseAtomPhysicalFootprint a ⊆ A)
    (test : ℝ → Prop) :
    (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
      if sosEnlargedSummandIncluded S h P ∧ test (sosEnlargedHighExcessFootprintSize β h) then
        sosEnlargedCoefficientWeight β h else 0) =
      EnlargedGas.massTestCoefficient
        (fun a : SosSelectedWindowAtom S A P φ hφ => sosBaseAtomFootprint a.1.1)
        (fun a => sosBaseAtomPattern S a.1.1)
        (fun a => ENNReal.ofReal (Real.exp (-β * a.1.1.1.excess)))
        (fun a => sosBaseAtomHighMass β a.1.1) test P := by
  rw [sosEnlargedTestedCoefficient_eq_atoms]
  rw [EnlargedGas.massTestCoefficient_eq_restrict _ _ _ _ test P
    (fun a : SosEnlargedBaseAtom φ hφ => sosBaseAtomPhysicalFootprint a ⊆ A)
    (fun B a ha => hwindow a (sosSmallLocality_summandAtom_pattern_subset S P B a ha))]
  apply EnlargedGas.massTestCoefficient_eq_restrict
  intro B a ha q hq
  rw [← B.2.2]
  exact Finset.mem_biUnion.mpr ⟨a, ha, hq⟩

variable (hAφ : A ⊆ orientedReferenceFaces φ.1) (hAψ : A ⊆ orientedReferenceFaces ψ.1)
  (hL : 1 < historyLength β)
  (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
  (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)

include hAφ hAψ hL hPφ hPψ in
/-- Complete reindexing with an arbitrary test on the high-excess footprint mass. -/
theorem sosSmallLocality_testedCoefficient_eq_of_commonPhysicalWindow
    (hwindowφ : ∀ a : SosEnlargedBaseAtom φ hφ,
      sosBaseAtomPattern S a ⊆ P → sosBaseAtomPhysicalFootprint a ⊆ A)
    (hwindowψ : ∀ a : SosEnlargedBaseAtom ψ hψ,
      sosBaseAtomPattern S a ⊆ P → sosBaseAtomPhysicalFootprint a ⊆ A)
    (test : ℝ → Prop) :
    (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
      if sosEnlargedSummandIncluded S h P ∧ test (sosEnlargedHighExcessFootprintSize β h) then
        sosEnlargedCoefficientWeight β h else 0) =
    ∑' h : twoStepHistory n Θ₁ Θ₂ ψ hψ,
      if sosEnlargedSummandIncluded S h P ∧ test (sosEnlargedHighExcessFootprintSize β h) then
        sosEnlargedCoefficientWeight β h else 0 := by
  rw [sosEnlargedTestedCoefficient_eq_selectedWindowCoefficient S A P hwindowφ,
    sosEnlargedTestedCoefficient_eq_selectedWindowCoefficient S A P hwindowψ]
  let e := sosSmallLocality_selectedWindowAtomEquiv (hφ := hφ) (hψ := hψ)
    S A hAφ hAψ hL P hPφ hPψ
  apply EnlargedGas.massTestCoefficient_eq_of_atomEquiv e
  · intro a
    exact sosSmallLocality_atomWindowEquiv_footprint A hAφ hAψ a.1
  · intro a
    exact sosSmallLocality_atomWindowEquiv_pattern (hφ := hφ) (hψ := hψ)
      A hAφ hAψ S hL P hPφ hPψ a.1 a.2
  · intro a
    congr 3
    exact sosSmallLocality_atomWindowEquiv_excess A hAφ hAψ a.1
  · intro a
    have hf : sosBaseAtomFootprint (e a).1.1 = sosBaseAtomFootprint a.1.1 :=
      sosSmallLocality_atomWindowEquiv_footprint A hAφ hAψ a.1
    have he : (e a).1.1.1.excess = a.1.1.1.excess :=
      sosSmallLocality_atomWindowEquiv_excess A hAφ hAψ a.1
    unfold sosBaseAtomHighMass
    rw [hf, he]

include hAφ hAψ hL hPφ hPψ in
/-- The three actual enlarged coefficient series agree separately on a common
physical window. Compatibility, connectedness, exact union and classification
are all discharged by the explicit atom-family bijection. -/
theorem sosSmallLocality_enlargedParts_eq_of_commonPhysicalWindow
    (hwindowφ : ∀ a : SosEnlargedBaseAtom φ hφ,
      sosBaseAtomPattern S a ⊆ P → sosBaseAtomPhysicalFootprint a ⊆ A)
    (hwindowψ : ∀ a : SosEnlargedBaseAtom ψ hψ,
      sosBaseAtomPattern S a ⊆ P → sosBaseAtomPhysicalFootprint a ⊆ A) :
    sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P =
      sosEnlargedCoefficients (φ := ψ) (hφ := hψ) S P ∧
    sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) S P =
      sosEnlargedThinCoefficient (φ := ψ) (hφ := hψ) S P ∧
    sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P =
      sosEnlargedFatCoefficient (φ := ψ) (hφ := hψ) S P := by
  refine ⟨sosSmallLocality_enlargedCoefficient_eq_of_commonPhysicalWindow
    S A hAφ hAψ hL P hPφ hPψ hwindowφ hwindowψ, ?_, ?_⟩
  · exact sosSmallLocality_testedCoefficient_eq_of_commonPhysicalWindow
      S A P hAφ hAψ hL hPφ hPψ hwindowφ hwindowψ
      (fun m => historyThinThreshold β * P.card ≤ m)
  · rw [sosEnlargedFatCoefficient_eq_atoms, sosEnlargedFatCoefficient_eq_atoms]
    rw [← sosEnlargedTestedCoefficient_eq_atoms, ← sosEnlargedTestedCoefficient_eq_atoms]
    exact sosSmallLocality_testedCoefficient_eq_of_commonPhysicalWindow
      S A P hAφ hAψ hL hPφ hPψ hwindowφ hwindowψ
      (fun m => ¬ historyThinThreshold β * P.card ≤ m)

end
end TiltedIsing.Impl.Sos
end
