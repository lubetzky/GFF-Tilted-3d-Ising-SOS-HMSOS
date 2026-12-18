-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityComponentWitness

/-! # Component-history transport on a common reference window

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Present an actual component history by its exact footprint
and use the proved transport on each footprint fiber. The sigma presentation
supplies the inverse laws without choosing extra component labels.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- Present a window-restricted actual component by its exact physical footprint. -/
def sosSmallLocality_singleWindowPresentation
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (A : Set OrientedReferenceFace) :
    {X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ // sosSingleComponentFootprint X ⊆ A} ≃
      (Σ F : {F : Set OrientedReferenceFace // F ⊆ A},
        {X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ // sosSingleComponentFootprint X = F.1}) where
  toFun X := ⟨⟨sosSingleComponentFootprint X.1, X.2⟩, X.1, rfl⟩
  invFun p := ⟨p.2.1, by rw [p.2.2]; exact p.1.2⟩
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨F, hF⟩, ⟨X, hX⟩⟩
    dsimp only at hX
    subst F
    rfl

/-- A common window determines an explicit equivalence of all its actual one-component
histories, retaining each exact footprint and all period data. -/
def sosSmallLocality_singleWindowEquiv
    (φ ψ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1)
    (A : Set OrientedReferenceFace)
    (hAφ : A ⊆ orientedReferenceFaces φ.1) (hAψ : A ⊆ orientedReferenceFaces ψ.1) :
    {X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ // sosSingleComponentFootprint X ⊆ A} ≃
      {Y : SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ // sosSingleComponentFootprint Y ⊆ A} :=
  (sosSmallLocality_singleWindowPresentation φ hφ A).trans
    ((Equiv.sigmaCongrRight (fun F : {F : Set OrientedReferenceFace // F ⊆ A} => sosPositiveLocality_footprintHistoryEquiv
      (hφ := hφ) (hψ := hψ) F.1 (F.2.trans hAφ) (F.2.trans hAψ))).trans
      (sosSmallLocality_singleWindowPresentation ψ hψ A).symm)

variable {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
  (A : Set OrientedReferenceFace)
  (hAφ : A ⊆ orientedReferenceFaces φ.1) (hAψ : A ⊆ orientedReferenceFaces ψ.1)

/-- The window equivalence preserves the exact carried physical footprint. -/
theorem sosSmallLocality_singleWindowEquiv_footprint
    (X : {X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ // sosSingleComponentFootprint X ⊆ A}) :
    sosSingleComponentFootprint
      (sosSmallLocality_singleWindowEquiv φ ψ hφ hψ A hAφ hAψ X).1 =
        sosSingleComponentFootprint X.1 := by
  exact sosPositiveLocality_componentHistoryTransport_footprint
    (hφ := hφ) (hψ := hψ) X.1 (sosSingleComponentFootprint X.1) rfl (X.2.trans hAψ)

/-- Both stage excesses sum to the same actual source energy under the window transport. -/
theorem sosSmallLocality_singleWindowEquiv_excess
    (X : {X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ // sosSingleComponentFootprint X ⊆ A}) :
    (sosSmallLocality_singleWindowEquiv φ ψ hφ hψ A hAφ hAψ X).1.history.excess =
      X.1.history.excess := by
  exact sosPositiveLocality_componentHistoryTransport_excess
    (hφ := hφ) (hψ := hψ) X.1 (sosSingleComponentFootprint X.1) rfl (X.2.trans hAψ)

/-- The actual selected witness is preserved componentwise on every candidate in the common
window, with the source enclosing-pattern test as its only restriction. -/
theorem sosSmallLocality_singleWindowEquiv_pattern {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (hL : 1 < historyLength β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (X : {X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ // sosSingleComponentFootprint X ⊆ A})
    (hQ : (sosEnlargedComponentPattern S X.1.history X.1.component : Set _) ⊆
      (P : Set (PeriodicTile n Θ₁ Θ₂))) :
    sosEnlargedComponentPattern S X.1.history X.1.component =
      sosEnlargedComponentPattern S
        (sosSmallLocality_singleWindowEquiv φ ψ hφ hψ A hAφ hAψ X).1.history
        (sosSmallLocality_singleWindowEquiv φ ψ hφ hψ A hAφ hAψ X).1.component := by
  exact sosSmallLocality_actualComponentPattern_eq (hφ := hφ) (hψ := hψ)
    X.1 (sosSingleComponentFootprint X.1) rfl (X.2.trans hAψ) S hL P hPφ hPψ hQ

include hAφ hAψ in
/-- Reindex the actual one-component history series in a common window. Nonnegative
series need no separate summability premise (the proof of Lemma 4.13 [`lem:sos-small-locality`]). -/
theorem sosSmallLocality_singleWindowWeightSum (t : ℝ) :
    (∑' X : {X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ //
      sosSingleComponentFootprint X ⊆ A},
      ENNReal.ofReal (Real.exp (-t * X.1.history.excess))) =
    ∑' Y : {Y : SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ //
      sosSingleComponentFootprint Y ⊆ A},
      ENNReal.ofReal (Real.exp (-t * Y.1.history.excess)) := by
  let e := sosSmallLocality_singleWindowEquiv φ ψ hφ hψ A hAφ hAψ
  calc
    _ = ∑' X, ENNReal.ofReal (Real.exp (-t * (e X).1.history.excess)) := by
      apply tsum_congr
      intro X
      rw [sosSmallLocality_singleWindowEquiv_excess A hAφ hAψ X]
    _ = _ := e.tsum_eq (fun Y => ENNReal.ofReal (Real.exp (-t * Y.1.history.excess)))

end
end TiltedIsing.Impl.Sos
end
