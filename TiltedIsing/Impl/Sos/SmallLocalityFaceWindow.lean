-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityWindowParts

/-! # Coefficient locality from equality of the lifted face windows

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The physical window is the full period-saturated lift
of the specified lozenge pattern in its reference. Containment of every
contributing base atom follows from the exact coefficient-union test.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section
local instance faceWindowTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The source long-row threshold is strictly larger than one in the typed
mixed-envelope regime. No additional temperature premise is necessary. -/
theorem SosEnlargedCoefficientScales.historyLength_gt_one
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) :
    1 < historyLength β := by
  have hβ : 1 < β := by
    by_contra hn
    have hp : β ^ (1 / 100 : ℝ) ≤ 1 :=
      Real.rpow_le_one S.betaPositive.le (le_of_not_gt hn) (by norm_num)
    have hc : ⌈β ^ (1 / 100 : ℝ)⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hp)
    have hrad : (2 : ℕ) ≤ ⌈β ^ (1 / 100 : ℝ)⌉₊ := by
      have hr := S.radiusLower
      unfold historyRadius at hr
      exact_mod_cast hr
    omega
  have hp : 1 < β ^ (1 / 10 : ℝ) := Real.one_lt_rpow hβ (by norm_num)
  have hc : (1 : ℕ) < ⌈β ^ (1 / 10 : ℝ)⌉₊ := Nat.lt_ceil.mpr (by simpa using hp)
  unfold historyLength
  exact_mod_cast hc

variable {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
  {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}

/-- Full physical lift of a periodic pattern in a particular reference.
Both the normal and the occupied-side label are retained (the proof of Lemma 4.13 [`lem:sos-small-locality`]). -/
def sosSmallLocality_faceWindow (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : Set OrientedReferenceFace :=
  {q | q ∈ orientedReferenceFaces φ.1 ∧ sosLocalityFacePeriodicTile n Θ₁ Θ₂ q ∈ P}

/-- Containment in the lifted window is forced by the selected-pattern test. -/
theorem sosBaseAtomPhysicalFootprint_subset_faceWindow
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (a : SosEnlargedBaseAtom φ hφ)
    (ha : sosBaseAtomPattern S a ⊆ P) :
    sosBaseAtomPhysicalFootprint a ⊆ sosSmallLocality_faceWindow φ P := by
  intro q hq
  refine ⟨historyFootprint_subset _ _ hq, ha ?_⟩
  apply sosEnlargedComponentPattern_contains S a.1 (sosBaseAtomComponent a)
  change sosLocalityFacePeriodicTile n Θ₁ Θ₂ q ∈
    (sosStackCoverComponentPeriodicTiles a.1 (sosBaseAtomComponent a) : Set _)
  rw [sosSmallLocality_componentTiles_eq_faces]
  exact ⟨q, hq, rfl⟩

/-- Exact reindexing of the full, thin and fat series once the two lifted
physical windows agree. Every source state and coefficient test is retained;
the only remaining hypothesis is geometric agreement of the windows. -/
theorem sosSmallLocality_enlargedParts_eq_of_faceWindow_eq
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (hwin : sosSmallLocality_faceWindow φ P = sosSmallLocality_faceWindow ψ P) :
    sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P =
      sosEnlargedCoefficients (φ := ψ) (hφ := hψ) S P ∧
    sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) S P =
      sosEnlargedThinCoefficient (φ := ψ) (hφ := hψ) S P ∧
    sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P =
      sosEnlargedFatCoefficient (φ := ψ) (hφ := hψ) S P := by
  apply sosSmallLocality_enlargedParts_eq_of_commonPhysicalWindow
    S (sosSmallLocality_faceWindow φ P) P (fun _ hq => hq.1)
    (by rw [hwin]; exact fun _ hq => hq.1) S.historyLength_gt_one hPφ hPψ
  · exact sosBaseAtomPhysicalFootprint_subset_faceWindow S P
  · intro a ha
    rw [hwin]
    exact sosBaseAtomPhysicalFootprint_subset_faceWindow S P a ha

end
end TiltedIsing.Impl.Sos
end
