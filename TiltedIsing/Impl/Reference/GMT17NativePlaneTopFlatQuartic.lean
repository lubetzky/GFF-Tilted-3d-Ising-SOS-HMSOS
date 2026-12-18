-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopFlatSlots
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopExternalProbeColors
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopExternalProbeColors
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopOutputOrder
import Mathlib.Tactic

/-! # The outgoing quartic factorial in flat slot coordinates -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- Reordering the retained sites changes the signed color determinant
by the signature of the new order. -/
theorem planeTopQuarticColorEnumeration_perm (x : Fin 4 → Position) (σ : Equiv.Perm (Fin 4)) :
    planeTopQuarticColorEnumeration (x ∘ σ) =
      (Equiv.Perm.sign σ : ℤ) * planeTopQuarticColorEnumeration x := by
  simp only [planeTopQuarticColorEnumeration_det]
  exact Matrix.det_permute' σ (Matrix.of fun γ i => planeTopCornerSign (x i) γ)

private theorem planeTopFlatSign_fast_permute {s n : ℕ} {degree : Fin s → ℕ}
    (E : PlaneSlot degree ≃ Fin n) (hE : (planeSlots degree).map E = List.finRange n)
    (e : Fin 4 ↪ Fin n) (σ : Equiv.Perm (Fin 4)) :
    (planeTopFlatSign (e ∘ σ) : ℂ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (planeTopFlatSign e : ℂ) ∧
    planeTopFlatFast (e ∘ σ) = planeTopFlatFast e := by
  let D : PlaneWickDatum s 1 := ⟨degree, e.trans E.symm.toEmbedding, fun _ => (0, 0)⟩
  let D' := planeWickDatumPermuteOutput D σ
  have h (i : Fin 4) : E (D.external i) = e i := E.apply_symm_apply _
  have h₁ : (E ∘ D.external) = e := funext h
  have h₂ : (E ∘ D'.external) = e ∘ σ := funext fun i => h (σ i)
  constructor
  · rw [← h₂, ← h₁, ← planeExternalSign_eq_flat D E hE,
      ← planeExternalSign_eq_flat D' E hE]
    exact planeExternalSign_permute_output D σ
  · rw [← h₂, ← h₁, ← planeInternalSlots_map_flat D E hE,
      ← planeInternalSlots_map_flat D' E hE]
    exact congrArg (List.map E) (planeInternalSlots_permute_output D σ)

/-- After the outgoing color extraction, the vertex shuffle and the
color determinant acquire the same sign. The remaining fast factor
depends only on the ordered complement. -/
theorem planeTopFlatQuartic_invariant {s n : ℕ} {degree : Fin s → ℕ}
    (E : PlaneSlot degree ≃ Fin n) (hE : (planeSlots degree).map E = List.finRange n)
    (x : Fin n → Position) (F : List (Fin n) → ℂ)
    (e : Fin 4 ↪ Fin n) (σ : Equiv.Perm (Fin 4)) :
    (planeTopFlatSign (σ.toEmbedding.trans e) : ℂ) *
      (planeTopQuarticColorEnumeration (x ∘ (σ.toEmbedding.trans e)) : ℂ) *
      F (planeTopFlatFast (σ.toEmbedding.trans e)) =
    (planeTopFlatSign e : ℂ) *
      (planeTopQuarticColorEnumeration (x ∘ e) : ℂ) *
      F (planeTopFlatFast e) := by
  have ⟨hs, hf⟩ := planeTopFlatSign_fast_permute E hE e σ
  change (planeTopFlatSign (e ∘ σ) : ℂ) *
    (planeTopQuarticColorEnumeration ((x ∘ e) ∘ σ) : ℂ) * F (planeTopFlatFast (e ∘ σ)) = _
  rw [hs, hf, planeTopQuarticColorEnumeration_perm, Int.cast_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

end TiltedIsing.Impl.Reference.GMT17Native
