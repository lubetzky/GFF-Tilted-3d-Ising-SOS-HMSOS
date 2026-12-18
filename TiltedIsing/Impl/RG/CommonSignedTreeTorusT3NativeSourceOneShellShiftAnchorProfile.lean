-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellShiftSingleWeight

/-! # Anchor domination for the single-weight child shifts -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- On a slot whose shift is forced to zero, the weighted shifted mass
is exactly the original absolute planar mass. -/
theorem sourcedShiftInput_weighted_norm_of_trivial (Γ : AddSubgroup (ℤ × ℤ)) {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N) (root : Fin (r + 1))
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (κ s : ℝ) (i : Fin (r + 1)) (hi : i = root ∨ m i = 0)
    (β : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → ℤ × ℤ) :
    Real.exp (κ * Real.sqrt (s * planarTupleDiameter (Sum.elim (sourcedNoSources i) x))) *
      ‖sourcedShiftInput Γ a root e K κ s i β x‖ =
      Real.exp (κ * Real.sqrt (s * planarTupleDiameter (Sum.elim (e i) x))) * ‖K i β x‖ := by
  rw [sourcedShiftInput_weighted_norm]
  let z : SourcedShiftSlot Γ root m i := ⟨0, fun _ => rfl⟩
  rw [tsum_eq_single z]
  · simp [z]
  · intro γ hγ
    exact absurd (Subtype.ext (γ.property hi) : γ = z) hγ

/-- For a nonroot sourced slot, the period shifts form an injective
subfamily of all translations of the same relative word. The shifted
majorant therefore uses the original planar mass at one spatial weight. -/
theorem sourcedShiftInput_dom_of_anchor (Γ : AddSubgroup (ℤ × ℤ)) {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N) (root : Fin (r + 1))
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (κ s : ℝ) (i : Fin (r + 1))
    (β : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → ℤ × ℤ)
    (hanchor : Summable (fun u : ℤ × ℤ => Real.exp (κ * Real.sqrt (s * planarTupleDiameter
      (Sum.elim (e i) (fun j => x j + u)))) * ‖K i β (fun j => x j + u)‖))
    (t : ℤ × ℤ) :
    (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * planarTupleDiameter
      (Sum.elim (sourcedNoSources i) (fun j => x j + t)))) *
      ‖sourcedShiftInput Γ a root e K κ s i β (fun j => x j + t)‖ ≤
      ∑' u : ℤ × ℤ, (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (e i) (fun j => x j + u)))) * ‖K i β (fun j => x j + u)‖ := by
  let f (u : ℤ × ℤ) := Real.exp (κ * Real.sqrt (s * planarTupleDiameter
    (Sum.elim (e i) (fun j => x j + u)))) * ‖K i β (fun j => x j + u)‖
  let p (γ : SourcedShiftSlot Γ root m i) := t - γ.val.val
  have hp : Function.Injective p := fun γ δ h =>
    Subtype.ext (Subtype.ext (sub_right_injective h))
  have h := (summable_and_tsum_le_of_injective p hp f (fun u => by unfold f; positivity) hanchor).2
  rw [mul_assoc, sourcedShiftInput_weighted_norm]
  simp only [mul_assoc, tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [f, p, sub_eq_add_neg, add_assoc] using h

end TiltedIsing.Impl.RG
