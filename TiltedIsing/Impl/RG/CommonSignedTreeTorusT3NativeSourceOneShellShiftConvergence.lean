-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellSelectedProfiles

/-! # The selected anchor profiles give convergence on each shift slot -/

public section

namespace TiltedIsing.Impl.RG

/-- Absolute anchor summability in pinned coordinates gives absolute
summability on the allowed periods of any word. A bulk slot and the root
slot have one allowed period. -/
theorem sourcedShiftSlot_summable_of_pinned_anchor (Γ : AddSubgroup (ℤ × ℤ)) {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N) (root : Fin (r + 1))
    (pin : (i : Fin (r + 1)) → Fin (a.words i).length)
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ) (κ s : ℝ) (hs : 0 < s)
    (hp : ∀ i, m i ≠ 0 → ∀ y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
      (y (pin i)).2 = 0}, Summable (fun t : ℤ × ℤ =>
      (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (e i) (fun j => (y.val j).2 + t)))) *
        ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2 + t)‖))
    (i : Fin (r + 1)) (β : Fin (a.words i).length → JetLeg)
    (x : Fin (a.words i).length → ℤ × ℤ) :
    Summable (fun γ : SourcedShiftSlot Γ root m i =>
      Real.exp (κ * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (e i) (fun j => x j - γ.val.val)))) * ‖K i β (fun j => x j - γ.val.val)‖) := by
  apply sourcedShiftSlot_summable_of_anchor Γ a root e K κ s _ i β x
  intro i' _ hm β' x'
  let y : {y : Fin (a.words i').length → JetLeg × (ℤ × ℤ) // (y (pin i')).2 = 0} :=
    ⟨fun j => (β' j, x' j - x' (pin i')), sub_self _⟩
  let f (t : ℤ × ℤ) := Real.exp (κ * Real.sqrt (s * planarTupleDiameter
    (Sum.elim (e i') (fun j => (y.val j).2 + t)))) *
    ‖K i' β' (fun j => (y.val j).2 + t)‖
  have hfs : Summable f := by
    refine ((hp i' hm y).mul_left (s ^ 2)).congr (fun t => ?_)
    change (s ^ 2) * ((s ^ 2)⁻¹ * _ * _) = f t
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_mul]
  have hf := (Equiv.addLeft (x' (pin i'))).summable_iff.mpr hfs
  refine hf.congr (fun u => ?_)
  have hpos : (fun j => (y.val j).2 + (x' (pin i') + u)) = fun j => x' j + u := by
    funext j
    change x' j - x' (pin i') + (x' (pin i') + u) = x' j + u
    rw [← add_assoc, sub_add_cancel]
  change f (x' (pin i') + u) = _
  simp only [f, hpos]

end TiltedIsing.Impl.RG
