-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesFlavorCounting
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointDiameter
import Mathlib.Tactic

/-! # Rooted ordered sums from the anchored support norm

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Positive support weights survive the
ordered presentation count. Root labels are summed, as required by the
endpoint norm, and their finite multiplicity is made explicit.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Replacing a prescribed root position by the sum over its four labels
keeps the actual support and every spatial weight. -/
theorem initialEndpoint_positionRoot_tuple_tsum_le (k : ℕ) (root : ℤ × ℤ)
    (B : Finset FieldOccurrence → ℝ≥0∞) :
    (∑' v : Fin (k + 1) → FieldOccurrence,
      if Function.Injective v ∧ (v 0).2 = root then B (Finset.univ.image v) else 0) ≤
      (Nat.factorial (k + 1) : ℝ≥0∞) *
        ∑' S : Finset FieldOccurrence, if S.card = k + 1 then
          ∑' α : Fin 4, if (α,root) ∈ S then B S else 0 else 0 := by
  calc
    _ ≤ ∑' v : Fin (k + 1) → FieldOccurrence,
        if Function.Injective v then
          ∑' α : Fin 4, if (α,root) ∈ Finset.univ.image v then B (Finset.univ.image v) else 0
        else 0 := by
      apply ENNReal.tsum_le_tsum
      intro v
      by_cases hi : Function.Injective v
      · by_cases hr : (v 0).2 = root
        · have hm : ((v 0).1,root) ∈ Finset.univ.image v :=
            Finset.mem_image.mpr ⟨0, Finset.mem_univ _, Prod.ext rfl hr⟩
          simpa only [hi, hr, and_self, ite_true, hm] using
            ENNReal.le_tsum (f := fun α : Fin 4 => if (α,root) ∈ Finset.univ.image v then
              B (Finset.univ.image v) else 0) (v 0).1
        · simp [hr]
      · simp [hi]
    _ = _ := by
      have h := initialEndpoint_injectiveTuple_tsum (X := FieldOccurrence) (k + 1)
        (fun S => ∑' α : Fin 4, if (α,root) ∈ S then B S else 0)
      convert h using 1
      apply tsum_congr
      intro v
      have he : @Finset.image (Fin (k + 1)) FieldOccurrence inferInstance v Finset.univ =
          @Finset.image (Fin (k + 1)) FieldOccurrence (Classical.decEq FieldOccurrence) v Finset.univ := by
        ext y
        simp
      rw [← he]
      split_ifs with hi
      · apply tsum_congr
        intro α
        split_ifs <;> congr 1
      · rfl

/-- A degree sector of the rooted support sum is bounded by four times
the full anchored norm. Its arbitrary positive spatial weight is retained. -/
theorem initialEndpoint_supportRoot_sector_le
    (K : Finset FieldOccurrence → ℂ) (a c : {x : ℝ // 0 < x})
    (root : ℤ × ℤ) (n : ℕ) :
    (∑' S : Finset FieldOccurrence, if S.card = n then
      ∑' α : Fin 4, if (α,root) ∈ S then
        ENNReal.ofReal (‖K S‖ * c.val ^ S.card * Real.exp (a.val * anchoredTreeLength S))
        else 0 else 0) ≤ 4 * anchoredKernelNorm K a c := by
  calc
    _ ≤ ∑' S : Finset FieldOccurrence, ∑' α : Fin 4, if (α,root) ∈ S then
        ENNReal.ofReal (‖K S‖ * c.val ^ S.card * Real.exp (a.val * anchoredTreeLength S))
        else 0 := by
      apply ENNReal.tsum_le_tsum
      intro S
      split_ifs <;> simp
    _ = ∑' α : Fin 4, ∑' S : Finset FieldOccurrence, if (α,root) ∈ S then
        ENNReal.ofReal (‖K S‖ * c.val ^ S.card * Real.exp (a.val * anchoredTreeLength S))
        else 0 := ENNReal.tsum_comm
    _ ≤ ∑' _ : Fin 4, anchoredKernelNorm K a c := by
      apply ENNReal.tsum_le_tsum
      intro α
      exact le_iSup (fun x : FieldOccurrence => ∑' S : Finset FieldOccurrence,
        if x ∈ S then ENNReal.ofReal
          (‖K S‖ * c.val ^ S.card * Real.exp (a.val * anchoredTreeLength S)) else 0) (α,root)
    _ = _ := by simp [tsum_fintype, nsmul_eq_mul]

end TiltedIsing.Impl.RG

/-!
## Statement — internal SupportNorm helpers

These declarations are internal proof ingredients for the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. They are not the endpoint-verification source node.

Verbatim statements:

```lean
theorem initialEndpoint_positionRoot_tuple_tsum_le (k : ℕ) (root : ℤ × ℤ)
    (B : Finset FieldOccurrence → ℝ≥0∞) :
    (∑' v : Fin (k + 1) → FieldOccurrence,
      if Function.Injective v ∧ (v 0).2 = root then B (Finset.univ.image v) else 0) ≤
      (Nat.factorial (k + 1) : ℝ≥0∞) *
        ∑' S : Finset FieldOccurrence, if S.card = k + 1 then
          ∑' α : Fin 4, if (α,root) ∈ S then B S else 0 else 0

theorem initialEndpoint_supportRoot_sector_le
    (K : Finset FieldOccurrence → ℂ) (a c : {x : ℝ // 0 < x})
    (root : ℤ × ℤ) (n : ℕ) :
    (∑' S : Finset FieldOccurrence, if S.card = n then
      ∑' α : Fin 4, if (α,root) ∈ S then
        ENNReal.ofReal (‖K S‖ * c.val ^ S.card * Real.exp (a.val * anchoredTreeLength S))
        else 0 else 0) ≤ 4 * anchoredKernelNorm K a c
```

- The fixed physical root position retains the finite sum over its four possible labels.
- B may include all original positive spatial and degree weights.
- The degree-sector estimate is bounded by four times the original anchored norm, with its full positive weight.
-/
