-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshSourcedChild
public import TiltedIsing.Impl.RG.RouteBFieldColor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthArityCount

/-! # The fresh child colour count with a degree allowance -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Count the Wick colours, histories and exterior permutations at a
fixed positive-field birth allocation. Sourced children use their tested
cutoff covers with the original occurrence tests. Source-free children
use their complete ordinary degree and label arrays. -/
theorem packet9_fieldBirthColor_count_of_coverMass {r m : ℕ} (hr : 2 ≤ r + 1)
    (word : SourceWord) (hw : word.length = m)
    (owner : Fin m → Fin (r + 1)) (U : Fin (r + 1) → SourceWord → Raw)
    (A : Fin m → CoefficientRgEdge → ℂ)
    (ordinary : (i : Fin (r + 1)) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
    {κ b s c₁ cΓ a : ℝ} (ζ : ℂ) (hb : 0 < b) (hs : 0 < s)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0) (ha : 0 ≤ a)
    (hreserve : a * (1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ / ‖ζ‖) / b)) ≤ 1)
    (B : Fin (r + 1) → ENNReal) (hB : ∀ i, B i < ⊤)
    (hOrd : ∀ i ∉ Set.range owner, (∑' n, ∑ l, ordinary i n l) ≤ B i)
    (hTest : ∀ i ∈ Set.range owner, packet9TestedPositiveCoverMass (U i)
      (fun j => A (item5AllocationSlotsEquiv owner i j).val) κ b s ≤ B i) :
    let M := packet9AllocatedCoverLabelMass owner U A ordinary κ b s
    let alloc := owner ∘ Fin.cast hw
    (∑' d : JetKernelOneStepColorDatum (r + 1),
      (∑ _ : Equiv.Perm (Fin d.external), ∑ _ : ChannelIx d.family,
        ENNReal.ofReal (item5InheritedColorFactor d word alloc b s (c₁ / ‖ζ‖) (cΓ / ‖ζ‖) ζ)) *
        ∏ i, ENNReal.ofReal (a ^ (d.degree i + 2)) * ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then M i (d.degree i) l else 0) ≤
      ENNReal.ofReal (item5InheritedAllocationFactor word alloc) *
        (ENNReal.ofReal (4 / (((r + 1 : ℕ) : ℝ) * r) * (c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ (r + 1)) *
          ∏ i, B i) := by
  intro M alloc
  have hn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have hM (i : Fin (r + 1)) : (∑' n, ∑ l, M i n l) ≤ B i := by
    rw [packet9_tsum_allocatedCoverLabelMass]
    split_ifs with hi
    · exact hTest i hi
    · exact hOrd i hi
  have hratio : (c₁ / ‖ζ‖) / (cΓ / ‖ζ‖) = c₁ / cΓ := by
    field_simp [hn.ne', hcΓ.ne']
  have hcount := item5_rootedBirth_arity_le_of_labelMass hr word alloc ζ hb hs
    (div_nonneg hc₁ hn.le) (div_pos hcΓ hn) hζ ha hreserve M
    (fun i => (hM i).trans_lt (hB i))
  rw [hratio] at hcount
  exact hcount.trans (mul_le_mul_right
    (mul_le_mul_right (Finset.prod_le_prod fun i _ => hM i) _) _)

end TiltedIsing.Impl.RG.Weak51
end
