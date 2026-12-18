-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredColorFiber
public import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass

/-! # Color partitions for unpinned and pinned source input masses -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators

/-- A complete occurrence word belongs to exactly one color sector.
An absolutely summable mass can use any position carrier, including the
unrestricted marked child or a pinned ordinary child. Summing over colors
recovers the original mass (eq. (5.13) [`eq:infrared-endpoint-norm`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGWordColorMass_partition {Z : Type*} {n : ℕ}
    (labels : Z → Fin n → JetLeg) (F : Z → ℝ)
    (hn : ∀ z, 0 ≤ F z) (hs : Summable F) :
    let mask (b : Fin n → Bool) (z : Z) :=
      if jetKernelOneStepWordColorMask b (labels z) then F z else 0
    (∀ b, Summable (mask b)) ∧ (∑ b, ∑' z, mask b z) = ∑' z, F z := by
  classical
  intro mask
  have hm (b : Fin n → Bool) : Summable (mask b) := by
    apply hs.of_nonneg_of_le
    · intro z
      by_cases h : jetKernelOneStepWordColorMask b (labels z) <;> simp [mask, h, hn]
    · intro z
      by_cases h : jetKernelOneStepWordColorMask b (labels z) <;> simp [mask, h, hn]
  refine ⟨hm, ?_⟩
  rw [← Summable.tsum_finsetSum (fun b _ => hm b)]
  apply tsum_congr
  intro z
  simp only [mask, jetKernelOneStepWordColorMask_iff]
  simp

/-- The complete-word color partition applies across all vertices, even
when one factor uses an unpinned mass and the others use pinned masses.
The product has no extra color multiplicity (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGWordColorMass_product_partition {r : ℕ}
    (n : Fin r → ℕ) (Z : Fin r → Type*)
    (labels : (i : Fin r) → Z i → Fin (n i) → JetLeg)
    (F : (i : Fin r) → Z i → ℝ)
    (hn : ∀ i z, 0 ≤ F i z) (hs : ∀ i, Summable (F i)) :
    (∑ b : (i : Fin r) → Fin (n i) → Bool,
      ∏ i, ∑' z, if jetKernelOneStepWordColorMask (b i) (labels i z) then F i z else 0) =
      ∏ i, ∑' z, F i z := by
  classical
  let mass (i : Fin r) (b : Fin (n i) → Bool) :=
    ∑' z, if jetKernelOneStepWordColorMask b (labels i z) then F i z else 0
  change (∑ b : (i : Fin r) → Fin (n i) → Bool, ∏ i, mass i (b i)) = _
  refine (Fintype.prod_sum mass).symm.trans ?_
  exact Finset.prod_congr rfl fun i _ =>
    (sourceRGWordColorMass_partition (labels i) (F i) (hn i) (hs i)).2

end TiltedIsing.Impl.RG
