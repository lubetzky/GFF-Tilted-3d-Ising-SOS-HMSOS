-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionOrbit
import TiltedIsing.Impl.RG.JetKernelOneStepConservation
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-! # The finite cutoff and degree count for the tagged correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- A finite correction cut can be enlarged to contain the whole labelled
binary orbit. This uses its literal branch data and the complete internal
tuple at each pair count. -/
theorem physicalT3_binaryCorrectionOrbit_cutCover
    (F : PhysicalT3PlaneShellCutoff) (full : Fin 6 → JetLeg × Pt)
    (hB : (full 0).1.1.val % 2 = 0) (hW : (full 1).1.1.val % 2 ≠ 0) :
    let D := correctionOrbitDatum full hB hW
    ∃ G : PhysicalT3PlaneShellCutoff,
      F.branch ⊆ G.branch ∧
      (∀ q, F.internal q ⊆ G.internal q) ∧
      (∀ k : CorrectionOrbitIndex,
        (⟨0,(D k).val⟩ : Σ j : ℕ, JetKernelOneStepColorDatum (j+2)) ∈ G.branch) ∧
      (∀ k, correctionOrbitInternal full (D k).property.1 ∈ G.internal (D k).val.pairs) := by
  intro D
  let index (k : CorrectionOrbitIndex) : Σ j : ℕ, JetKernelOneStepColorDatum (j+2) :=
    ⟨0, (D k).val⟩
  let branch := Finset.univ.image index
  let internal (q : ℕ) : Finset (Fin (q+q) → JetLeg × Pt) :=
    if h : q = 1 then {correctionOrbitInternal full h} else ∅
  let G : PhysicalT3PlaneShellCutoff :=
    { F with branch := F.branch ∪ branch, internal := fun q => F.internal q ∪ internal q }
  refine ⟨G, Finset.subset_union_left, fun q => Finset.subset_union_left, ?_, ?_⟩
  · intro k
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  · intro k
    apply Finset.mem_union_right
    change correctionOrbitInternal full (D k).property.1 ∈ internal (D k).val.pairs
    simpa only [internal, dif_pos (D k).property.1] using
      Finset.mem_singleton_self (correctionOrbitInternal full (D k).property.1)

/-- With one quartic and `n` quadratic children, exterior degree four
forces `n` contractions. Each BBF edge then consumes one pair and the
residual determinant has size zero. For a unary tagged quartic the same
count leaves only the carry in this degree. -/
theorem physicalT3_taggedQuartic_pairs_and_residual_of_childDegrees
    {n q : ℕ} (a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+4))
    (tag : Fin (n+1))
    (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    {S : Finset (ForestPair (Fin (n+1)))} (hS : S ∈ wickSpanningTrees) :
    q = n ∧ q - S.toList.length = 0 := by
  have hs : (∑ i, (a.words i).length) = q + q + 4 := by
    simpa using jetKernelOneStep_sum_occurrences a (fun _ => (1 : ℕ))
  have he (i : Fin (n+1)) : (a.words i).length = 2 + (if i = tag then 2 else 0) := by
    rw [hlen]
    split <;> rfl
  simp_rw [he, Finset.sum_add_distrib] at hs
  have hp : q = n := by
    simp at hs
    omega
  have hcard := wickSpanningTrees_card hS
  rw [Finset.length_toList, hp]
  exact ⟨rfl, by simpa using Nat.sub_eq_zero_of_le (show n ≤ S.card by simpa using hcard.ge)⟩

/-- The matrix reciprocal on a finite section has the exact finite
geometric expansion and remainder. Instantiate the insertion by
`C * J.transpose` or by `(J.transpose * C).transpose` for the two colours.
The determinant condition is pointwise in the compensator tag. -/
theorem physicalT3_finiteSection_reciprocal_eq_powers_add_remainder
    {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (z : ℂ) (n : ℕ)
    (hd : (1 + z • M).det ≠ 0) :
    let X := z • M
    (1 + X)⁻¹ =
      (∑ i ∈ Finset.range (n+1), (-X)^i) + (-X)^(n+1) * (1+X)⁻¹ := by
  intro X
  have hg : (∑ i ∈ Finset.range (n+1), (-X)^i) * (1+X) = 1 - (-X)^(n+1) := by
    simpa only [sub_neg_eq_add] using geom_sum_mul_neg (-X) (n+1)
  have hr := congrArg (fun A => A * (1+X)⁻¹) hg
  rw [mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), mul_one, sub_mul, one_mul] at hr
  rw [hr, sub_add_cancel]

end TiltedIsing.Impl.RG.Packet3
