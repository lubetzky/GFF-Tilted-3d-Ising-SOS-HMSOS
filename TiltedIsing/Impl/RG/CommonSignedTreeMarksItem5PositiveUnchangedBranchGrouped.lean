-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchChannel

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAllocationBudget

/-! # Sum the untouched branch columns on the original cutoff -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedColumn

open Item5BranchPlacementLabel (inheritedChildLabelCap_tsum_componentProduct untouchedBranchSeries)

variable {D : KernelChart}

/-- Rooted columns at one fixed arity, source allocation and component
tuple. The actual recursive slot varies with the other coordinates. -/
abbrev FixedAllocationColumn {r m : ℕ} (X : Item5PrimitivePrefix D) (j : ℕ)
    (pivot : (d : JetKernelOneStepColorDatum (r + 2)) → (i : Fin (r + 2)) →
      Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (c : Fin (r + 2) → Item5InputComponent) :=
  Σ d : JetKernelOneStepColorDatum (r + 2), Σ π : Equiv.Perm (Fin d.external),
    Σ h : ChannelIx d.family,
    Σ z : ((i : Fin (r + 2)) → Item5ChildAllocation (L := JetLeg) d.family (pivot d) owner i),
    Σ x : {x : Fin (r + 2) → Pt // x (owner 0) = 0},
    (((Item5UntouchedBranchLabel.rootedEquiv (u := 0) (pivot d)).symm
      (⟨π, owner, h, c, z, x⟩ : Item5UntouchedRootedLabel d.family m (pivot d))).children X j d).Ix

/-- Group the full rooted columns by their arity, allocation and
component tuple. Each column appears once. -/
def groupedEquiv (X : Item5PrimitivePrefix D) (j m : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length) :
    (Σ r : ℕ, Σ owner : Fin (m + 1) → Fin (r + 2), Σ c : Fin (r + 2) → Item5InputComponent,
      FixedAllocationColumn X j (pivot r) owner c) ≃ Item5UntouchedRootedColumn X j m pivot where
  toFun := fun ⟨r, owner, c, d, π, h, z, x, a⟩ => ⟨r, d, ⟨π, owner, h, c, z, x⟩, a⟩
  invFun := fun ⟨r, d, ⟨π, owner, h, c, z, x⟩, a⟩ => ⟨r, owner, c, d, π, h, z, x, a⟩
  left_inv := by rintro ⟨r, owner, c, d, π, h, z, x, a⟩; rfl
  right_inv := by rintro ⟨r, d, ⟨π, owner, h, c, z, x⟩, a⟩; rfl

/-- The original-cutoff envelope follows by summing envelopes at each
fixed arity, ordered allocation and component tuple. This transport
holds on every tag restriction with exactly the same cutoff. -/
theorem original_env_of_fixedAllocation (X : Item5PrimitivePrefix D) (j m : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ)
    (cap : ∀ r, (Fin (m + 1) → Fin (r + 2)) → (Fin (r + 2) → Item5InputComponent) → ENNReal)
    (h : ∀ r owner c, Env
      (fun u p => row F w κ b s t u (groupedEquiv X j m pivot ⟨r, owner, c, p⟩))
      (cap r owner c)) :
    Env (item5RelativeOccurrenceRow (X.unchangedWickAddresses j false)
      (X.unchangedWickTransport j m) F w κ b s t) (∑' r, ∑' owner, ∑' c, cap r owner c) := by
  choose B hB hsum using h
  let E := groupedEquiv X j m pivot
  let J := Σ r : ℕ, Σ owner : Fin (m + 1) → Fin (r + 2), Σ c : Fin (r + 2) → Item5InputComponent,
    FixedAllocationColumn X j (pivot r) owner c
  let majorant (p : J) := B p.1 p.2.1 p.2.2.1 p.2.2.2
  have hsum' : (∑' p, majorant p) ≤ ∑' r, ∑' owner, ∑' c, cap r owner c := by
    simp only [majorant, J]
    rw [ENNReal.tsum_sigma']
    apply ENNReal.tsum_le_tsum
    intro r
    rw [ENNReal.tsum_sigma']
    apply ENNReal.tsum_le_tsum
    intro owner
    rw [ENNReal.tsum_sigma']
    exact ENNReal.tsum_le_tsum (hsum r owner)
  apply original_env_of_rooted X j m pivot F w κ b s t
  refine ⟨fun p => majorant (E.symm p), ?_, (E.symm.tsum_eq majorant).trans_le hsum'⟩
  intro u p
  have hp (q : J) : row F w κ b s t u (E q) ≤ majorant q := by
    rcases q with ⟨r, owner, c, v⟩
    exact hB r owner c u v
  exact (congrArg (row F w κ b s t u) (E.apply_symm_apply p)).symm.le.trans (hp (E.symm p))

/-- The color-level product cap, once proved on each complete allocation,
sums to the untouched series on the original cutoff. The child array
for each component uses the actual ordinary tag choice. -/
theorem original_env_of_fixedAllocation_products (X : Item5PrimitivePrefix D) (j m : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length)
    (word : SourceWord) (hw : word.length = m + 1) (lam : ℝ) (tag : Bool)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ)
    (A : ∀ r, (Fin (m + 1) → Fin (r + 2)) → Bool → Fin (r + 2) → Item5InputComponent → ENNReal) :
    let coef r (owner : Fin (m + 1) → Fin (r + 2)) :=
      ENNReal.ofReal (item5InheritedAllocationFactor word (owner ∘ Fin.cast hw)) *
        ENNReal.ofReal (4 / (((r + 1 + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) *
          lam ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 1 + 1))
    let cap r (owner : Fin (m + 1) → Fin (r + 2)) (c : Fin (r + 2) → Item5InputComponent) :=
      coef r owner * if tag then ∑ p, ∏ i, A r owner (i == p) i (c i)
        else ∏ i, A r owner false i (c i)
    (∀ r owner c, Env (fun u p => row F w κ b s t u (groupedEquiv X j m pivot ⟨r, owner, c, p⟩))
      (cap r owner c)) →
    Env (item5RelativeOccurrenceRow (X.unchangedWickAddresses j false)
      (X.unchangedWickTransport j m) F w κ b s t)
      (untouchedBranchSeries word hw lam tag
        (fun r owner tag i => ∑ c ∈ Item5InputComponent.all, A r owner tag i c)) := by
  intro coef cap h
  refine (original_env_of_fixedAllocation X j m pivot F w κ b s t cap h).of_le
    (fun _ _ => le_rfl) (le_of_eq ?_)
  unfold untouchedBranchSeries
  apply tsum_congr
  intro r
  apply tsum_congr
  intro owner
  simp only [cap, ENNReal.tsum_mul_left]
  congr 1
  cases tag
  · exact inheritedChildLabelCap_tsum_componentProduct (A r owner) (fun _ => false)
  · change (∑' c : Fin (r + 2) → Item5InputComponent, ∑ p, ∏ i, A r owner (i == p) i (c i)) =
      ∑ p, ∏ i, ∑ c ∈ Item5InputComponent.all, A r owner (i == p) i c
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    exact Finset.sum_congr rfl fun p _ =>
      inheritedChildLabelCap_tsum_componentProduct (A r owner) (fun i => i == p)

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedColumn
