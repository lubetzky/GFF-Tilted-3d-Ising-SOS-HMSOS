-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedChildCover
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedRequestMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryChildSlices

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedInitialPath
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickChildSlices
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import Mathlib.Tactic

/-! # The ordinary predecessor mass on a mixed branch's field pivot -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5OrdinaryRow

/-- The normalized mass at one selected field degree and any Wick pivot
is part of the joined ordinary predecessor mass. The label and pivot
reindexing charges neither an exterior permutation nor a pivot choice. -/
theorem normalized_pinned_mass_le {n : ℕ} (hn : n ≠ 0)
    (A : (Fin (n + 1) → JetLeg) → (Fin (n + 1) → Pt) → ENNReal)
    (hA : ∀ l x (v : Pt), A l (fun k => x k + v) = A l x)
    (B : Item5OrdinaryRow → ENNReal)
    (hB : ∀ l (x : RGAnchoredPositionTuple n), A l x.val ≤ B ⟨n, l, x⟩)
    (pivot : Fin (n + 1)) (κ b s : ℝ) (hs : 0 < s) :
    (∑' y : {y : Fin (n + 1) → JetLeg × Pt // (y pivot).2 = 0},
      let l := Prod.fst ∘ y.val
      let x := Prod.snd ∘ y.val
      ENNReal.ofReal (b ^ (n + 1) / (n + 1).factorial *
        s ^ (-engineeringDimension (n + 1) 0) * s ^ jetWordOrder l) *
        (ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) * A l x)) ≤
      mass B κ b s s := by
  let M := {y : Fin (n + 1) → JetLeg × Pt // (y pivot).2 = 0}
  let f (y : M) :=
    let l := Prod.fst ∘ y.val
    let x := Prod.snd ∘ y.val
    ENNReal.ofReal (b ^ (n + 1) / (n + 1).factorial *
      s ^ (-engineeringDimension (n + 1) 0) * s ^ jetWordOrder l) *
      (ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) * A l x)
  let e := wickChildPinnedLabelsEquiv pivot
  let E (v : (Fin (n + 1) → JetLeg) × RGAnchoredPositionTuple n) : Item5OrdinaryRow :=
    ⟨n, v⟩
  have hE : Function.Injective E := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  let g (v : Item5OrdinaryRow) := if v.1 = 0 then 0 else v.weight κ b s s * B v
  change (∑' y, f y) ≤ ∑' v, g v
  rw [← e.tsum_eq f]
  refine (ENNReal.tsum_le_tsum (g := g ∘ E) ?_).trans
    (ENNReal.tsum_comp_le_tsum_of_injective hE g)
  rintro ⟨l, x⟩
  let y := fun i => x.val i - x.val pivot
  have hy : wickSpatialLength (wickSpatialSites s y) =
      wickSpatialLength (wickSpatialSites s x.val) := by
    simpa only [y, sub_eq_add_neg] using wickSpatialLength_sites_translate s x.val (-x.val pivot)
  have ha : A l y = A l x.val := by simpa only [y, sub_eq_add_neg] using hA l x.val (-x.val pivot)
  have hdim : -engineeringDimension (n + 1) 0 = ((n + 1 : ℕ) : ℝ) / 2 - 2 := by
    unfold engineeringDimension
    push_cast
    ring
  have hfac : (0 : ℝ) ≤ ((n + 1).factorial : ℝ)⁻¹ := by positivity
  have hinv : ENNReal.ofReal (((n + 1).factorial : ℝ)⁻¹) =
      ((n + 1).factorial : ENNReal)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.factorial_pos (n + 1))]
    simp
  have hw : ENNReal.ofReal (b ^ (n + 1) / (n + 1).factorial *
      s ^ (-engineeringDimension (n + 1) 0) * s ^ jetWordOrder l) *
      ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s y))) =
      (E (l, x)).weight κ b s s := by
    rw [hdim, hy, ENNReal.ofReal_mul' (pow_nonneg hs.le _), mul_assoc,
      ← ENNReal.ofReal_mul (pow_nonneg hs.le _)]
    unfold weight
    change ENNReal.ofReal _ * _ =
      (ENNReal.ofReal _ * ((n + 1).factorial : ENNReal)⁻¹) * _
    congr 1
    rw [← hinv, ← ENNReal.ofReal_mul' hfac]
    congr 1
    simp only [E, div_eq_mul_inv]
    ac_rfl
  change ENNReal.ofReal (b ^ (n + 1) / (n + 1).factorial *
    s ^ (-engineeringDimension (n + 1) 0) * s ^ jetWordOrder l) *
      (ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s y))) * A l y) ≤
    if n = 0 then 0 else (E (l, x)).weight κ b s s * B ⟨n, l, x⟩
  rw [← mul_assoc, hw, ha, ite_eq_right hn]
  exact mul_le_mul_right (hB l x) _

end Item5OrdinaryRow

/-- An empty allocation in a mixed branch has a placement-uniform
ordinary envelope at its own Wick pivot. The single ordinary predecessor
mass pays the normalized full label and position sum on this cutoff. -/
theorem item5_rootedBranch_emptyOrdinary_envelope_of_mass
    {r q n m : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1))
    (hi : item5AllocationSlots owner i = []) (hdegree : 2 ≤ (a.words i).length)
    (A : Item5RemainderSlot → ENNReal)
    (hA : ∀ d l x (v : Pt), A ⟨[], d, l, fun k => x k + v⟩ = A ⟨[], d, l, x⟩)
    (κ b s : ℝ) (hs : 0 < s) {cap : ENNReal}
    (hmass : Item5OrdinaryRow.mass (fun p => A p.slot) κ b s s ≤ cap) :
    ∃ B : Item5ChildAllocation (L := JetLeg) a pivot owner i → ENNReal,
      (∑' y, B y) ≤ cap ∧
      ∀ (u : Pt) (z : (k : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner k)
        (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}),
      let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
      let e := List.ofFn p.2.val
      let f := fun k : Fin e.length => owner (Fin.cast List.length_ofFn k)
      let S := item5RootedBranchChildRequest a pivot owner u z x i
      let engineering := ENNReal.ofReal (b ^ S.degree / S.degree.factorial *
        s ^ (-engineeringDimension S.degree S.word.length) * s ^ jetWordOrder S.legs)
      let cover := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
        (item5ChildSites a s (Prod.snd ∘ p.1) (anchor ∘ e.get) f i)))
      engineering * (cover * A S) ≤ B (z i) := by
  let I := Item5ChildAllocation (L := JetLeg) a pivot owner i
  let P := {y : Fin (a.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0}
  let funMass {d : ℕ} (v : Fin d → JetLeg × Pt) :=
    let l := Prod.fst ∘ v
    let x := Prod.snd ∘ v
    ENNReal.ofReal (b ^ d / d.factorial * s ^ (-engineeringDimension d 0) * s ^ jetWordOrder l) *
      (ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) * A ⟨[], d, l, x⟩)
  let G (v : P) := funMass v.val
  have hf : Function.Injective (fun y : I => (y.1 : P)) := by
    rintro ⟨y, f⟩ ⟨y', f'⟩ h
    refine Prod.ext h ?_
    funext k
    have hk : k ∈ item5AllocationSlots owner i := item5AllocationSlots_mem owner i k
    rw [hi] at hk
    exact (List.not_mem_nil hk).elim
  refine ⟨fun y => G y.1, ?_, ?_⟩
  · refine (ENNReal.tsum_comp_le_tsum_of_injective hf G).trans ?_
    refine le_trans ?_ hmass
    change (∑' v : P, funMass v.val) ≤ _
    have hsum (d : ℕ) (hd : 2 ≤ d) (piv : Fin d) :
        (∑' v : {y : Fin d → JetLeg × Pt // (y piv).2 = 0}, funMass v.val) ≤
          Item5OrdinaryRow.mass (fun p => A p.slot) κ b s s := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      exact Item5OrdinaryRow.normalized_pinned_mass_le (by omega : k ≠ 0)
        (fun l x => A ⟨[], k + 1, l, x⟩) (hA (k + 1)) (fun p => A p.slot)
        (fun _ _ => le_rfl) piv κ b s hs
    exact hsum _ hdegree (pivot i)
  · intro u z x p e f S engineering cover
    let y := (z i).1.val
    let l := Prod.fst ∘ y
    let v := Prod.snd ∘ y
    let base := item5BranchAbsolutePivot u z x i
    have hS : S = ⟨[], (a.words i).length, l, fun k => v k + base⟩ := by
      unfold S item5RootedBranchChildRequest
      rw [hi, List.map_nil]
      rfl
    have hcov : item5ChildSites a s (Prod.snd ∘ p.1) (anchor ∘ e.get) f i =
        wickSpatialSites s S.endpointPositions := item5_rootedBranch_childCover_eq a pivot owner u z x i s
    have hcover : cover = ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) := by
      unfold cover
      rw [hcov, hS, Item5RemainderSlot.endpointPositions_nil]
      exact congrArg (fun t : ℝ => ENNReal.ofReal (Real.exp (κ * t)))
        (wickSpatialLength_sites_translate s v base)
    have hmass' : A S = A ⟨[], (a.words i).length, l, v⟩ :=
      (congrArg A hS).trans (hA _ l v base)
    unfold engineering
    rw [hcover, hmass', hS]
    exact le_rfl

end TiltedIsing.Impl.RG.Packet3
