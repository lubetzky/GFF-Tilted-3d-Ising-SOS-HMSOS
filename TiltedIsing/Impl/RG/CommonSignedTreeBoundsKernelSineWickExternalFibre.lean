-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickGroupedSum
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickRetainedMass

import Mathlib.Tactic

/-! # Complete labels and retained positions on the signed Wick fibres -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

variable {r q n : ℕ}
variable {d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1))}

/-- The centered fibre retains the full leg word and the original
positions of all external occurrences for every displacement choice. -/
theorem wickSineSpatialSupportEquiv_symm_labels_external
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (y : (i : Fin (r + 1)) →
      {y : {y : Fin (d.words i).length → JetLeg × Pt //
        (y (wickSinePivot L pivot i)).2 = 0} // wickSineRelativeCenter (L i) y.val})
    (b : (i : Fin (r + 1)) → wickSineChoice (L i))
    (x : {x : Fin (r + 1) → Pt // x root = 0}) :
    let e := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root (wickSinePivot L pivot)
    let z := (e.symm (fun i => (y i).val, x)).val
    let z' := ((wickSineSpatialSupportEquiv L root pivot).symm (y, b, x)).val.val
    (fun i => (z' i).1) = (fun i => (z i).1) ∧
      ∀ j : Fin (n + 1), z' (Fin.natAdd (q + q) j) = z (Fin.natAdd (q + q) j) := by
  intro e z z'
  have h := wickSineSpatialSupportEquiv_symm_sites L root pivot y b x
  dsimp only at h
  change z' = _ at h
  constructor
  · funext i
    rw [h]
    rfl
  · exact wickSineSpatialSupportEquiv_symm_retained d L root pivot y b x

/-- Exact signed transport for a test on the full leg word and the
retained positions. A retained-site condition and a fixed sampler are
both constant on the finite displacement fibre, so they multiply the
signed fibre sum as a whole. -/
theorem wickSineSpatialSupport_tsum_test_eq_grouped
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1))) :
    let k := wickSinePivot L pivot
    let e := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root k
    let Z := {z : Fin (q + q + (n + 1)) → JetLeg × Pt //
      (z ((d.words root).get (k root))).2 = 0}
    let Y := (i : Fin (r + 1)) → {y : {y : Fin (d.words i).length → JetLeg × Pt //
      (y (k i)).2 = 0} // wickSineRelativeCenter (L i) y.val}
    let X := {x : Fin (r + 1) → Pt // x root = 0}
    let S (z : Z) := ∀ i, wickSineRelativeSupport (L i) ((e z).1 i).val
    let hpin' := wickSinePivot_get_of_retained d L pivot root 0 hpin
    let out (z : Z) : RGAnchoredPositionTuple n :=
      ⟨fun i => (z.val (Fin.natAdd (q + q) i)).2, by
        exact (congrArg (fun j => (z.val j).2) hpin').symm.trans z.property⟩
    let labels (z : Z) : Fin (q + q + (n + 1)) → JetLeg := fun i => (z.val i).1
    let Q (u : Y × X) : Z := e.symm ((fun i => (u.1 i).val), u.2)
    ∀ (A : Z → ℂ) (f : (Fin (q + q + (n + 1)) → JetLeg) → RGAnchoredPositionTuple n → ℂ),
      Summable (fun z => f (labels z) (out z) * A z) →
      (∀ z, ¬ S z → f (labels z) (out z) * A z = 0) →
      (∑' z, f (labels z) (out z) * A z) =
        ∑' u : Y × X, f (labels (Q u)) (out (Q u)) *
          ∑ b : (i : Fin (r + 1)) → wickSineChoice (L i),
            A (((wickSineSpatialSupportEquiv L root pivot).symm (u.1, b, u.2)).val) := by
  intro k e Z Y X S hpin' out labels Q A f hA hzero
  rw [wickSineSpatialSupport_tsum_eq_grouped d L root pivot _ hA hzero]
  apply tsum_congr
  intro u
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  let z' := ((wickSineSpatialSupportEquiv L root pivot).symm (u.1, b, u.2)).val
  have h := wickSineSpatialSupportEquiv_symm_labels_external L root pivot u.1 b u.2
  change labels z' = labels (Q u) ∧
    ∀ j : Fin (n + 1), z'.val (Fin.natAdd (q + q) j) = (Q u).val (Fin.natAdd (q + q) j) at h
  have hx : out z' = out (Q u) :=
    Subtype.ext (funext fun i => congrArg Prod.snd (h.2 i))
  change f (labels z') (out z') * A z' = f (labels (Q u)) (out (Q u)) * A z'
  rw [h.1, hx]

/-- The anchored complete word with fixed external data has exactly
the original internal-label and internal-position carrier. -/
noncomputable def wickInternalEquivPinned {c n : ℕ}
    (a : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) :
    (Fin c → JetLeg × Pt) ≃
      {z : Fin (c + (n + 1)) → JetLeg × Pt //
        ∀ j, z (Fin.natAdd c j) = (a j, x.val j)} where
  toFun z := ⟨Fin.append z (fun j => (a j, x.val j)), fun j => Fin.append_right _ _ j⟩
  invFun z i := z.val (Fin.castAdd _ i)
  left_inv z := by
    funext i
    change Fin.append z (fun j => (a j, x.val j)) (Fin.castAdd (n + 1) i) = z i
    exact Fin.append_left _ _ _
  right_inv z := by
    apply Subtype.ext
    funext j
    change Fin.append (fun i : Fin c => z.val (Fin.castAdd _ i))
      (fun i => (a i, x.val i)) j = z.val j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]
    · rw [Fin.append_right, z.property]

/-- The coefficient with fixed external arguments is the restriction
of the complete anchored sum to those precise retained labels and sites. -/
theorem wickInternal_tsum_eq_pinned {c n : ℕ}
    (a : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n)
    (A : (Fin (c + (n + 1)) → JetLeg × Pt) → ℂ)
    (k : Fin (c + (n + 1))) (hk : k = Fin.natAdd c (0 : Fin (n + 1))) :
    let Z := {z : Fin (c + (n + 1)) → JetLeg × Pt // (z k).2 = 0}
    (∑' z : Fin c → JetLeg × Pt, A (Fin.append z (fun i => (a i, x.val i)))) =
      ∑' z : Z, if ∀ j, z.val (Fin.natAdd c j) = (a j, x.val j) then A z.val else 0 := by
  subst k
  intro Z
  let S : Set Z := {z | ∀ j, z.val (Fin.natAdd c j) = (a j, x.val j)}
  let e : {z : Fin (c + (n + 1)) → JetLeg × Pt //
        ∀ j, z (Fin.natAdd c j) = (a j, x.val j)} ≃ S :=
    { toFun := fun z => ⟨⟨z.val, (congrArg Prod.snd (z.property 0)).trans x.property⟩, z.property⟩
      invFun := fun z => ⟨z.val.val, z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := ((wickInternalEquivPinned a x).trans e).tsum_eq (fun z => A z.val.val)
  calc
    _ = ∑' z : S, A z.val.val := h
    _ = _ := ?_
  rw [tsum_subtype S (fun z => A z.val)]
  apply tsum_congr
  intro z
  simp only [Set.indicator, S, Set.mem_ofPred_eq]

end TiltedIsing.Impl.RG.Packet3
