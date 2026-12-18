-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBFieldInheritedCover
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedGroupedCutoff

/-! # The inherited columns in colour-count order -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

private theorem tsum_dependentColumn_reorder {D U X : Type} {P H Z : D → Type}
    [∀ d, Fintype (P d)] [∀ d, Fintype (H d)]
    (W : ∀ d, P d → H d → Z d → X → Type) (O : ENNReal)
    (f : (Σ d, Σ p, Σ h, Σ z, Σ x, W d p h z x) → U → ENNReal)
    (g : ∀ d p h, U → ∀ z x, W d p h z x → ENNReal)
    (e : ∀ d p h u z x w, f ⟨d,p,h,z,x,w⟩ u = g d p h u z x w) :
    O * (∑' v, ∑' u, f v u) =
      ∑' d, ∑ p, ∑ h, O * ∑' u, ∑' z, ∑' x, ∑' w, g d p h u z x w := by
  rw [ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun d => ?_
  rw [ENNReal.tsum_sigma', tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ENNReal.tsum_sigma', tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => congrArg (O * ·) ?_
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_sigma', e]

private theorem packet9_inheritedGroupedEquiv_val {D : KernelChart} {m r : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (pivot : ∀ (n : ℕ) (d : JetKernelOneStepColorDatum (n + 2)) i, Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (c : Fin (r + 2) → Item5InputComponent)
    (k : Fin (r + 2))
    (d : JetKernelOneStepColorDatum (r + 2)) (π : Equiv.Perm (Fin d.external)) (h : ChannelIx d.family)
    (z : ∀ i, Item5ChildAllocation (L := JetLeg) d.family (pivot r d) owner i)
    (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}) :
    let v : Item5BranchRootedLabel d.family m (pivot r d) := ⟨π,owner,h,⟨c,.inl k⟩,z,x⟩
    ∀ w : (childFamily X Y j d ((rootedEquiv (u := 0) (pivot r d)).symm v)).Ix,
      (inheritedGroupedEquiv X Y j m pivot ⟨r,owner,c,k,d,π,h,z,x,w⟩).val =
        ⟨r,d,v,w⟩ := by
  intro v w
  rfl

section
variable {D : KernelChart} {m r : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (pivot : ∀ (n : ℕ) (d : JetKernelOneStepColorDatum (n + 2)) i, Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (c : Fin (r + 2) → Item5InputComponent)
    (k : Fin (r + 2)) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (R : Pt → (Σ a : Item5RelativeSourceSlot m, (X.sourceWickAddresses Y j false (a.atAnchor 0)).Ix) → ENNReal)

/-- The occurrences after fixing the colour, channel and placement. -/
noncomputable abbrev Packet9InheritedCountedColumnIndex (d : JetKernelOneStepColorDatum (r + 2)) (π : Equiv.Perm (Fin d.external))
    (h : ChannelIx d.family)
    (z : ∀ i, Item5ChildAllocation (L := JetLeg) d.family (pivot r d) owner i)
    (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}) :=
  (childFamily X Y j d ((rootedEquiv (u := 0) (pivot r d)).symm
    (⟨π,owner,h,⟨c,.inl k⟩,z,x⟩ : Item5BranchRootedLabel d.family m (pivot r d)))).Ix

variable (d : JetKernelOneStepColorDatum (r + 2)) (π : Equiv.Perm (Fin d.external))
    (h : ChannelIx d.family) (u : Pt)
    (z : ∀ i, Item5ChildAllocation (L := JetLeg) d.family (pivot r d) owner i)
    (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0})
    (w : Packet9InheritedCountedColumnIndex X Y j pivot owner c k d π h z x)

/-- The same column with the ordered tests at the restored edges. -/
@[expose] noncomputable def packet9InheritedCountedColumnMass : ENNReal :=
  let p := (item5PinnedBranchEquiv d.family (pivot r d) owner u).symm (z,x)
  let v : Item5BranchRootedLabel d.family m (pivot r d) := ⟨π,owner,h,⟨c,.inl k⟩,z,x⟩
  let a := (rootedEquiv (u := 0) (pivot r d)).symm v
  R u (originalColumn X Y j d a w) * ∏ i, ‖A i (p.2.val i)‖ₑ

/-- Restore the edges without transporting the dependent channel index. -/
theorem packet9_inheritedGroupedColumnMass_eq_counted :
    packet9InheritedGroupedColumnMass X Y j pivot owner c k A R ⟨d,π,h,z,x,w⟩ u =
      packet9InheritedCountedColumnMass X Y j pivot owner c k A R d π h u z x w := by
  let v : Item5BranchRootedLabel d.family m (pivot r d) := ⟨π,owner,h,⟨c,.inl k⟩,z,x⟩
  let ev (root : Item5RootedCutoffColumn X Y j m pivot) :=
    let a := originalColumn X Y j root.2.1
      ((rootedEquiv (u := 0) (pivot root.1 root.2.1)).symm root.2.2.1) root.2.2.2
    R u a * packet9RelativeSourceTest A u a.1
  let a := originalColumn X Y j d ((rootedEquiv (u := 0) (pivot r d)).symm v) w
  have hr := congrArg ev (packet9_inheritedGroupedEquiv_val X Y j pivot owner c k d π h z x w)
  have ht := congrArg (R u a * ·) (packet9_relativeSourceTest_originalColumn X Y j A d (pivot r d) v u w)
  delta packet9InheritedGroupedColumnMass packet9InheritedColumnMassAt packet9InheritedCountedColumnMass
  with_reducible exact hr.trans ht

/-- Move the absolute anchor sum inside the fixed colour and channel. -/
theorem packet9_inheritedGroupedColumnSum_eq_counted (O : ENNReal) :
    O * (∑' v, ∑' a, packet9InheritedGroupedColumnMass X Y j pivot owner c k A R v a) =
      ∑' d : JetKernelOneStepColorDatum (r + 2), ∑ π : Equiv.Perm (Fin d.external),
        ∑ h : ChannelIx d.family, O * ∑' u, ∑' z, ∑' x, ∑' w,
          packet9InheritedCountedColumnMass X Y j pivot owner c k A R d π h u z x w := by
  with_reducible
    exact @tsum_dependentColumn_reorder (JetKernelOneStepColorDatum (r + 2)) Pt
      {x : Fin (r + 2) → Pt // x (owner 0) = 0}
      (fun d => Equiv.Perm (Fin d.external)) (fun d => ChannelIx d.family)
      (fun d => ∀ i, Item5ChildAllocation (L := JetLeg) d.family (pivot r d) owner i)
      (fun d => inferInstanceAs (Fintype (Equiv.Perm (Fin d.external))))
      (fun d => inferInstanceAs (Fintype (ChannelIx d.family)))
      (Packet9InheritedCountedColumnIndex X Y j pivot owner c k) O (packet9InheritedGroupedColumnMass X Y j pivot owner c k A R)
      (packet9InheritedCountedColumnMass X Y j pivot owner c k A R) (packet9_inheritedGroupedColumnMass_eq_counted X Y j pivot owner c k A R)

end

end TiltedIsing.Impl.RG.Weak51
end
