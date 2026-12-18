-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFParentRows
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumePlanarReindex
import Mathlib.Tactic

/-! # Reindex tree images while leaving the residual determinant intact -/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Tree image shifts are independent. Adding the relative occurrence
shifts changes each image by an affine translation. The two possible
orientations use the identity and negation respectively. -/
@[expose] noncomputable def finiteVolumeBBFAnchorImageEquiv
    {V X : Type*} [AddCommGroup X] (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (blackAtChild : {v : V // v ≠ root} → Prop) (offset : {v : V // v ≠ root} → X) :
    {η : V → X // η root = 0} ≃ ({v : V // v ≠ root} → X) :=
  (renormalizedGraphAnchorEquiv G hc root).symm.trans
    (Equiv.piCongrRight fun v =>
      (if blackAtChild v then Equiv.refl X else Equiv.neg X).trans (Equiv.addRight (offset v)))

/-- For a selected edge with actual endpoint owners, the image shift
from the coordinate bijection is the difference of the lifted periods
of the two fields, including both within-child offsets. -/
theorem finiteVolumeBBFAnchorImageEquiv_apply
    {V X : Type*} [AddCommGroup X] (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (head tail : {v : V // v ≠ root} → V)
    (howner : ∀ v,
      (head v = v.val ∧ tail v = renormalizedAnchorParent G hc root v) ∨
      (head v = renormalizedAnchorParent G hc root v ∧ tail v = v.val))
    (l r : {v : V // v ≠ root} → X) (η : {η : V → X // η root = 0})
    (v : {v : V // v ≠ root}) :
    finiteVolumeBBFAnchorImageEquiv G hc root (fun v => head v = v.val)
      (fun v => l v - r v) η v =
        (l v + η.val (head v)) - (r v + η.val (tail v)) := by
  change ((if head v = v.val then Equiv.refl X else Equiv.neg X).trans
    (Equiv.addRight (l v - r v))) (η.val v.val - η.val (renormalizedAnchorParent G hc root v)) = _
  rcases howner v with ⟨hb, hw⟩ | ⟨hb, hw⟩
  · simp only [hb, hw, ite_true, Equiv.trans_apply, Equiv.refl_apply, Equiv.coe_addRight]
    abel
  · have hn : renormalizedAnchorParent G hc root v ≠ v.val :=
      (renormalizedAnchorParent_adj G hc root v).ne.symm
    simp only [hb, hw, hn, ite_false, Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight]
    abel

/-- Reindex arbitrary selected tree-image sums using the actual lifted
occurrence positions. The residual factor is kept as a function of the
lifts, so it may still be a Gram determinant or cofactor. -/
theorem finiteVolumeBBF_treeImages_tsum
    {V : Type*} [Fintype V] {root : V} [DecidablePred (· ≠ root)]
    (Γ : AddSubgroup (ℤ × ℤ)) (G : SimpleGraph V) (hc : G.Connected)
    (head tail : {v : V // v ≠ root} → V)
    (howner : ∀ v,
      (head v = v.val ∧ tail v = renormalizedAnchorParent G hc root v) ∨
      (head v = renormalizedAnchorParent G hc root v ∧ tail v = v.val))
    (x y : {v : V // v ≠ root} → ℤ × ℤ)
    (l r : {v : V // v ≠ root} → Γ)
    (τ : {v : V // v ≠ root} → AddChar Γ ℂ)
    (g : {v : V // v ≠ root} → (ℤ × ℤ) → ℂ)
    (F : {η : V → Γ // η root = 0} → ℂ) :
    let e := finiteVolumeBBFAnchorImageEquiv G hc root (fun v => head v = v.val)
      (fun v => l v - r v)
    (∑' γ, F (e.symm γ) * ∏ v, τ v (γ v) * g v (x v - y v + (γ v).val)) =
      ∑' η : {η : V → Γ // η root = 0},
        F η * ∏ v,
          (τ v (l v + η.val (head v)) * τ v (-(r v + η.val (tail v)))) *
            g v ((x v + (l v + η.val (head v)).val) -
              (y v + (r v + η.val (tail v)).val)) := by
  intro e
  rw [← e.tsum_eq]
  apply tsum_congr
  intro η
  rw [e.symm_apply_apply]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  rw [show e η v = _ from finiteVolumeBBFAnchorImageEquiv_apply G hc root head tail
    howner l r η v, finiteVolumeEdgeImage_phase]
  congr 2
  change x v - y v + ((l v + η.val (head v)).val - (r v + η.val (tail v)).val) =
    (x v + (l v + η.val (head v)).val) - (y v + (r v + η.val (tail v)).val)
  abel

/-- Once the selected tree images are lifted, the one-datum defect is
the difference of the two residual factors on the same lifted word.
No permutation expansion of either residual determinant is needed. -/
theorem finiteVolumeBBF_treeImages_sub_planar
    {V : Type*} [Fintype V] {root : V} [DecidablePred (· ≠ root)]
    (Γ : AddSubgroup (ℤ × ℤ)) (G : SimpleGraph V) (hc : G.Connected)
    (head tail : {v : V // v ≠ root} → V)
    (howner : ∀ v,
      (head v = v.val ∧ tail v = renormalizedAnchorParent G hc root v) ∨
      (head v = renormalizedAnchorParent G hc root v ∧ tail v = v.val))
    (x y : {v : V // v ≠ root} → ℤ × ℤ)
    (l r : {v : V // v ≠ root} → Γ)
    (τ : {v : V // v ≠ root} → AddChar Γ ℂ)
    (g : {v : V // v ≠ root} → (ℤ × ℤ) → ℂ)
    (torus bulk : {η : V → Γ // η root = 0} → ℂ) :
    let e := finiteVolumeBBFAnchorImageEquiv G hc root (fun v => head v = v.val)
      (fun v => l v - r v)
    let W := fun η : {η : V → Γ // η root = 0} => ∏ v,
      (τ v (l v + η.val (head v)) * τ v (-(r v + η.val (tail v)))) *
        g v ((x v + (l v + η.val (head v)).val) - (y v + (r v + η.val (tail v)).val))
    Summable (fun η => torus η * W η) →
    Summable (fun η => bulk η * W η) →
    (∑' γ, torus (e.symm γ) * ∏ v, τ v (γ v) * g v (x v - y v + (γ v).val)) -
      (∑' η, bulk η * W η) = ∑' η, (torus η - bulk η) * W η := by
  intro e W ht hb
  have ht' : (∑' γ, torus (e.symm γ) * ∏ v, τ v (γ v) * g v (x v - y v + (γ v).val)) =
      ∑' η, torus η * W η :=
    finiteVolumeBBF_treeImages_tsum Γ G hc head tail howner x y l r τ g torus
  rw [ht', ← ht.tsum_sub hb]
  apply tsum_congr
  intro η
  exact (sub_mul _ _ _).symm

end TiltedIsing.Impl.RG
