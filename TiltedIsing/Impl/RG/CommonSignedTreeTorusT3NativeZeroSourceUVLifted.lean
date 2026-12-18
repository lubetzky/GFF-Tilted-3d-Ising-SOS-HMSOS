-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumRegularSum
import Mathlib.Tactic

/-! # One native vacuum history over root-pinned period lifts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

noncomputable section

private def vacuumPinnedRootEquiv {Γ : Type*} [AddCommGroup Γ] {k : ℕ}
    (root : Fin (k+1)) (z₀ : Γ) :
    {Z : Fin (k+1) → Γ // Z root = z₀} ≃
      VacuumSourceLifts Γ (m := 0) (fun _ => root) (fun _ => -z₀) where
  toFun Z := ⟨(Z.val, Fin.elim0), by
    intro j
    have hj : j = 0 := Fin.eq_zero j
    subst j
    simp [Z.property]⟩
  invFun u := ⟨u.val.1, by simpa using u.property 0⟩
  left_inv Z := Subtype.ext rfl
  right_inv u := Subtype.ext (Prod.ext rfl (funext fun j => Fin.elim0 j))

/-- The selected lines exhaust the relative period shifts once an
ordinary vacuum endpoint has been pinned. The original torus row
minus the sum of its lifted principal contractions has an absolutely
convergent signed image expansion. Each nonzero change keeps its mixed
forest cofactor. The pin is an input translation, with no source factor. -/
theorem vacuumLiftedHistory_hasSum_of_pinnedRoot_and_images
    {Γ : Type*} [AddCommGroup Γ] {k q : ℕ}
    (tree : Finset (ForestPair (Fin (k+1)))) (htree : tree ∈ wickSpanningTrees)
    (b w : Fin q → Fin (k+1)) (history : ContractionHistory q tree.toList.length)
    (hc : ContractionHistoryCompatible tree.toList b w history)
    (sign : ℂ) (amp : Fin (k+1) → ℂ) (C : Matrix (Fin q) (Fin q) ℂ)
    (image : Fin q → Fin q → Γ → ℂ) (root : Fin (k+1)) (z₀ : Γ)
    (hAbs : ∀ a d, Summable (fun γ => ‖image a d γ‖))
    (hImage : ∀ a d, HasSum (image a d) (C a d)) :
    let U := {Z : Fin (k+1) → Γ // Z root = z₀}
    let shifted (u : U) : Matrix (Fin q) (Fin q) ℂ := fun a d =>
      image a d (u.val (b a) - u.val (w d))
    let line (u : U) l := shifted u (jetKernelOneStepHistoryBlackEmbedding history l)
      (jetKernelOneStepHistoryWhiteEmbedding history l)
    let R := Fin (q - tree.toList.length)
    let J := Fin (k+1) ⊕ Fin tree.toList.length ⊕ ((R × R) × {γ : Γ // γ ≠ 0})
    let row (v : U × J) := vacuumLiftedFirstChange tree b w history
      sign amp amp (line v.1) C image v.1.val v.2
    let principal (u : U) := outerBBFProduct tree b w history sign amp (shifted u)
    Summable (fun v => ‖row v‖) ∧ Summable (fun u => ‖principal u‖) ∧
      HasSum row (outerBBFProduct tree b w history sign amp C - ∑' u, principal u) := by
  intro U shifted line R J row principal
  let e := vacuumPinnedRootEquiv root z₀
  obtain ⟨hRows, hPrincipal, hSum⟩ := vacuumLiftedResidualChanges_hasSum_of_images tree htree b w
    history hc (m := 0) (fun _ => root) (fun _ => -z₀) sign amp C image hAbs hImage
  let lift (u : VacuumSourceLifts Γ (m := 0) (fun _ => root) (fun _ => -z₀)) :
      Matrix (Fin q) (Fin q) ℂ := fun a d => image a d (u.val.1 (b a) - u.val.1 (w d))
  let ep := e.prodCongr (Equiv.refl J)
  let base (v : VacuumSourceLifts Γ (m := 0) (fun _ => root) (fun _ => -z₀) × J) :=
    vacuumLiftedFirstChange tree b w history sign amp amp
      (fun l => lift v.1 (jetKernelOneStepHistoryBlackEmbedding history l)
        (jetKernelOneStepHistoryWhiteEmbedding history l)) C image v.1.val.1 v.2
  let planar u := outerBBFProduct tree b w history sign amp (lift u)
  have hRow (v : U × J) : base (ep v) = row v := rfl
  have hPlan (u : U) : planar (e u) = principal u := rfl
  change Summable (fun v => ‖base v‖) at hRows
  change Summable (fun u => ‖planar u‖) at hPrincipal
  change HasSum base (outerBBFProduct tree b w history sign amp C - ∑' u, planar u) at hSum
  have hResum : (∑' u, planar u) = ∑' u, principal u :=
    (e.tsum_eq planar).symm.trans (tsum_congr hPlan)
  rw [hResum] at hSum
  exact ⟨(ep.summable_iff.mpr hRows).congr (fun v => congrArg norm (hRow v)),
    (e.summable_iff.mpr hPrincipal).congr (fun u => congrArg norm (hPlan u)),
    (ep.hasSum_iff.mpr hSum).congr_fun (fun v => (hRow v).symm)⟩

/-- Restrict the independent planar sum to the specified lifts while
keeping the complementary contractions as separate signed rows. All
principal lifts and image changes are still absolutely summable. -/
theorem vacuumLiftedHistory_hasSum_sub_restricted_of_images
    {Γ : Type*} [AddCommGroup Γ] {k q : ℕ}
    (tree : Finset (ForestPair (Fin (k+1)))) (htree : tree ∈ wickSpanningTrees)
    (b w : Fin q → Fin (k+1)) (history : ContractionHistory q tree.toList.length)
    (hc : ContractionHistoryCompatible tree.toList b w history)
    (sign : ℂ) (amp : Fin (k+1) → ℂ) (C : Matrix (Fin q) (Fin q) ℂ)
    (image : Fin q → Fin q → Γ → ℂ) (root : Fin (k+1)) (z₀ : Γ)
    (hAbs : ∀ a d, Summable (fun γ => ‖image a d γ‖))
    (hImage : ∀ a d, HasSum (image a d) (C a d)) :
    let U := {Z : Fin (k+1) → Γ // Z root = z₀}
    let shifted (u : U) : Matrix (Fin q) (Fin q) ℂ := fun a d =>
      image a d (u.val (b a) - u.val (w d))
    let line (u : U) l := shifted u (jetKernelOneStepHistoryBlackEmbedding history l)
      (jetKernelOneStepHistoryWhiteEmbedding history l)
    let R := Fin (q - tree.toList.length)
    let J := Fin (k+1) ⊕ Fin tree.toList.length ⊕ ((R × R) × {γ : Γ // γ ≠ 0})
    let principal (u : U) := outerBBFProduct tree b w history sign amp (shifted u)
    ∀ P : Set U,
      let row : (U × J) ⊕ (Pᶜ : Set U) → ℂ :=
        Sum.elim (fun v => vacuumLiftedFirstChange tree b w history sign amp amp
          (line v.1) C image v.1.val v.2) (fun u => principal u.val)
      Summable (fun u => ‖principal u‖) ∧
        Summable (fun v => ‖row v‖) ∧
        HasSum row (outerBBFProduct tree b w history sign amp C - ∑' u : P, principal u.val) := by
  intro U shifted line R J principal P row
  let changeRow (v : U × J) := vacuumLiftedFirstChange tree b w history sign amp amp
    (line v.1) C image v.1.val v.2
  obtain ⟨hcAbs, hpAbs, hcSum⟩ := vacuumLiftedHistory_hasSum_of_pinnedRoot_and_images
    tree htree b w history hc sign amp C image root z₀ hAbs hImage
  change Summable (fun v => ‖changeRow v‖) at hcAbs
  change Summable (fun u => ‖principal u‖) at hpAbs
  change HasSum changeRow (outerBBFProduct tree b w history sign amp C - ∑' u, principal u) at hcSum
  have hComplement : Summable (fun u : (Pᶜ : Set U) => ‖principal u.val‖) :=
    hpAbs.comp_injective Subtype.val_injective
  have hrow : Summable (fun v => ‖row v‖) := Summable.sum _ hcAbs hComplement
  refine ⟨hpAbs, hrow, hrow.of_norm.hasSum_iff.mpr ?_⟩
  rw [Summable.tsum_sum (f := row) hcAbs.of_norm hComplement.of_norm]
  change (∑' v, changeRow v) + (∑' u : (Pᶜ : Set U), principal u.val) = _
  rw [hcSum.tsum_eq, ← hpAbs.of_norm.tsum_subtype_add_tsum_subtype_compl P]
  ring

end

end TiltedIsing.Impl.RG.Packet3
