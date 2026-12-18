-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceMergerPinnedRows

/-! # Fold periodic anchor profiles and sum parent-line images -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- Group lifted anchors by their quotient positions. At fixed quotient
positions the parent displacements range independently over the fibres
of the additive map. This keeps an absolute periodic profile on the
quotient while the nonperiodic line rows are summed on the lift. -/
theorem sourcedGraphAnchor_tsum_le_of_quotientProfiles
    {X Q V : Type*} [AddCommGroup X] [AddCommGroup Q] [Fintype Q] [Fintype V]
    (π : X →+ Q) (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (profile : {x : V → Q // x root = 0} → ℝ) (hp : ∀ x, 0 ≤ profile x)
    (row : {i : V // i ≠ root} → X → ℝ)
    (hrow : ∀ i x, 0 ≤ row i x) (hS : ∀ i, Summable (row i)) :
    let q (x : {x : V → X // x root = 0}) : {x : V → Q // x root = 0} :=
      ⟨fun i => π (x.val i), by change π (x.val root) = 0; rw [x.property, map_zero]⟩
    let f (x : {x : V → X // x root = 0}) :=
      profile (q x) * ∏ i, row i (x.val i.val - x.val (renormalizedAnchorParent G hc root i))
    let line (i : {i : V // i ≠ root}) (u : Q) :=
      ∑' z : {z : X // π z = u}, row i z.val
    Summable f ∧ (∑' x, f x) ≤
      ∑ x : {x : V → Q // x root = 0},
        profile x * ∏ i, line i (x.val i.val - x.val (renormalizedAnchorParent G hc root i)) := by
  intro q f line
  let ex := renormalizedGraphAnchorEquiv (X := X) G hc root
  let eq := renormalizedGraphAnchorEquiv (X := Q) G hc root
  have hMap (x : {x : V → X // x root = 0}) (i : {i : V // i ≠ root}) :
      π (ex.symm x i) = eq.symm (q x) i :=
    map_sub π _ _
  let g (u : Σ x, {z // q z = x}) := f u.2.val
  have hg₀ (u) : 0 ≤ g u := mul_nonneg (hp _) (Finset.prod_nonneg fun i _ => hrow i _)
  have hFib (x : {x : V → Q // x root = 0}) :
      Summable (fun z => g ⟨x, z⟩) ∧ (∑' z, g ⟨x, z⟩) ≤
        profile x * ∏ i, line i (eq.symm x i) := by
    let F (z : {z // q z = x}) (i : {i : V // i ≠ root}) :
        {u : X // π u = eq.symm x i} :=
      ⟨ex.symm z.val i, (hMap z.val i).trans (congrArg (fun w => eq.symm w i) z.property)⟩
    have hF : Function.Injective F := by
      intro u v huv
      apply Subtype.ext
      apply ex.symm.injective
      funext i
      exact congrArg Subtype.val (congrFun huv i)
    have hprod := jetKernelOneStep_fintype_product_rows
      (fun i (u : {u : X // π u = eq.symm x i}) => row i u.val)
      (fun i => line i (eq.symm x i)) (fun i u => hrow i u.val)
      (fun i => (hS i).subtype _) (fun _ => le_rfl)
    let P (z : (i : {i : V // i ≠ root}) → {u : X // π u = eq.symm x i}) :=
      ∏ i, row i (z i).val
    have hEq (z : {z // q z = x}) : g ⟨x, z⟩ = profile x * P (F z) := by
      show profile (q z.val) * _ = profile x * _
      rw [z.property]
      rfl
    have hComp : Summable (P ∘ F) := hprod.1.comp_injective hF
    refine ⟨(hComp.mul_left (profile x)).congr (fun z => (hEq z).symm), ?_⟩
    simp_rw [hEq, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left
      ((tsum_comp_le_tsum_of_inj hprod.1 (fun z => Finset.prod_nonneg fun i _ => hrow i _) hF).trans hprod.2)
      (hp x)
  have hg : Summable g := (summable_sigma_of_nonneg hg₀).2
    ⟨fun x => (hFib x).1, Summable.of_finite⟩
  let reindex := Equiv.sigmaFiberEquiv q
  have hgEq : g = f ∘ reindex := rfl
  have hf : Summable f := (reindex.summable_iff (f := f)).mp (hgEq ▸ hg)
  refine ⟨hf, ?_⟩
  calc
    _ = ∑' u, g u := (reindex.tsum_eq f).symm
    _ = ∑' x, ∑' z, g ⟨x, z⟩ := hg.tsum_sigma
    _ ≤ _ := by rw [tsum_fintype]; exact Finset.sum_le_sum fun x _ => (hFib x).2

end TiltedIsing.Impl.RG
