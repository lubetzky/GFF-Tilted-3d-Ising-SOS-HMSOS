-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellPinnedMass
import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import Mathlib.Tactic

/-! # Summable absolute anchor profiles in the marked shell bound -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

private theorem sum_weighted_fibres {Y Z : Type*} (r : Y → Z) (A : Z → ℝ) (F : Y → ℝ)
    (hA : Summable A) (hA₀ : ∀ z, 0 ≤ A z) (hF₀ : ∀ y, 0 ≤ F y) (K : ℝ)
    (hrow : ∀ z, Summable (fun y : {y // r y = z} => F y.val) ∧
      (∑' y : {y // r y = z}, F y.val) ≤ K) :
    Summable (fun y => A (r y) * F y) ∧
      (∑' y, A (r y) * F y) ≤ (∑' z, A z) * K := by
  let e := Equiv.sigmaFiberEquiv r
  let f (p : Σ z, {y // r y = z}) := A p.1 * F p.2.val
  have hb (z : Z) : (∑' y : {y // r y = z}, f ⟨z, y⟩) = A z * ∑' y : {y // r y = z}, F y.val := by
    change (∑' y : {y // r y = z}, A z * F y.val) = _
    exact tsum_mul_left
  have hrowSum (z : Z) : Summable (fun y : {y // r y = z} => f ⟨z, y⟩) :=
    ((hrow z).1.mul_left (A z))
  have hpoint (z : Z) : (∑' y : {y // r y = z}, f ⟨z, y⟩) ≤ A z * K := by
    rw [hb]
    exact mul_le_mul_of_nonneg_left (hrow z).2 (hA₀ z)
  have hf₀ (p : Σ z, {y // r y = z}) : 0 ≤ f p := mul_nonneg (hA₀ p.1) (hF₀ p.2.val)
  have hcol : Summable (fun z => ∑' y : {y // r y = z}, f ⟨z, y⟩) :=
    (hA.mul_right K).of_nonneg_of_le (fun z => tsum_nonneg fun y => hf₀ ⟨z, y⟩) hpoint
  have hS : Summable f := (summable_sigma_of_nonneg hf₀).mpr ⟨hrowSum, hcol⟩
  let g (y : Y) := A (r y) * F y
  have he : g ∘ e = f := by
    funext p
    exact congrArg (fun z => A z * F p.2.val) p.2.property
  have h : Summable (g ∘ e) := he.symm ▸ hS
  refine ⟨e.summable_iff.mp h, ?_⟩
  change (∑' y, g y) ≤ _
  rw [← (show (∑' p, (g ∘ e) p) = ∑' y, g y from e.tsum_eq g)]
  rw [he, hS.tsum_sigma' hrowSum]
  exact (hcol.tsum_le_tsum hpoint (hA.mul_right K)).trans_eq tsum_mul_right

set_option backward.isDefEq.respectTransparency false in
/-- In the pinned-child area estimate, an exactly fixed anchor may be
replaced by the absolute-position mass of a source endpoint. The
profiles can depend on the relative coordinates already held fixed in
the selected Wick history. Each extra source-bearing child still gives
one factor of `s ^ 2`, and the common position is summed with the source
profile (the proof of Lemma 5.33 [`lem:source-shell-summability`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_sourceAnchorMass_le
    {V X : Type*} [Fintype V] [AddCommGroup X] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (hG : G.IsTree)
    (pins : Finset V) (hpins : pins.Nonempty)
    (head tail : G.edgeSet → V) (hends : ∀ e, e.val = s(head e, tail e))
    (line : G.edgeSet → X → ℝ) {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (hline : ∀ e d, 0 ≤ line e d) (hpoint : ∀ e d, line e d ≤ C)
    (hsum : ∀ e, Summable (line e))
    (hmass : ∀ e, (s ^ 2) * (∑' d, line e d) ≤ C)
    (profile : pins → X → ℝ) (hprofile₀ : ∀ v x, 0 ≤ profile v x)
    (hprofile : ∀ v, Summable (profile v)) :
    let f (x : V → X) :=
      (∏ v : pins, profile v (x v.val)) * ∏ e, line e (x (head e) - x (tail e))
    Summable f ∧
      (s ^ 2) ^ (Fintype.card V - 1) * (∑' x, f x) ≤
        (∏ v : pins, ∑' a, profile v a) *
          (C ^ (Fintype.card V - 1) * (s ^ 2) ^ (pins.card - 1)) := by
  classical
  intro f
  let restriction (x : V → X) (v : pins) := x v.val
  let Y (z : pins → X) := {x : V → X // restriction x = z}
  let A (z : pins → X) := ∏ v : pins, profile v (z v)
  let B (z : pins → X) := ∑' x : Y z, ∏ b, line b (x.val (head b) - x.val (tail b))
  let area := (s ^ 2) ^ (Fintype.card V - 1)
  let gain := C ^ (Fintype.card V - 1) * (s ^ 2) ^ (pins.card - 1)
  have harea : 0 < area := by dsimp [area]; positivity
  have hrow (z : pins → X) :
      Summable (fun x : Y z => ∏ b, line b (x.val (head b) - x.val (tail b))) ∧
        area * B z ≤ gain := by
    let position (v : V) := if hv : v ∈ pins then z ⟨v, hv⟩ else 0
    let E : Y z ≃ {x : V → X // ∀ v ∈ pins, x v = position v} :=
      Equiv.subtypeEquivRight fun x => by
        constructor
        · intro hx v hv
          simpa only [position, dite_eq_left hv] using congrFun hx ⟨v, hv⟩
        · intro hx
          funext v
          simpa only [position, dite_eq_left v.property] using hx v.val v.property
    obtain ⟨h, hbound⟩ := hmsosSampledShell_pinnedTreeAreaGain G hG pins hpins position
      head tail hends line hs hC hline hpoint hsum hmass
    let row (x : {x : V → X // ∀ v ∈ pins, x v = position v}) : ℝ :=
      ∏ b, line b (x.val (head b) - x.val (tail b))
    have hrow : Summable row := h
    have hpreimage : Summable (row ∘ E) := hrow.comp_injective E.injective
    change Summable (row ∘ E) ∧ area * (∑' x : Y z, row (E x)) ≤ gain
    refine ⟨hpreimage, ?_⟩
    have hts := E.tsum_eq row
    change (∑' x : Y z, row (E x)) = ∑' x, row x at hts
    rw [hts]
    exact hbound
  have hA := jetKernelOneStep_fintype_product_rows profile (fun v => ∑' a, profile v a)
    hprofile₀ hprofile (fun _ => le_rfl)
  let F (x : V → X) := ∏ b, line b (x (head b) - x (tail b))
  have hF₀ (x : V → X) : 0 ≤ F x := Finset.prod_nonneg fun _ _ => hline _ _
  obtain ⟨hf, hm⟩ := sum_weighted_fibres restriction A F hA.1
    (fun z => Finset.prod_nonneg fun v _ => hprofile₀ v _) hF₀ (gain / area)
    (fun z => ⟨(hrow z).1, (le_div_iff₀ harea).mpr (by rw [mul_comm]; exact (hrow z).2)⟩)
  refine ⟨hf, ?_⟩
  change area * (∑' x, A (restriction x) * F x) ≤ _
  calc
    _ ≤ area * ((∑' z, A z) * (gain / area)) := mul_le_mul_of_nonneg_left hm harea.le
    _ = (∑' z, A z) * gain := by rw [mul_left_comm, mul_div_cancel₀ _ harea.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hA.2 (by dsimp [gain]; positivity)

end TiltedIsing.Impl.Transfer

end
