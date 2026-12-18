-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellPinnedMass
import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import Mathlib.Tactic

/-! # Absolute marked anchors and quotient ordinary anchors on one shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

set_option backward.isDefEq.respectTransparency false in
/-- After folding the line images, sum the ordinary vertices in one quotient
cell. The marked vertices still carry absolute anchors with their own
summable profiles. The projection need not be injective on source anchors.
A line offset held fixed in an internal-coordinate fibre only translates
its quotient row. Each additional fixed-source vertex keeps one factor
of the scaled area (s^2) (the proof of Lemma 5.33 [`lem:source-shell-summability`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_quotientPinMass_le
    {V Q : Type*} [Fintype V] [DecidableEq V] [AddCommGroup Q]
    (G : SimpleGraph V) [Fintype G.edgeSet] (hG : G.IsTree)
    (pins : Finset V) (hpins : pins.Nonempty)
    (head tail : G.edgeSet → V) (hends : ∀ e, e.val = s(head e, tail e))
    (line : G.edgeSet → Q → ℝ) (offset : G.edgeSet → Q)
    {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (hline : ∀ e d, 0 ≤ line e d) (hpoint : ∀ e d, line e d ≤ C)
    (hsum : ∀ e, Summable (line e))
    (hmass : ∀ e, s ^ 2 * (∑' d, line e d) ≤ C)
    (X : pins → Type*) (proj : (v : pins) → X v → Q)
    (profile : (v : pins) → X v → ℝ) (hprofile₀ : ∀ v x, 0 ≤ profile v x)
    (hprofile : ∀ v, Summable (profile v)) :
    let Anchor := (v : pins) → X v
    let Lift (u : Anchor) := {x : V → Q // ∀ v : pins, x v.val = proj v (u v)}
    let row (a : Σ u, Lift u) :=
      (∏ v, profile v (a.1 v)) *
        ∏ e, line e (a.2.val (head e) - a.2.val (tail e) + offset e)
    Summable row ∧
      (s ^ 2) ^ (Fintype.card V - 1) * (∑' a, row a) ≤
        (∏ v, ∑' u, profile v u) *
          (C ^ (Fintype.card V - 1) * (s ^ 2) ^ (pins.card - 1)) := by
  classical
  intro Anchor Lift row
  let A (u : Anchor) := ∏ v, profile v (u v)
  let L (e : G.edgeSet) (x : Q) := line e (x + offset e)
  let f (u : Anchor) (x : Lift u) :=
    ∏ e, L e (x.val (head e) - x.val (tail e))
  let area := (s ^ 2) ^ (Fintype.card V - 1)
  let gain := C ^ (Fintype.card V - 1) * (s ^ 2) ^ (pins.card - 1)
  have harea : 0 < area := by dsimp only [area]; positivity
  have hA₀ (u : Anchor) : 0 ≤ A u := Finset.prod_nonneg fun v _ => hprofile₀ v _
  have hf₀ (u : Anchor) (x : Lift u) : 0 ≤ f u x :=
    Finset.prod_nonneg fun e _ => hline e _
  have hL (e : G.edgeSet) : Summable (L e) :=
    (Equiv.addRight (offset e)).summable_iff.mpr (hsum e)
  have hLm (e : G.edgeSet) : s ^ 2 * (∑' d, L e d) ≤ C := by
    change s ^ 2 * (∑' d, line e (Equiv.addRight (offset e) d)) ≤ C
    rw [(Equiv.addRight (offset e)).tsum_eq (line e)]
    exact hmass e
  have hf (u : Anchor) : Summable (f u) ∧ area * (∑' x, f u x) ≤ gain := by
    let pos (v : V) := if hv : v ∈ pins then proj ⟨v, hv⟩ (u ⟨v, hv⟩) else 0
    let e : Lift u ≃ {x : V → Q // ∀ v ∈ pins, x v = pos v} :=
      Equiv.subtypeEquivRight fun x => by
        constructor
        · intro h v hv
          simpa only [pos, dite_eq_left hv] using h ⟨v, hv⟩
        · intro h v
          simpa only [pos, dite_eq_left v.property] using h v.val v.property
    let F (x : {x : V → Q // ∀ v ∈ pins, x v = pos v}) :=
      ∏ b, L b (x.val (head b) - x.val (tail b))
    have h := hmsosSampledShell_pinnedTreeAreaGain G hG pins hpins pos head tail hends
      L hs hC (fun b _ => hline b _) (fun b _ => hpoint b _) hL hLm
    change Summable F ∧ area * (∑' x, F x) ≤ gain at h
    change Summable (F ∘ e) ∧ area * (∑' x, F (e x)) ≤ gain
    rw [e.summable_iff, e.tsum_eq F]
    exact h
  have hA : Summable A ∧ (∑' u, A u) ≤ ∏ v, ∑' a, profile v a :=
    jetKernelOneStep_fintype_product_rows profile (fun v => ∑' a, profile v a)
      hprofile₀ hprofile (fun _ => le_rfl)
  let K := gain / area
  have hrow (u : Anchor) : Summable (fun x : Lift u => row ⟨u, x⟩) :=
    (hf u).1.mul_left (A u)
  have hprod (u : Anchor) : (∑' x : Lift u, row ⟨u, x⟩) = A u * ∑' x, f u x :=
    show (∑' x : Lift u, A u * f u x) = A u * ∑' x, f u x from tsum_mul_left
  have hcol (u : Anchor) : (∑' x : Lift u, row ⟨u, x⟩) ≤ A u * K := by
    rw [hprod]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ harea).mpr (by
      rw [mul_comm]
      exact (hf u).2)) (hA₀ u)
  have hrow₀ (a : Σ u, Lift u) : 0 ≤ row a := mul_nonneg (hA₀ a.1) (hf₀ a.1 a.2)
  have hcolSum : Summable (fun u => ∑' x : Lift u, row ⟨u, x⟩) :=
    (hA.1.mul_right K).of_nonneg_of_le (fun u => tsum_nonneg fun x => hrow₀ ⟨u, x⟩) hcol
  have hr : Summable row := (summable_sigma_of_nonneg hrow₀).mpr ⟨hrow, hcolSum⟩
  refine ⟨hr, ?_⟩
  change area * (∑' a, row a) ≤ _
  rw [hr.tsum_sigma' hrow]
  calc
    _ ≤ area * (∑' u, A u * K) :=
      mul_le_mul_of_nonneg_left (hcolSum.tsum_le_tsum hcol (hA.1.mul_right K)) harea.le
    _ = (∑' u, A u) * gain := by
      dsimp only [K]
      rw [tsum_mul_right, mul_left_comm, mul_div_cancel₀ _ harea.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hA.2 (by dsimp only [gain]; positivity)

end TiltedIsing.Impl.Transfer

end
