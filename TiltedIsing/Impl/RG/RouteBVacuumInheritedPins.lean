-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumTestedParent

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedChannelSum
import Mathlib.Tactic

/-! # Inherited scalar parent in tested pivot coordinates -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- A parent-line entry in the original rooted vacuum history, divided
by the two endpoint jet and displacement prices. All endpoint labels,
relative offsets and sine axes come from that same history. -/
@[expose] noncomputable def packet9VacuumRelativeLine
    {D : KernelChart} {r m : ℕ} (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    (h : ChannelIx d.family) (c : Fin (r + 1) → Item5InputComponent)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (κ M : ℝ) (v : {v : Fin (r + 1) // v ≠ owner 0}) (t : Pt) : ℝ :=
  let s := infraredScale D.shell j
  let L := Item5VacuumRootedLabel.parentOrientations X j d owner z c
  let b := jetKernelOneStepParentBlackSlot d.family h (owner 0) v
  let w := jetKernelOneStepParentWhiteSlot d.family h (owner 0) v
  let α := wickSineAxis L b
  let β := wickSineAxis L w
  let E := jetKernelOneStepParentEndpoints d.family h (owner 0) d.vacuumPivot (fun i => (z i).1) v t
  let p := item5CenteredLegCost (M * s) s α
    (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot (fun i => (z i).1) b).1
  let q := item5CenteredLegCost (M * s) s β
    (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot (fun i => (z i).1) w).1
  (‖sineWickCovariance (X.paired j).value α β E.1 E.2‖ *
    jetKernelOneStepLineWeight κ s (E.1.2 - E.2.2)) / (p * q)

private theorem vacuumRelativeLine_read
    {D : KernelChart} {r m : ℕ} (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    (h : ChannelIx d.family) (c : Fin (r + 1) → Item5InputComponent)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (hc : ∀ i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2))
    {κ κWide c₁ cΓ M θ : ℝ}
    (hκ : κ ≤ θ * κWide) (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl j (X.paired j) κWide c₁ cΓ M)
    (v : {v : Fin (r + 1) // v ≠ owner 0}) :
    let s := infraredScale D.shell j
    let L := Item5VacuumRootedLabel.parentOrientations X j d owner z c
    let b := jetKernelOneStepParentBlackSlot d.family h (owner 0) v
    let w := jetKernelOneStepParentWhiteSlot d.family h (owner 0) v
    let α := wickSineAxis L b
    let β := wickSineAxis L w
    let p := item5CenteredLegCost (M * s) s α
      (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot (fun i => (z i).1) b).1
    let q := item5CenteredLegCost (M * s) s β
      (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot (fun i => (z i).1) w).1
    let row := packet9VacuumRelativeLine X j d owner h c z κ M v
    (∀ t, let E := jetKernelOneStepParentEndpoints d.family h (owner 0) d.vacuumPivot (fun i => (z i).1) v t
      0 ≤ row t ∧ ‖sineWickCovariance (X.paired j).value α β E.1 E.2‖ *
        jetKernelOneStepLineWeight κ s (E.1.2 - E.2.2) = (p * q) * row t) ∧
      (Summable row ∧ (∑' t, row t) ≤ c₁ / s) ∧
      ∀ t, row t ≤ (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ := by
  intro s L b w α β p q row
  have haxes : D.loc = .sine ∧ 0 < j ∨ α = none ∧ β = none :=
    (Item5VacuumRootedLabel.parentOrientations_none_of_selected X j d owner z c hc).imp_right
      (fun h => by
        have hb : L (d.family.wordSlotsEquiv.symm b).1 = none := h _
        have hw : L (d.family.wordSlotsEquiv.symm w).1 = none := h _
        simp only [α, β, wickSineAxis, hb, hw, Option.bind_none, and_self])
  let n := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
    (fun i l => jetKernelOneStepColorRepresentative (d.color i l))) .external
  dsimp only [row, packet9VacuumRelativeLine, p, q, α, β, L, b, w, s]
  exact packet9_relativeParentRow_removeLegCosts j hκ hWide hθ hθ' h₁ hΓ hM hg
    (q := vacuumPairs d) (n := n) d.family h (owner 0) d.vacuumPivot (fun i => (z i).1) v α β haxes

/-- At a fixed complete inherited address the whole scalar parent
mass is controlled by normalized relative lines and the explicit
child jet weights. The latter include the old-unit sine radius only
on children selected by the original history. -/
theorem packet9_vacuumInheritedParent_le_testedPivotRows
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    (h : ChannelIx d.family)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (c : Fin (r + 1) → Item5InputComponent) (k : Fin (r + 1))
    (hc : ∀ i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2))
    {κ κWide c₁ cΓ M θ : ℝ} (hκ : 0 ≤ κ)
    (hRate : κ * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl j (X.paired j) κWide c₁ cΓ M)
    (u : Pt) (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}) :
    let s := infraredScale D.shell j
    let L := Item5VacuumRootedLabel.parentOrientations X j d owner z c
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
      (fun e : ForestPair (Fin (r + 1)) => e.val.2) h.1.val
    let row v := packet9VacuumRelativeLine X j d owner h c z (κ * Real.sqrt (Real.sqrt 2)) M v
      (x.val v.val - x.val (renormalizedAnchorParent G
        (wickSpanningTrees_isTree h.1.property).connected (owner 0) v))
    Item5VacuumRootedLabel.parentMass X Y j d u ⟨owner, ⟨h, c, .inl k⟩, z, x⟩ κ ≤
      ‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ *
      ENNReal.ofReal ((cΓ * s) ^ (vacuumPairs d - h.1.val.toList.length) *
        (∏ i, (L i).elim 1 (fun _ => M * s) * s ^ jetWordOrder (Prod.fst ∘ (z i).1.val)) *
        ∏ v, row v) := by
  intro s L G row
  refine (packet9_vacuumParent_inherited_le_relativeRows X Y j d owner h z c k hc
    hκ hΓ hM hg u x).trans_eq ?_
  apply congrArg (fun a : ℝ => ‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ * ENNReal.ofReal a)
  let q := vacuumPairs d
  let α i := (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot (fun i => (z i).1) i).1
  let n := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
    (fun i l => jetKernelOneStepColorRepresentative (d.color i l))) .external
  let B (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
  let W (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
  let f i := item5CenteredLegCost (M * s) s (wickSineAxis L (B i)) (α (B i))
  let g i := item5CenteredLegCost (M * s) s (wickSineAxis L (W i)) (α (W i))
  let idx := jetKernelOneStepParentLineIndex h.1.val h.1.property (owner 0)
  let p v := f (jetKernelOneStepHistoryBlackEmbedding h.2.val (idx v)) *
    g (jetKernelOneStepHistoryWhiteEmbedding h.2.val (idx v))
  let dR := (∏ i, f (contractionResidualBlack h.2.val i)) *
    ∏ i, g (contractionResidualWhite h.2.val i)
  have hcharge : (∏ v, p v) * dR =
      ∏ i, (L i).elim 1 (fun _ => M * s) * s ^ jetWordOrder (Prod.fst ∘ (z i).1.val) :=
    packet9_vacuum_parentLegCosts_eq_childJetWeights d h owner z L (M * s) s
  let t (v : {v : Fin (r + 1) // v ≠ owner 0}) :=
    x.val v.val - x.val (renormalizedAnchorParent G
      (wickSpanningTrees_isTree h.1.property).connected (owner 0) v)
  let R v :=
    let E := jetKernelOneStepParentEndpoints d.family h (owner 0) d.vacuumPivot (fun i => (z i).1) v (t v)
    ‖sineWickCovariance (X.paired j).value
      (wickSineAxis L (jetKernelOneStepParentBlackSlot d.family h (owner 0) v))
      (wickSineAxis L (jetKernelOneStepParentWhiteSlot d.family h (owner 0) v)) E.1 E.2‖ *
      jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s (E.1.2 - E.2.2)
  have hrows : (∏ v, R v) = ∏ v, p v * row v := by
    apply Finset.prod_congr rfl
    intro v _
    exact ((vacuumRelativeLine_read X j d owner h c z hc hRate hWide hθ hθ'
      h₁ hΓ hM hg v).1 (t v)).2
  let gram := (cΓ * s) ^ (q - h.1.val.toList.length)
  change gram * dR * (∏ v, R v) =
    gram * (∏ i, (L i).elim 1 (fun _ => M * s) *
      s ^ jetWordOrder (Prod.fst ∘ (z i).1.val)) * ∏ v, row v
  rw [hrows, Finset.prod_mul_distrib, ← hcharge]
  ac_rfl

end TiltedIsing.Impl.RG.Weak51
end
