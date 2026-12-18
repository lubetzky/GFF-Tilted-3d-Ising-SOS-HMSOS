-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumTestedChildren

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchJetWeight
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyLabelSlices
import Mathlib.Tactic

/-! # Parent-line and leg prices at the tested scalar root -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- The two mixed line bounds apply at one common rate to the actual
parent endpoints. The free pivots use the integrated budget at the
wider rate and the sourced pivots use the reduced-rate point bound. -/
theorem packet9_relativeParentRow_mixedBounds
    {D : KernelChart} (j : ℕ) {g : JetKernelOneStepPairingData D.p}
    {κ κWide c₁ cΓ M θ : ℝ}
    (hκ : κ ≤ θ * κWide) (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hΓ : 0 ≤ cΓ) (hg : D.item5ShellControl j g κWide c₁ cΓ M)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot)
    (v : {v : Fin (r + 1) // v ≠ root})
    (α β : Option (Fin 2)) (haxes : D.loc = .sine ∧ 0 < j ∨ α = none ∧ β = none) :
    let s := infraredScale D.shell j
    let b := jetKernelOneStepParentBlackSlot a h root v
    let w := jetKernelOneStepParentWhiteSlot a h root v
    let l := jetKernelOneStepRelativeOccurrence a pivot y b
    let m := jetKernelOneStepRelativeOccurrence a pivot y w
    let p := item5CenteredLegCost (M * s) s α l.1
    let q := item5CenteredLegCost (M * s) s β m.1
    let row t :=
      let E := jetKernelOneStepParentEndpoints a h root pivot y v t
      ‖sineWickCovariance g.value α β E.1 E.2‖ *
        jetKernelOneStepLineWeight κ s (E.1.2 - E.2.2)
    (Summable row ∧ (∑' t, row t) ≤ (c₁ / s) * p * q) ∧
      ∀ t, row t ≤ ((cΓ * s) * p * q) ^ (1 - θ) * ((c₁ / s) * p * q) ^ θ := by
  intro s b w l m p q row
  let E := jetKernelOneStepParentEndpoints a h root pivot y v
  let G (rate : ℝ) t :=
    ‖sineWickCovariance g.value α β (E t).1 (E t).2‖ *
      jetKernelOneStepLineWeight rate s ((E t).1.2 - (E t).2.2)
  have hG (rate : ℝ) (t : Pt) : 0 ≤ G rate t := by
    unfold G jetKernelOneStepLineWeight
    positivity
  have hm {c d : ℝ} (hcd : c ≤ d) (t : Pt) : G c t ≤ G d t := by
    unfold G jetKernelOneStepLineWeight
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcd (Real.sqrt_nonneg _))) (norm_nonneg _)
  have hwide : κ ≤ κWide := hκ.trans (by nlinarith only [mul_le_mul_of_nonneg_right hθ' hWide])
  have hb : (Summable (G κWide) ∧ (∑' t, G κWide t) ≤ (c₁ / s) * p * q) ∧
      ∀ t, G (θ * κWide) t ≤ ((cΓ * s) * p * q) ^ (1 - θ) * ((c₁ / s) * p * q) ^ θ := by
    by_cases hb : a.owner b = v.val
    · simpa only [G, E, jetKernelOneStepParentEndpoints, b, w, l, m, hb, ite_true,
        add_zero, Bool.false_eq_true, ite_false] using
        packet9_centeredParentRow_mixedBounds j hθ hθ' hΓ hg α β haxes l.1 m.1 l.2 m.2 false
    · simpa only [G, E, jetKernelOneStepParentEndpoints, b, w, l, m, hb, ite_false,
        add_zero, ite_true] using
        packet9_centeredParentRow_mixedBounds j hθ hθ' hΓ hg α β haxes l.1 m.1 l.2 m.2 true
  have hs : Summable (G κ) := hb.1.1.of_nonneg_of_le (hG κ) (hm hwide)
  exact ⟨⟨hs, (hs.tsum_le_tsum (hm hwide) hb.1.1).trans hb.1.2⟩,
    fun t => (hm hκ t).trans (hb.2 t)⟩

/-- Divide the actual parent line by both endpoint prices. The exact
read holds even when a price vanishes, and the two bounds on the
quotient no longer depend on the endpoint labels. -/
theorem packet9_relativeParentRow_removeLegCosts
    {D : KernelChart} (j : ℕ) {g : JetKernelOneStepPairingData D.p}
    {κ κWide c₁ cΓ M θ : ℝ}
    (hκ : κ ≤ θ * κWide) (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl j g κWide c₁ cΓ M)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot)
    (v : {v : Fin (r + 1) // v ≠ root})
    (α β : Option (Fin 2)) (haxes : D.loc = .sine ∧ 0 < j ∨ α = none ∧ β = none) :
    let s := infraredScale D.shell j
    let b := jetKernelOneStepParentBlackSlot a h root v
    let w := jetKernelOneStepParentWhiteSlot a h root v
    let l := jetKernelOneStepRelativeOccurrence a pivot y b
    let m := jetKernelOneStepRelativeOccurrence a pivot y w
    let p := item5CenteredLegCost (M * s) s α l.1
    let q := item5CenteredLegCost (M * s) s β m.1
    let row t :=
      let E := jetKernelOneStepParentEndpoints a h root pivot y v t
      ‖sineWickCovariance g.value α β E.1 E.2‖ *
        jetKernelOneStepLineWeight κ s (E.1.2 - E.2.2)
    let row' t := row t / (p * q)
    (∀ t, 0 ≤ row' t ∧ row t = (p * q) * row' t) ∧
      (Summable row' ∧ (∑' t, row' t) ≤ c₁ / s) ∧
      ∀ t, row' t ≤ (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ := by
  intro s b w l m p q row row'
  obtain ⟨⟨hsum, htotal⟩, hpoint⟩ :=
    packet9_relativeParentRow_mixedBounds j hκ hWide hθ hθ' hΓ hg a h root pivot y v α β haxes
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hcost (a : Option (Fin 2)) (l : JetLeg) :
      0 ≤ item5CenteredLegCost (M * s) s a l := by
    cases a <;> simp only [item5CenteredLegCost, Option.elim_none, Option.elim_some] <;> positivity
  have hpq : 0 ≤ p * q := mul_nonneg (hcost α l.1) (hcost β m.1)
  have hrow (t : Pt) : 0 ≤ row t := by
    dsimp only [row, jetKernelOneStepLineWeight]
    positivity
  let P := (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ
  have hpoint' (t : Pt) : row t ≤ P * (p * q) := by
    refine (hpoint t).trans_eq ?_
    change ((cΓ * s) * p * q) ^ (1 - θ) * ((c₁ / s) * p * q) ^ θ = _
    rw [mul_assoc (cΓ * s), mul_assoc (c₁ / s), Real.mul_rpow (by positivity) hpq,
      Real.mul_rpow (by positivity) hpq]
    rw [mul_mul_mul_comm, ← Real.rpow_add_of_nonneg hpq (sub_nonneg.mpr hθ') hθ,
      sub_add_cancel, Real.rpow_one]
  by_cases hz : p * q = 0
  · have hzero (t) : row t = 0 :=
      le_antisymm (by simpa only [hz, mul_zero] using hpoint' t) (hrow t)
    have hrow' (t : Pt) : row' t = 0 := by simp [row', hz]
    refine ⟨fun t => ?_, ⟨?_, ?_⟩, fun t => ?_⟩
    · simp [hrow' t, hzero t]
    · exact hsum.div_const _
    · simp only [hrow', tsum_zero]
      exact div_nonneg h₁ hs.le
    · rw [hrow']
      positivity
  · have hpos := lt_of_le_of_ne hpq (Ne.symm hz)
    refine ⟨fun t => ⟨div_nonneg (hrow t) hpq, ?_⟩, ⟨hsum.div_const _, ?_⟩, ?_⟩
    · change row t = (p * q) * (row t / (p * q))
      rw [mul_comm (p * q), div_mul_cancel₀ _ hz]
    · dsimp only [row']
      rw [tsum_div_const, div_le_iff₀ hpos, ← mul_assoc]
      exact htotal
    · intro t
      exact (div_le_iff₀ hpos).mpr (hpoint' t)

/-- The selected parent lines and the surviving minor charge each
contracted leg once. At a scalar root these powers are exactly the
powers of the original child masks, with one radius per sine child. -/
theorem packet9_vacuum_parentLegCosts_eq_childJetWeights
    {r m : ℕ} (d : SourceRGVacuumColorDatum (r + 1)) (h : ChannelIx d.family)
    (owner : Fin (m + 1) → Fin (r + 1))
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d.family i)) (R s : ℝ) :
    let q := vacuumPairs d
    let α i := (jetKernelOneStepRelativeOccurrence d.family d.vacuumPivot (fun i => (z i).1) i).1
    let B (i : Fin q) := Fin.castAdd _ (Fin.castAdd q i)
    let W (i : Fin q) := Fin.castAdd _ (Fin.natAdd q i)
    let f i := item5CenteredLegCost R s (wickSineAxis L (B i)) (α (B i))
    let g i := item5CenteredLegCost R s (wickSineAxis L (W i)) (α (W i))
    let k := jetKernelOneStepParentLineIndex h.1.val h.1.property (owner 0)
    ((∏ v, f (jetKernelOneStepHistoryBlackEmbedding h.2.val (k v)) *
      g (jetKernelOneStepHistoryWhiteEmbedding h.2.val (k v))) *
      ((∏ i, f (contractionResidualBlack h.2.val i)) *
       ∏ i, g (contractionResidualWhite h.2.val i))) =
    ∏ i, (L i).elim 1 (fun _ => R) * s ^ jetWordOrder (Prod.fst ∘ (z i).1.val) := by
  intro q α B W f g k
  rw [Equiv.prod_comp k (fun t => f (jetKernelOneStepHistoryBlackEmbedding h.2.val t) *
    g (jetKernelOneStepHistoryWhiteEmbedding h.2.val t)),
    wickHistory_slotFactor_product h.2.val (contractionHistory_le h.2.val) f g]
  change (∏ i, f i) * (∏ i, g i) = _
  rw [show (∏ i, f i) * (∏ i, g i) =
    (∏ i, (L i).elim 1 (fun _ => R)) * s ^ (jetWordOrder (α ∘ B) + jetWordOrder (α ∘ W)) from
    wickSineAxis_jetFactor_product L R s (α ∘ B) (α ∘ W), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  congr 2
  have hsum := item5_ordinaryBranch_jetOrder d.family α
  have hext : jetWordOrder (α ∘ Fin.natAdd (q + q)) = 0 := by
    let noExternal : IsEmpty (Fin _) := ⟨fun i => (Fin.cast d.vacuum i).elim0⟩
    exact Finset.sum_of_isEmpty _
  rw [hext, add_zero] at hsum
  refine hsum.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg jetWordOrder
    (Item5BranchPlacementLabel.relativeOccurrence_childLegs d.family d.vacuumPivot owner z i)

end TiltedIsing.Impl.RG.Weak51
end
