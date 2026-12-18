-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchCutoff
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedCover

import Mathlib.Tactic

/-! # The inherited source Wick weight on the actual child allocation -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The outgoing joined weight and the current recorded links can be
paid by the children's joined weights and one current line weight at
rate `κ + τ`. The full ordered source allocation stays in the covers. Descendant link charges stay in the child masses. -/
theorem item5_sourceBranch_exp_mul_links_le {r q n : ℕ} (D : KernelChart) (j : ℕ)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (x : Fin (q + q + n) → Pt) (e : SourceWord)
    (owner : Fin e.length → Fin (r + 1)) {κ : ℝ} (hκ : 0 ≤ κ) (τ : ℝ) :
    let s := infraredScale D.shell j
    let child k := Real.exp (κ * wickSpatialLength
      (item5ChildSites a s x (anchor ∘ e.get) owner k))
    let line k := Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
      (wickLineSites h.2.val x k).1 (wickLineSites h.2.val x k).2)
    ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites s (Fin.append (x ∘ Fin.natAdd (q + q)) (anchor ∘ e.get))))) *
      Item5AddressFamily.allSegmentsWeight D τ (fun _ => True) [] (item5WickLinks j h.2.val x) [] ≤
      (∏ k, ENNReal.ofReal (child k)) * ∏ k, ENNReal.ofReal (line k) := by
  intro s child line
  let length (k : Fin h.1.val.toList.length) := conditionalRGScaledEdgeLength s
    (wickLineSites h.2.val x k).1 (wickLineSites h.2.val x k).2
  let d (k : Fin (r + 1)) := wickSpatialLength
    (item5ChildSites a s x (anchor ∘ e.get) owner k)
  let L := wickSpatialLength (wickSpatialSites s (Fin.append (x ∘ Fin.natAdd (q + q)) (anchor ∘ e.get)))
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  have hjoin : L ≤ (∑ k, d k) + ∑ k, length k :=
    item5_wickSpatialLength_joint_le_of_history a h s hs x (anchor ∘ e.get) owner
  have hcast : Item5AddressFamily.allSegmentsWeight D τ (fun _ => True) []
      (item5WickLinks j h.2.val x) [] = ENNReal.ofReal (Real.exp (τ * ∑ k, length k)) := by
    simp only [Item5AddressFamily.allSegmentsWeight, ite_true, item5WickLinks, List.get_ofFn,
      List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact congrArg (fun y : ℝ => ENNReal.ofReal (Real.exp (τ * y)))
      ((finCongr List.length_ofFn).sum_comp length)
  rw [hcast, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp only [← Real.exp_sum, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change κ * L + τ * ∑ k, length k ≤ (∑ k, κ * d k) + ∑ k, (κ + τ) * length k
  calc
    _ ≤ κ * ((∑ k, d k) + ∑ k, length k) + τ * ∑ k, length k :=
      add_le_add (mul_le_mul_of_nonneg_left hjoin hκ) le_rfl
    _ = _ := by simp only [mul_add, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

namespace Item5CenteredAddress

/-- The joined parent weight factors through the actual allocated
children after the signed complete Wick factor is formed. A required
ordinary endpoint stays on the child carrying its tag. -/
theorem cutoffMass_sourceBranch_tagged_le {r q n j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (addr : Item5CenteredAddress a e) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) {κ : ℝ} (hκ : 0 ≤ κ) (τ : ℝ) (tags : Set (Option ℕ)) :
    let s := infraredScale D.shell j
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let h := addr.2.1
    let A (i : Fin (r + 1)) :=
      let selected : Bool := match addr.2.2.2.2 with
        | .inl k => decide (i = k)
        | .inr _ => false
      let site := if j ≠ 0 ∧ subword e addr.1 i = [] ∧ selected = false then some j else none
      Item5ChildRequest.addressList old new marked site
        (addr.childRequests (D := D) H H' Γ Γ' mask l x i)
    let w := Item5AddressFamily.allSegmentsWeight D τ
    ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))) *
      (addr.addressChildren (D := D) H H' Γ Γ' mask g g' l x old new marked).cutoffMass
        F (w (fun ts => ∃ u ∈ ts, u ∈ tags)) ≤
      (‖addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x‖ₑ *
        ∏ k, ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
          (wickLineSites h.2.val (Prod.snd ∘ z) k).1
          (wickLineSites h.2.val (Prod.snd ∘ z) k).2))) *
        ∑ k, ∏ i, ENNReal.ofReal (Real.exp (κ * wickSpatialLength
          (item5ChildSites a s (Prod.snd ∘ z) (anchor ∘ e.get) addr.1 i))) *
            (A i).cutoffMass F (w (fun ts => i = k → ∃ u ∈ ts, u ∈ tags)) := by
  intro s z h A w
  let L := ‖addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x‖ₑ
  let U := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites s (Fin.append x (anchor ∘ e.get)))))
  let Q := w (fun _ => True) [] (item5WickLinks j h.2.val (Prod.snd ∘ z)) []
  let W := ∏ k, ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
    (wickLineSites h.2.val (Prod.snd ∘ z) k).1 (wickLineSites h.2.val (Prod.snd ∘ z) k).2))
  let V i := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
    (item5ChildSites a s (Prod.snd ∘ z) (anchor ∘ e.get) addr.1 i)))
  let P k i := (A i).cutoffMass F (w (fun ts => i = k → ∃ u ∈ ts, u ∈ tags))
  have hx : (Prod.snd ∘ z) ∘ Fin.natAdd (q + q) = x := by
    funext k
    simp only [z, Function.comp_apply, jetKernelOneStepOccurrences, Fin.append_right]
  have hgeom := item5_sourceBranch_exp_mul_links_le D j a h (Prod.snd ∘ z) e addr.1 hκ τ
  dsimp only at hgeom
  rw [hx] at hgeom
  have hmass := addr.cutoffMass_tagged_le (D := D) H H' Γ Γ' mask g g' l x old new marked F τ tags
  change U * _ ≤ (L * W) * ∑ k, ∏ i, V i * P k i
  calc
    _ ≤ U * (Q * L * ∑ k, ∏ i, P k i) := mul_le_mul_right hmass _
    _ = (U * Q) * (L * ∑ k, ∏ i, P k i) := by ac_rfl
    _ ≤ ((∏ i, V i) * W) * (L * ∑ k, ∏ i, P k i) := mul_le_mul_left hgeom _
    _ = _ := by
      have hprod (k : Fin (r + 1)) : (∏ i, V i * P k i) =
          (∏ i, V i) * ∏ i, P k i := Finset.prod_mul_distrib
      simp_rw [hprod, ← Finset.mul_sum]
      ac_rfl

end Item5CenteredAddress

end TiltedIsing.Impl.RG.Packet3
