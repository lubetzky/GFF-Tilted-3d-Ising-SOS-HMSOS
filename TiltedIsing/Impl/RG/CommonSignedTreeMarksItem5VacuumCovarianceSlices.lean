-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumCovarianceEmpty
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumCovariancePositiveSlices

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAllocationBudget

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumEngineering
import Mathlib.Tactic

/-! # New-side vacuum covariance label arrays from the previous shell -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

open Item5BranchPlacementLabel

/-- The degree-summed label cap for an untouched covariance child.
A positively allocated regular child can carry its running singleton.
An empty child uses the ordinary local and recursive label arrays. -/
@[expose] noncomputable def covarianceChildLabelCap {D : KernelChart} {r : ℕ}
    (Y : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff) (κ τ b R C : ℝ)
    (keep : List (Option ℕ) → Prop) (k i : Fin r) (c : Item5InputComponent)
    (l : ℕ) (pred : ENNReal) : ENNReal :=
  if l = 0 then inheritedChildLabelCap Y Y j F κ τ b R C keep k i c l pred
  else if c = .regular then pred + ‖1 + (Y.history (j + 1)).2‖ₑ *
    (if l = 1 ∧ keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
      (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0) else 0

/-- The arrays for a covariance birth come from the actual new-side
predecessor at the common cutoff. Empty allocations include the ordinary
local part on its component, and positive allocations include the local
singleton and the predecessor envelope at their own source pin. -/
theorem covarianceChild_labelSlices_of_predecessors {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (owner : Fin (m + 1) → Fin (r + 1)) (c : Fin (r + 1) → Item5InputComponent)
    (i : Fin (r + 1)) (F : Item5Cutoff) (κ τ b R C : ℝ)
    (hb : 0 < b) (hR : 0 ≤ R) (hC : ∀ e v w, ‖Y.source (j + 1) e v w‖ ≤ C)
    (keep : List (Option ℕ) → Prop) (pred : ENNReal) :
    let J := j + 1
    let s := infraredScale D.shell J
    let ζ := 1 + (Y.history J).2
    let l := (item5AllocationSlots owner i).length
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    ζ ≠ 0 →
    (l = 0 → Item5OrdinaryRow.mass
      (Y.inheritedOrdinaryRegularRows Y J F τ keep (owner 0) i) κ b s s < ⊤) →
    (l = 0 → D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => Y.inheritedTaylorChild Y J F τ keep (owner 0) i (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∀ o, l = o + 1 → Env (item5RelativeOccurrenceRow (Y.addressRemainder J)
        (D.item5PositiveAddressTransport.remainder Y J o) F w κ b s s) pred) →
    let cap := covarianceChildLabelCap Y j F κ τ b R C keep (owner 0) i (c i) l pred
    ∃ A : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal,
      (∑' n, ∑ l, A n l) ≤ cap ∧
      ∀ (d : SourceRGVacuumColorDatum (r + 1)) (h : ChannelIx d.family) (u : Pt),
        let Z t := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner t
        let K := Fin h.1.val.toList.length ⊕
          (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length))
        ∃ U V : Z i → ENNReal,
          (∑' z, V z) ≤ ‖ζ⁻¹ ^ ((d.degree i + 2) / 2)‖ₑ *
            (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A (d.degree i) l else 0) ∧
          ∀ (z : ∀ t, Z t), c i ∈ Item5CenteredState.selection D J
              ((item5AllocationSlots owner i).map (z i).2) →
            (∀ (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}) (k : K),
              let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inr k⟩, z, x⟩
              let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
              childRequestWeight S b s * childMass X Y J d u v F κ τ i keep ≤ U (z i)) ∧
            ENNReal.ofReal ((parentOrientations X J d owner z c i).elim 1 (fun _ => R)) * U (z i) ≤ V (z i) := by
  intro J s ζ l w hζ hreg hTaylor hpositive cap
  let selected : Prop := c i ∈ Item5CenteredState.selection D J []
  have hzeta : 1 + KernelChart.z (fun a : Fin (J + 1) => Y.history a.val) = ζ := rfl
  by_cases hl : l = 0
  · have hnil : item5AllocationSlots owner i = [] := List.length_eq_zero_iff.mp hl
    by_cases hc : selected
    · refine ⟨emptyChildLabelMass Y Y j F κ τ b R keep (owner 0) i (c i), ?_, ?_⟩
      · have hc' : c i ∈ Item5CenteredState.selection D (j + 1) [] := hc
        simp only [cap, covarianceChildLabelCap, inheritedChildLabelCap, hl, hc', ite_true, le_rfl]
      · intro d h u Z K
        obtain ⟨U, V, hp, hsum⟩ := covarianceEmptyChild_labelSlices_of_regularMass
          X Y j d owner i hnil c hc F κ τ b R hb hR keep (by rwa [hzeta]) (hreg hl) (hTaylor hl)
        refine ⟨U, V, ?_, ?_⟩
        · dsimp only at hsum
          rw [d.length, hzeta] at hsum
          exact hsum
        · intro z _
          have hp' (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}) (k : K) := (hp h u z x k).1
          refine ⟨hp', ?_⟩
          have hd := d.sum_degree_eq
          have hmin : (∑ _i : Fin (r + 1), 2) ≤ ∑ i, (d.degree i + 2) :=
            Finset.sum_le_sum fun _ _ => Nat.le_add_left 2 _
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmin
          change (r + 1) * 2 ≤ ∑ i, (d.degree i + 2) at hmin
          change (∑ i, (d.degree i + 2)) = vacuumPairs d + vacuumPairs d at hd
          have htree : h.1.val.toList.length = r :=
            (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
          have hk : 0 < vacuumPairs d - h.1.val.toList.length := by omega
          exact (hp h u z ⟨0, rfl⟩ (.inr (⟨0, hk⟩, ⟨0, hk⟩))).2
    · refine ⟨fun _ _ => 0, by simp, ?_⟩
      intro d h u Z K
      refine ⟨fun _ => 0, fun _ => 0, by simp, fun z hs => ?_⟩
      exact False.elim (hc (by simpa only [hnil, List.map_nil] using hs))
  · obtain ⟨o, ho⟩ := Nat.exists_eq_succ_of_ne_zero hl
    by_cases hc : c i = .regular
    · obtain ⟨A, hA, henv⟩ := covariancePositiveChild_labelSlices_of_predecessor
        X Y J owner i ho F κ τ b C hb.le hC keep (by rwa [hzeta]) (hpositive o ho)
      refine ⟨A, ?_, ?_⟩
      · simpa only [cap, covarianceChildLabelCap, hl, hc, ite_true, ite_false, ho, hzeta, Nat.succ_ne_zero,
          show o + 1 = 1 ↔ o = 0 by omega] using hA
      · intro d h u Z K
        obtain ⟨U, hsum, hpoint⟩ := henv d
        refine ⟨U, U, ?_, ?_⟩
        · simpa only [hzeta] using hsum
        · intro z _
          have hL : parentOrientations X J d owner z c i = none := by
            unfold parentOrientations
            rw [hc]
            rfl
          refine ⟨fun x k => hpoint h c hc u z x k, ?_⟩
          simp only [hL, Option.elim_none, ENNReal.ofReal_one, one_mul, le_rfl]
    · refine ⟨fun _ _ => 0, by simp, ?_⟩
      intro d h u Z K
      refine ⟨fun _ => 0, fun _ => 0, by simp, fun z hsel => ?_⟩
      have hnil : ((item5AllocationSlots owner i).map (z i).2) ≠ [] :=
        fun h => hl (List.length_eq_zero_iff.mpr (List.map_eq_nil_iff.mp h))
      have hm : c i = .regular := by
        simpa only [Item5CenteredState.selection, hnil, and_false, ite_false, Finset.mem_singleton] using hsel
      exact (hc hm).elim

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
