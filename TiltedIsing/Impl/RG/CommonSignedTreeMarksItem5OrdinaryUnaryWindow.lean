-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryPositiveShell

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Telescope
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredDescent
import Mathlib.Tactic

/-! # Actual inherited unary rows in the common cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

theorem unaryChannel_subsingleton {q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin 1) (q + q + n)) : Subsingleton (ChannelIx a) := by
  constructor
  rintro ⟨S, c⟩ ⟨T, d⟩
  have hempty (U : {u : Finset (ForestPair (Fin 1)) // u ∈ wickSpanningTrees}) :
      U.val = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro e _
    exact (ne_of_lt e.property) (Subsingleton.elim _ _)
  have hST : S = T := Subtype.ext ((hempty S).trans (hempty T).symm)
  subst T
  have hlen : S.val.toList.length = 0 := by simp [hempty S]
  have hhist {k : ℕ} (hk : k = 0) (u v : ContractionHistory q k) : u = v := by
    subst k
    exact Subsingleton.elim (α := Unit) _ _
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (hhist hlen c.val d.val)))

private theorem integratedEntry_self {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    item5IntegratedEntry B B i j = 0 := by
  cases d with
  | zero => exact i.elim0
  | succ d => simp [item5IntegratedEntry, jetGramEntryMark]

namespace Item5CenteredAddress

variable {r q n j : ℕ} {D : KernelChart}
  {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}

private theorem ordinaryComponent_eq_last (H H' : Hist j)
    (hh : H (Fin.last j) = H' (Fin.last j))
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (c : Item5InputComponent) :
    (Item5CenteredState.localState D).component H Γ [] c =
      (Item5CenteredState.localState D).component H' Γ' [] c := by
  cases c <;> simp only [Item5CenteredState.component, KernelChart.z, hh]
  simp only [Item5CenteredState.prepared, KernelChart.sourceInput, Item5CenteredState.ordinaryInput,
    KernelChart.input, KernelChart.oldLocal, KernelChart.z, hh]

/-- At a later shell of the chronological telescope the two sides
have the same current data. Covariance marks vanish individually
on their complete centered labels, including the signed cofactors. -/
theorem wickFactor_ordinary_covariance_eq_zero
    (addr : Item5CenteredAddress a []) (H H' : Hist j)
    (hh : H (Fin.last j) = H' (Fin.last j))
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (k : Fin addr.2.1.1.val.toList.length ⊕
      (Fin (q - addr.2.1.1.val.toList.length) × Fin (q - addr.2.1.1.val.toList.length)))
    (hk : addr.2.2.2.2 = .inr k) :
    addr.wickFactor (D := D) H H' Γ Γ' mask g g l x = 0 := by
  have hw (i : Fin (r + 1)) : subword ([] : SourceWord) addr.1 i = [] := by simp [subword]
  have hcomp (c : Item5InputComponent) :
      (Item5CenteredState.localState D).component H' Γ' [] c =
        (Item5CenteredState.localState D).component H Γ [] c :=
    (ordinaryComponent_eq_last H H' hh Γ Γ' c).symm
  unfold wickFactor
  simp only [hw, hcomp, hk]
  rcases k with i | ⟨i, k⟩
  · simp only [item5WickMarkCovarianceFactor, item5ProductMark, sub_self, mul_zero, zero_mul,
      MeasureTheory.integral_zero]
  · simp only [item5WickMarkCovarianceFactor, integratedEntry_self, mul_zero, zero_mul,
      MeasureTheory.integral_zero]

/-- An inherited ordinary marked child reads only the regular
component. On the other components its local and ratio differences
vanish at the common current history. -/
theorem childRequests_ordinary_inherited (addr : Item5CenteredAddress a [])
    (H H' : Hist j) (hh : H (Fin.last j) = H' (Fin.last j))
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1))
    (hi : addr.2.2.2.2 = .inl i) :
    let slot := addr.childSlot l x i
    addr.childRequests (D := D) H H' Γ Γ' mask l x i =
      [.localTerm 0, .oldRemainder slot 0,
        .markedRemainder slot
          (if addr.2.2.2.1 i (Finset.mem_univ i) = .regular ∧ mask i slot.legs then
            (1 + KernelChart.z H)⁻¹ ^ (slot.degree / 2) else 0)] := by
  intro slot
  have hword : (addr.childSlot l x i).word = [] := by simp [childSlot, subword]
  have hcomp (c : Item5InputComponent) :
      (Item5CenteredState.localState D).component H' Γ' [] c =
        (Item5CenteredState.localState D).component H Γ [] c :=
    (ordinaryComponent_eq_last H H' hh Γ Γ' c).symm
  simp only [childRequests, hi, ite_true, Item5CenteredState.childPart, sub_self, KernelChart.z, hh]
  rw [hword, hcomp, sub_self]

/-- Marks on unchanged covariance slots have zero absolute cutoff
mass individually. The same is true on a nonregular inherited child. -/
theorem cutoffMass_ordinary_inherited_eq_zero (addr : Item5CenteredAddress a [])
    (H H' : Hist j) (hh : H (Fin.last j) = H' (Fin.last j))
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (h : ∀ i, addr.2.2.2.2 = .inl i → addr.2.2.2.1 i (Finset.mem_univ i) ≠ .regular) :
    (addr.addressChildren (D := D) H H' Γ Γ' mask g g l x old new marked).cutoffMass F
      (Item5AddressFamily.allSegmentsWeight D τ keep) = 0 := by
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  rw [addressChildren, Item5AddressFamily.cutoffMass_withWickLinks_allSegments,
    Item5AddressFamily.cutoffMass_scale]
  cases hm : addr.2.2.2.2 with
  | inr k =>
    rw [addr.wickFactor_ordinary_covariance_eq_zero H H' hh Γ Γ' mask g l x k hm]
    simp
  | inl i =>
    let A (k : Fin (r + 1)) :=
      Item5ChildRequest.addressList old new marked
        (if j ≠ 0 ∧ subword ([] : SourceWord) addr.1 k = [] ∧ decide (k = i) = false
          then some j else none)
        (addr.childRequests (D := D) H H' Γ Γ' mask l x k)
    have hzero : ∀ (v : (A i).Ix), (A i).coefficient v = 0 := by
      dsimp only [A]
      rw [addr.childRequests_ordinary_inherited H H' hh Γ Γ' mask l x i hm]
      have hsite : ¬ (j ≠ 0 ∧ subword ([] : SourceWord) addr.1 i = [] ∧
          decide (i = i) = false) := by simp
      rw [ite_eq_right hsite]
      have hscalar : ¬ (addr.2.2.2.1 i (Finset.mem_univ i) = .regular ∧
          mask i (addr.childSlot l x i).legs) := fun he => h i hm he.1
      rw [ite_eq_right hscalar]
      rintro ⟨k, v⟩
      fin_cases k <;> simp [Item5ChildRequest.addressList, Item5ChildRequest.addressFamily,
        Item5AddressFamily.bind, Item5AddressFamily.scale, Item5AddressFamily.single]
    have hp : (Item5AddressFamily.product A).cutoffMass F w = 0 := by
      unfold Item5AddressFamily.cutoffMass
      apply Finset.sum_eq_zero
      intro v _
      change ‖∏ k, (A k).coefficient (v k)‖ₑ * _ = _
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (hzero (v i)), enorm_zero, zero_mul]
    change _ * (_ * (Item5AddressFamily.product A).cutoffMass F w) = _
    rw [hp, mul_zero, mul_zero]

end Item5CenteredAddress

end TiltedIsing.Impl.RG.Packet3
