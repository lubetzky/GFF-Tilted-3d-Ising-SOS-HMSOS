-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedAllocationCaps
public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedMerger

import Mathlib.Tactic

/-! # Apply the lower-order caps at a strict inherited allocation -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The strict inherited allocation uses only lower-order caps. One
marked gain remains after the parent pin powers and the switch sum. -/
theorem packet9_inheritedStrictProduct_le_of_subwordCaps
    {D : KernelChart} {m r : ℕ} (Y P : Item5PrescribedExpansion D) (J l j : ℕ)
    (hj : j + 1 = J + l) (F : Item5Cutoff) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (owner : Fin (m + 1) → Fin (r + 2)) (k : Fin (r + 2))
    (hstrict : ∀ i, (item5AllocationSlots owner i).length < m + 1)
    {κ b τ M C N θ : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hC : 0 ≤ C) (hθ : 2 * θ ≤ 1 / 4)
    (κs τs : ℕ → ℝ) (hκs : ∀ q, κ ≤ κs q) (hτs : ∀ q, τ ≤ τs q)
    (side cap : ℕ → ℝ) (K L₀ COrd : ℝ) (hK : 1 ≤ K) (hL : 0 ≤ L₀) (hOrd : 0 ≤ COrd)
    (hside : ∀ q, 0 ≤ side q) (hLower : ∀ q < m, cap q ≤ K ∧ side q + L₀ ≤ K)
    (δ : ENNReal) (hA : ∀ a, Summable (fun e => ‖A a e‖) ∧ (∑' e, ‖A a e‖) ≤ N) :
    let X := P.toPrimitive
    let Z := Y.toPrimitive
    let s := infraredScale D.shell (j + 1)
    let L (u : Option (Fin (j + 1))) := u.elim X (fun t => X.replaceBefore Z t.val)
    let R (u : Option (Fin (j + 1))) := X.replaceBefore Z (u.elim 0 (fun t => t.val + 1))
    let E u i := inheritedEmptyChildBudget (L u) (R u) j F κ τ b (M * s) (fun _ => True) k i
    let w q t := packet9RouteBSubwordWeight D.shell θ J q t * decay (1 / 4) ^ l
    let capAt q (t : Option ℕ) := ENNReal.ofReal (w q t * (if t.isNone then cap q else side q))
    let V := ENNReal.ofReal (COrd * (2 : ℝ) ^ (-(1 / 32 : ℝ) * J))
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} =>
      i.val ∈ Set.range owner)).card
    (∀ u e v w, ‖(L u).source (j + 1) e v w‖ ≤ C) →
    (∀ u, ‖1 + ((L u).history (j + 1)).2‖ ≤ 2) →
    (∀ q (slots : Fin (q + 1) ↪o Fin (m + 1)) t,
      packet9RouteBTailIncomingMass Y P (A ∘ slots) F (κs q) b (τs q) (j + 1) t ≤ capAt q t) →
    2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * C * N) ≤ L₀ * decay (1 / 4) ^ l →
    (∀ u i, i ≠ k → E u i ≤ δ) → (∑ u, E u k) ≤ V →
    ENNReal.ofReal (s ^ (-(2 * θ * (p : ℝ)))) *
      (∑ u, ∏ i, if i ∈ Set.range owner then
        packet9InheritedSourcedChildActivity (L u) (R u) j F κ b τ A owner k i else E u i) ≤
      ENNReal.ofReal (w m none * K ^ (m + 1) * max 1 COrd) * δ ^ inheritedOrdinaryCount owner k k := by
  intro X Z s L R E w capAt V p hΓ hζ hIn hLocal hE hV
  let active := Finset.univ.filter (fun i : Fin (r + 2) => i ∈ Set.range owner)
  let tag := if k ∈ active then some k else none
  let q i := (item5AllocationSlots owner i).length - 1
  let B u i := if i ∈ Set.range owner then
    packet9InheritedSourcedChildActivity (L u) (R u) j F κ b τ A owner k i else E u i
  have hactive i : i ∈ active ↔ i ∈ Set.range owner := by simp [active]
  have hm : 0 < m := by
    have hpos := List.length_pos_of_mem (item5AllocationSlots_mem owner (owner 0) ⟨0, rfl⟩)
    have h := hstrict (owner 0)
    omega
  have hq i : q i < m := by
    have h := hstrict i
    unfold q
    omega
  have hw n t : 0 ≤ w n t := by
    have hs : 0 < infraredScale D.shell J := div_pos D.shell.dStar.property (by positivity)
    unfold w packet9RouteBSubwordWeight
    refine mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) ?_) (pow_nonneg (decay_pos _).le _)
    split <;> positivity
  have hlocal :
      ENNReal.ofReal (2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * C * N)) ≤
      ENNReal.ofReal (w 0 (some 0) * L₀) := by
    apply ENNReal.ofReal_le_ofReal
    have hzero : w 0 (some 0) = decay (1 / 4) ^ l := by simp [w, packet9RouteBSubwordWeight]
    rw [hzero]
    simpa only [mul_comm L₀ (decay (1 / 4) ^ l)] using hLocal
  have hmark :
      (∑ u, B u k) ≤ if k ∈ active then
        ENNReal.ofReal (w (q k) (if tag = some k then none else some 0) * K) else V := by
    by_cases hk : k ∈ active
    · have hk' := (hactive k).mp hk
      have hc := packet9_inheritedAllocatedSource_le_of_subwordCaps Y P j F A owner k k hk'
        hκ hb hC κs τs hκs hτs capAt hA hIn hΓ hζ
      have hck :
          (∑ u, packet9InheritedSourcedChildActivity (L u) (R u) j F κ b τ A owner k k) ≤
            capAt (q k) none := by simpa only [ite_eq_left rfl, ite_true, q] using hc
      simp only [B, hk', ite_true, tag, hk]
      exact hck.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (hLower _ (hq k)).1 (hw _ none)))
    · have hk' := mt (hactive k).mpr hk
      simpa only [B, hk', hk, ite_false] using hV
  have hrest (u i) (hi : i ≠ k) : B u i ≤ if i ∈ active then
      ENNReal.ofReal (w (q i) (if tag = some i then none else some 0) * K) else δ := by
    by_cases ha : i ∈ active
    · have ha' := (hactive i).mp ha
      have ht : tag ≠ some i := by
        by_cases hk : k ∈ active
        · intro he
          have he' : some k = some i := by simpa only [tag, hk, ite_true] using he
          exact hi (Option.some.inj he').symm
        · simp [tag, hk]
      let cursor := if i < k then some (u.elim 0 (fun t => t.val + 1) + 1)
        else u.elim (some 0) (fun t => some (t.val + 1))
      have hc := packet9_inheritedAllocatedSource_le_of_subwordCaps Y P j F A owner k i ha'
        hκ hb hC κs τs hκs hτs capAt hA hIn hΓ hζ
      have hci :
          packet9InheritedSourcedChildActivity (L u) (R u) j F κ b τ A owner k i ≤
            capAt (q i) cursor +
              if q i = 0 then ENNReal.ofReal (2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) *
                b ^ 2 * s * C * N)) else 0 := by
        rw [ite_eq_right hi] at hc
        simpa only [q, cursor] using hc u
      have hcursor : capAt (q i) cursor = ENNReal.ofReal (w (q i) (some 0) * side (q i)) := by
        cases u <;> by_cases hik : i < k <;>
          simp only [capAt, w, cursor, hik, ite_true, ite_false, Option.elim_none, Option.elim_some,
            packet9RouteBSubwordWeight, Option.isNone_some, Bool.false_eq_true]
      simp only [B, ha, ha', ht, ite_true, ite_false]
      rw [hcursor] at hci
      refine hci.trans ?_
      by_cases hz : q i = 0
      · simp only [hz, ite_true]
        refine (add_le_add le_rfl hlocal).trans ?_
        rw [← ENNReal.ofReal_add (mul_nonneg (hw _ _) (hside _)) (mul_nonneg (hw _ _) hL),
          ← mul_add]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((hz ▸ hLower _ (hq i)).2) (hw _ _))
      · rw [ite_eq_right hz, add_zero]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_right hL).trans (hLower _ (hq i)).2) (hw _ _))
    · have ha' := mt (hactive i).mpr ha
      simpa only [B, ha, ha', ite_false] using hE u i hi
  simpa only [s, hj, w, V] using packet9_inheritedMerger_sum_le_of_uniformChildCaps
    D.shell J l owner k hθ B K COrd hK hOrd δ hrest hmark

end TiltedIsing.Impl.RG.Weak51
end
