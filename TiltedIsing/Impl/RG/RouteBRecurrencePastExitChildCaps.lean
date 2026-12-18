-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedAllocationCaps
public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedMerger

import Mathlib.Tactic

/-! # Apply the incoming source caps in the past scalar allocations -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

private theorem vacuumMerger_sum_le_of_uniformChildCaps
    {U : Type} [Fintype U] {m r : ℕ}
    (D : InfraredShellData) (J l : ℕ) (owner : Fin (m + 1) → Fin (r + 1))
    (k : Fin (r + 1)) {θ : ℝ} (hθ : 2 * θ ≤ 1 / 4)
    (B : U → Fin (r + 1) → ENNReal) (K C : ℝ)
    (hK : 1 ≤ K) (hC : 0 ≤ C) (δ : ENNReal) :
    let active := Finset.univ.filter (fun i : Fin (r + 1) => i ∈ Set.range owner)
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} =>
      i.val ∈ Set.range owner)).card
    let tag := if k ∈ active then some k else none
    let g := (2 : ℝ) ^ (-(1 / 32 : ℝ) * J)
    let V := ENNReal.ofReal (C * g)
    let W i := packet9RouteBSubwordWeight D θ J ((item5AllocationSlots owner i).length - 1)
      (if tag = some i then none else some 0) * decay (1 / 4) ^ l
    (∀ u i, i ≠ k → B u i ≤ if i ∈ active then ENNReal.ofReal (W i * K) else δ) →
    ((∑ u, B u k) ≤ if k ∈ active then ENNReal.ofReal (W k * K) else V) →
    ENNReal.ofReal (infraredScale D (J + l) ^ (-(2 * θ * (p : ℝ)))) *
      (∑ u, ∏ i, B u i) ≤
    ENNReal.ofReal (packet9RouteBSubwordWeight D θ J m none * decay (1 / 4) ^ l *
      K ^ (m + 1) * max 1 C) * δ ^ ((Finset.univ.erase k) \ active).card := by
  intro active p tag g V W hB hV
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have h := packet9_inheritedMerger_sum_le_of_childCaps D J l owner k hθ B
    (fun _ => K) (fun _ => hK₀) V δ hB hV
  have hactive : active = Finset.univ.image owner := by
    ext i
    simp [active, Set.mem_range]
  have hpK : (∏ _ ∈ active, K) ≤ K ^ (m + 1) := by
    rw [Finset.prod_const]
    apply pow_le_pow_right₀ hK
    rw [hactive]
    exact Finset.card_image_le.trans_eq (by simp)
  have hW t : 0 ≤ packet9RouteBSubwordWeight D θ J m t * decay (1 / 4) ^ l := by
    have hs : 0 < infraredScale D J := div_pos D.dStar.property (by positivity)
    unfold packet9RouteBSubwordWeight
    refine mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) ?_) (pow_nonneg (decay_pos _).le _)
    split <;> positivity
  refine h.trans ?_
  apply mul_le_mul' ?_ le_rfl
  by_cases hk : k ∈ active
  · simp only [active] at hk
    simp only [tag, active, hk, ite_true, Option.isSome_some, Bool.true_eq, one_mul]
    exact ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left hpK (hW none)).trans
        (le_mul_of_one_le_right (by positivity [hW none]) (le_max_left ..)))
  · simp only [active] at hk
    simp only [tag, active, hk, ite_false, Option.isSome_none, Bool.false_eq_true, V]
    rw [← ENNReal.ofReal_mul (by unfold g; positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he :
        g * (packet9RouteBSubwordWeight D θ J m (some 0) * decay (1 / 4) ^ l) =
          packet9RouteBSubwordWeight D θ J m none * decay (1 / 4) ^ l := by
      unfold g packet9RouteBSubwordWeight
      simp only [Option.isNone_some, Option.isNone_none, Bool.false_eq_true, ite_false, ite_true, mul_one]
      ring
    calc
      _ = (g * (packet9RouteBSubwordWeight D θ J m (some 0) * decay (1 / 4) ^ l)) *
          (∏ _ ∈ active, K) * C := by ring
      _ = _ := by rw [he]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hpK (hW none))
        (le_max_right ..) hC (mul_nonneg (hW none) (pow_nonneg hK₀ _))

/-- The past scalar exit uses the marked child sum and the unmarked
siblings with the same old-unit subword caps. The scalar output can
charge the whole tested word, including a full-word allocation. -/
theorem packet9_pastVacuumProduct_le_of_subwordCaps
    {D : KernelChart} {m r : ℕ} (Y P : Item5PrescribedExpansion D) (J l j : ℕ)
    (hj : j + 1 = J + l) (F : Item5Cutoff) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (owner : Fin (m + 1) → Fin (r + 1)) (k : Fin (r + 1))
    {κ b τ M C N θ : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hC : 0 ≤ C) (hθ : 2 * θ ≤ 1 / 4)
    (κs τs : ℕ → ℝ) (hκs : ∀ q, κ ≤ κs q) (hτs : ∀ q, τ ≤ τs q)
    (side cap : ℕ → ℝ) (K L₀ COrd : ℝ) (hK : 1 ≤ K) (hL : 0 ≤ L₀) (hOrd : 0 ≤ COrd)
    (hside : ∀ q, 0 ≤ side q) (hCaps : ∀ q ≤ m, cap q ≤ K ∧ side q + L₀ ≤ K)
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
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} =>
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
      ENNReal.ofReal (w m none * K ^ (m + 1) * max 1 COrd) * δ ^ ((Finset.univ.erase k) \
        Finset.univ.filter (fun i : Fin (r + 1) => i ∈ Set.range owner)).card := by
  intro X Z s L R E w capAt V p hΓ hζ hIn hLocal hE hV
  let active := Finset.univ.filter (fun i : Fin (r + 1) => i ∈ Set.range owner)
  let tag := if k ∈ active then some k else none
  let q i := (item5AllocationSlots owner i).length - 1
  let B u i := if i ∈ Set.range owner then
    packet9InheritedSourcedChildActivity (L u) (R u) j F κ b τ A owner k i else E u i
  have hactive i : i ∈ active ↔ i ∈ Set.range owner := by simp [active]
  have hq i : q i ≤ m := by
    have ha : (item5AllocationSlots owner i).length ≤ m + 1 := by
      refine (Finset.single_le_sum (f := fun t => (item5AllocationSlots owner t).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq ?_
      exact allocationLength_sum (m + 1) (r + 1) owner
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
        (hCaps _ (hq k)).1 (hw _ none)))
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
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((hz ▸ hCaps _ (hq i)).2) (hw _ _))
      · rw [ite_eq_right hz, add_zero]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_right hL).trans (hCaps _ (hq i)).2) (hw _ _))
    · have ha' := mt (hactive i).mpr ha
      simpa only [B, ha, ha', ite_false] using hE u i hi
  simpa only [s, hj, w, V] using vacuumMerger_sum_le_of_uniformChildCaps
    D.shell J l owner k hθ B K COrd hK hOrd δ hrest hmark

end TiltedIsing.Impl.RG.Weak51
end
