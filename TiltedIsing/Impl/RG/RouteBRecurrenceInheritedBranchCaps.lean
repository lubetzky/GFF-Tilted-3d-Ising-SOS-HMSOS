-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedFullWord
public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedStrictProduct

import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedArity
import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedOrdinaryCaps
import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedFiniteness

/-! # The inherited branch from the two source-subword caps -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

private theorem branchCoefficientSeries_eq {m : ℕ} (word : SourceWord) (hw : word.length = m + 1)
    (s c₁ cΓ θ : ℝ) (hs : 0 ≤ s) (h₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (B : ∀ r, (Fin (m + 1) → Fin (r + 2)) → Fin (r + 2) → ENNReal) :
    let p r (owner : Fin (m + 1) → Fin (r + 2)) :=
      (Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} => i.val ∈ Set.range owner)).card
    let t r (owner : Fin (m + 1) → Fin (r + 2)) :=
      (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) * (cΓ / c₁) ^ ((1 - θ) * (p r owner : ℝ)) *
        s ^ (-(2 * θ * (p r owner : ℝ)))
    let a r (owner : Fin (m + 1) → Fin (r + 2)) := item5InheritedAllocationFactor word (owner ∘ Fin.cast hw)
    let w r := ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1)) * (c₁ / cΓ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2))
    (∑' r, ∑ k : Fin (r + 2), ∑ owner, (ENNReal.ofReal (t r owner) * (ENNReal.ofReal (a r owner) * w r)) *
      B r owner k) =
      ∑' r, w r * ∑ k : Fin (r + 2), ∑ owner, ENNReal.ofReal (t r owner * a r owner) * B r owner k := by
  intro p t a w
  refine tsum_congr fun r => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun owner _ => ?_
  have ht : 0 ≤ t r owner := by unfold t; positivity
  rw [ENNReal.ofReal_mul ht]
  ac_rfl

/-- The inherited branching mass has one marked full-word term, one
ordinary-marked full-word term, and the forcing term from strict
subwords. All estimates use the incoming masses of the same two runs. -/
theorem packet9_inheritedWickBranch_le_of_twoCapInputs
    {D : KernelChart} (Y P : Item5PrescribedExpansion D) (J l j : ℕ) (hj : j + 1 = J + l)
    (first second : CoefficientRgEdge) (rest : List CoefficientRgEdge)
    (A : Fin (rest.length + 2) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i, Fin (d.family.words i).length)
    {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST δ a₀ θ : ℝ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
    (hP : P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hY : Y.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hD : P.DifferenceBudget Y κWide (2 * b) ρ c₁ cΓ M 0 a₀ (fun i => a₀ * decay (1 / 32) ^ i) (j + 1))
    (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (ha₀ : 0 ≤ a₀) (hB₀ : 0 ≤ B₀)
    (hκ : 0 ≤ κ) (hb : 1 ≤ b) (hτ : 0 ≤ τ) (hM : 0 ≤ M)
    {c₁' cΓ' : ℝ} (h₁ : 0 < c₁') (hΓ : 0 < cΓ')
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ₂ : 2 * θ ≤ 1 / 4)
    (side cap : ℕ → ℝ) (K L₀ COrd C N : ℝ)
    (hK : 1 ≤ K) (hL : 0 ≤ L₀) (hOrd : 0 ≤ COrd) (hC : 0 ≤ C)
    (hside : ∀ q, 0 ≤ side q)
    (hLower : ∀ q < rest.length + 1, cap q ≤ K ∧ side q + L₀ ≤ K)
    (hA : ∀ a, Summable (fun e => ‖A a e‖) ∧ (∑' e, ‖A a e‖) ≤ N) :
    let ζ := 1 + (P.history (j + 1)).2
    let s := infraredScale D.shell (j + 1)
    let δo := (B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ
    let V := ENNReal.ofReal (COrd * (2 : ℝ) ^ (-(1 / 32 : ℝ) * J))
    let w q t := packet9RouteBSubwordWeight D.shell θ J q t * decay (1 / 4) ^ l
    let capAt q (t : Option ℕ) := ENNReal.ofReal (w q t * (if t.isNone then cap q else side q))
    let n := rest.length + 2
    let lam := c₁' / cΓ'
    (∀ e v w, ‖P.source (j + 1) e v w‖ ≤ C) →
    D.item5ShellControl (j + 1) (P.toPrimitive.paired (j + 1)) κWide c₁' cΓ' M →
    (ζ ≠ 0 ∧ ‖ζ‖ ≤ 2 ∧ 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ' / ‖ζ‖) / b) ≤ 1) →
    δo ≤ 1 → lam * δo ≤ 1 →
    2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * C * N) ≤ L₀ * decay (1 / 4) ^ l →
    ENNReal.ofReal (B₀ * (a₀ * (1 + (1 - decay (1 / 4) / decay (1 / 32))⁻¹) * decay (1 / 32) ^ j)) ≤ V →
    (∀ q (slots : Fin (q + 1) ↪o Fin n) t,
      packet9RouteBTailIncomingMass Y P (A ∘ slots) F κ b τ (j + 1) t ≤ capAt q t) →
    packet9RouteBInheritedWickMass Y P A F κ b τ j false ≤
      (capAt (n - 1) none * ENNReal.ofReal (lam * δo / 2) +
        capAt (n - 1) (some 0) * V * ENNReal.ofReal (lam / 2)) +
      ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) - 2) * (max 1 (cΓ' / c₁')) ^ n) *
        (ENNReal.ofReal (w (n - 1) none * K ^ n * max 1 COrd) *
          (ENNReal.ofReal ((max 1 lam) ^ (n + 1)) *
            ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (n + 2) * (1 / 2 : ℝ) ^ r))) := by
  intro ζ s δo V w capAt n lam hΓs hpair hz hδo hlam hLocal hV hIn
  let X := P.toPrimitive
  let Z := Y.toPrimitive
  let L (u : Option (Fin (j + 1))) := u.elim X (fun t => X.replaceBefore Z t.val)
  let R (u : Option (Fin (j + 1))) := X.replaceBefore Z (u.elim 0 (fun t => t.val + 1))
  let O (u : Option (Fin (j + 1))) (r : ℕ) (k i : Fin (r + 2)) :=
    inheritedEmptyChildBudget (L u) (R u) j F κ τ b (M * s) (fun _ => True) k i
  let T (u : Option (Fin (j + 1))) (r : ℕ) (owner : Fin n → Fin (r + 2)) (k i : Fin (r + 2)) :=
    packet9InheritedSourcedChildActivity (L u) (R u) j F κ b τ A owner k i
  let B r (owner : Fin n → Fin (r + 2)) (k : Fin (r + 2)) :=
    ∑ u, ∏ i, if i ∈ Set.range owner then T u r owner k i else O u r k i
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  have hθ' : θ ≤ 1 := by linarith only [hθ₂]
  have hδo₀ : 0 ≤ δo :=
    mul_nonneg (add_nonneg hB₀ (D.item5OrdinaryBranchLocalConstant_nonneg b M)) hδ
  have hh u : (L u).history (j + 1) = P.history (j + 1) := by
    cases u with
    | none => rfl
    | some t => exact ite_eq_right (Nat.not_lt_of_ge t.isLt.le)
  have hps u : (L u).source (j + 1) = P.source (j + 1) := by
    cases u with
    | none => rfl
    | some t => exact ite_eq_right (Nat.not_lt_of_ge t.isLt.le)
  have hpg u : (L u).paired (j + 1) = P.toPrimitive.paired (j + 1) := by
    cases u with
    | none => rfl
    | some t => exact ite_eq_right (Nat.not_lt_of_ge t.isLt.le)
  have hOrdRow r (k i : Fin (r + 2)) u (hi : i ≠ k) : O u r k i ≤ ENNReal.ofReal δo :=
    packet9_inheritedOrdinarySibling_le_of_commonPredecessors k i hi hCommon P Y j F u
      hδ hδε hb hM hB₀ hP hY hD
  have hOrdSum r (k : Fin (r + 2)) : (∑ u, O u r k k) ≤ V :=
    (packet9_inheritedOrdinaryChild_sum_le_of_commonPredecessors k hCommon P Y j F
      hδ hδε ha₀ hB₀ hP hY hD).trans hV
  have hO u r (k i : Fin (r + 2)) : O u r k i < ⊤ :=
    packet9_inheritedEmptyChild_lt_top_of_commonPredecessors k i hCommon P Y j F u
      hδ hδε hb hM ha₀ hB₀ hP hY hD
  have hT u r (owner : Fin n → Fin (r + 2)) (k i : Fin (r + 2)) (hi : i ∈ Set.range owner) :
      T u r owner k i < ⊤ :=
    packet9_inheritedSourcedChild_lt_top_of_incoming Y P j F A owner k i hi
      hκ hb₀ hC (fun a => (hA a).1) (fun q slots t => (hIn q slots t).trans_lt ENNReal.ofReal_lt_top)
      u (by rw [hps u]; exact hΓs)
  have hW := packet9_inheritedWickBranch_le_of_finiteChildActivities P Y j pivot A F first (second :: rest) rfl
    hκ (zero_lt_one.trans_le hb) hτ hRate hWide hθ hθ' h₁ hΓ hM
    (fun u => by rw [hpg u]; exact hpair)
    (fun u => by
      change 1 + ((L u).history (j + 1)).2 ≠ 0 ∧
        1 / Real.sqrt (2 * ‖1 + ((L u).history (j + 1)).2‖) +
          4 * (Real.sqrt (cΓ' / ‖1 + ((L u).history (j + 1)).2‖) / b) ≤ 1
      rw [hh u]
      exact ⟨hz.1, hz.2.2⟩) hT hO
  have hn : n - 1 = rest.length + 1 := by unfold n; omega
  let idSlots := (OrderIso.refl (Fin n)).toOrderEmbedding
  have hId : A ∘ idSlots = A := rfl
  have hInFull t :
      packet9RouteBTailIncomingMass Y P A F κ b τ (j + 1) t ≤ capAt (n - 1) t := by
    have hi := hIn (rest.length + 1) idSlots t
    rw [hId] at hi
    simpa only [hn] using hi
  have hFull r owner (k : Fin (r + 2)) (hk : (item5AllocationSlots owner k).length = n) :
      B r owner k ≤ capAt (n - 1) none * ENNReal.ofReal δo ^ (r + 1) := by
    have he := packet9_inheritedFullMarkedProduct_sum_le_of_ordinaryCaps P Y j F A owner k hk hb₀
      (ENNReal.ofReal δo) (fun u i hi => hOrdRow r k i u hi)
    exact he.trans (mul_le_mul' (hInFull none) le_rfl)
  have hSibling r owner (k d : Fin (r + 2)) (hdk : d ≠ k)
      (hd : (item5AllocationSlots owner d).length = n) :
      B r owner k ≤ capAt (n - 1) (some 0) * V * ENNReal.ofReal δo ^ r := by
    have hi (p : ℕ) :
        packet9RouteBTailIncomingMass Y P A F κ b τ (j + 1) (some p) ≤ capAt (n - 1) (some 0) := by
      simpa only [capAt, w, packet9RouteBSubwordWeight, Option.isNone_some] using hInFull (some p)
    have he := packet9_inheritedFullSiblingProduct_sum_le_of_incomingCaps P Y j F A owner k d hdk hd
      hCommon hδ hδε ha₀ hB₀ hb₀ hP hY hD _ _ hi (fun u i hik _ => hOrdRow r k i u hik)
    refine he.trans ((mul_le_mul' le_rfl hV).trans_eq ?_)
    ac_rfl
  have hStrict r owner (k : Fin (r + 2)) (hk : ∀ i, (item5AllocationSlots owner i).length < n) :=
    packet9_inheritedStrictProduct_le_of_subwordCaps Y P J l j hj F A owner k hk
      hκ hb₀ hC hθ₂ (fun _ => κ) (fun _ => τ) (fun _ => le_rfl) (fun _ => le_rfl)
      side cap K L₀ COrd hK hL hOrd hside hLower (ENNReal.ofReal δo) hA
      (fun u => by rw [hps u]; exact hΓs) (fun u => by rw [hh u]; exact hz.2.1)
      hIn hLocal (fun u i hi => hOrdRow r k i u hi) (hOrdSum r k)
  have he := branchCoefficientSeries_eq (first :: second :: rest) rfl s c₁' cΓ' θ hs h₁ hΓ B
  refine hW.trans (he.le.trans ?_)
  refine packet9_inheritedAritySeries_le_of_switchProducts first (second :: rest) s c₁' cΓ' θ δo
    _ _ V _ hs h₁ hΓ hθ hθ' hδo₀ hδo hlam B hFull hSibling ?_
  intro r owner k hlt
  simpa only [ENNReal.ofReal_pow hδo₀, hn, w] using hStrict r owner k hlt

end TiltedIsing.Impl.RG.Weak51
end
