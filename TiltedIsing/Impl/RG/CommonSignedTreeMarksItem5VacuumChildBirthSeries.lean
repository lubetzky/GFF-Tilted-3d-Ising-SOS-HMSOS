-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumChildBirthAllocation

/-! # The scalar child-mark series on the original cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

open Item5BranchPlacementLabel

/-- At a positive-shell birth, sum the selected-child part of the
original weighted scalar cutoff over all allocations, component tuples
and arities. The resulting numerical series uses the complete component
sum of the same child activities as the field-bearing estimate. -/
theorem weightedVacuumChildBirth_le_componentSeries_of_predecessors {D : KernelChart} {m : ℕ}
    (P Q : Item5PrimitivePrefix D) (j : ℕ)
    (e : SourceWord) (he : e.length = m + 1)
    (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) (u : Pt)
    {κ τ b c₁ cΓ M C Δ : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (pred : ∀ r, (Fin (m + 1) → Fin (r + 1)) → Fin (r + 1) → Bool → Fin (r + 1) → ENNReal) :
    let J := j + 1
    let X := P.replaceBefore Q J
    let Y := P.replaceBefore Q (J + 1)
    let H : Hist J := fun t => X.history t.val
    let K : Hist J := fun t => Y.history t.val
    let ζ := 1 + KernelChart.z H
    let ξ := 1 + KernelChart.z K
    let s := infraredScale D.shell J
    let t := infraredScale D.shell (J + 1)
    let R := M * s
    let keep (flag : Bool) (ts : List (Option ℕ)) := flag = true → ∃ p ∈ ts, p ∈ tags
    let w flag := Item5AddressFamily.allSegmentsWeight D τ (keep flag)
    let side (r : ℕ) (k i : Fin (r + 1)) := if i < k then Y else X
    let l (r : ℕ) (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1)) :=
      (item5AllocationSlots owner i).length
    let emptyPred flag := Item5OrdinaryRow.mass (emptyBirthPredecessorRows X J F τ (keep flag)) κ b s s
    let B r owner k c flag i := birthChildComponentCap X Y j F κ τ b R C Δ M
      (keep flag) k i (c i) (l r owner i) (pred r owner k flag i)
    let row (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1)) (v : Item5VacuumRootedLabel d m) :=
      let out := (item5VacuumRootedLabelEquiv d u).symm v
      Item5Observation.weightedVacuumRow X Y J F κ τ tag tags
        (item5VacuumPinnedWord out.1) ⟨⟨r, d⟩, out.2⟩
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 →
    4 * ((17 / 16 : ℝ) * (Real.sqrt (cΓ / ‖ζ‖) / b)) ≤ 1 / 2 →
    D.item5ShellControl J (X.paired J) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M →
    ‖(Y.history J).1‖ ≤ 1 →
    (∀ e v w, ‖Y.source J e v w - X.source J e v w‖ ≤ Δ) →
    (∀ r k i e v w, ‖(side r k i).source J e v w‖ ≤ C) →
    (∀ flag, emptyPred flag < ⊤) →
    (∀ r owner k flag i, i ≠ k → l r owner i = 0 → Item5OrdinaryRow.mass
      ((side r k i).inheritedOrdinaryRegularRows (side r k i) J F τ (keep flag) k i) κ b s s < ⊤) →
    (∀ r owner k flag i, i ≠ k → l r owner i = 0 → D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => (side r k i).inheritedTaylorChild (side r k i) J F τ (keep flag) k i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∀ r owner k flag i o, l r owner i = o + 1 →
      let V := if i = k then X else side r k i
      Env (item5RelativeOccurrenceRow (V.addressRemainder J)
        (D.item5PositiveAddressTransport.remainder V J o) F (w flag) κ b s s) (pred r owner k flag i)) →
    (∀ r owner k c flag i, B r owner k c flag i < ⊤) →
    let cap r owner k flag i := ∑ c ∈ Item5InputComponent.all, B r owner k (fun _ => c) flag i
    ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1))) *
      (∑' r : ℕ, ∑' d : SourceRGVacuumColorDatum (r + 1),
        ∑ owner : Fin (m + 1) → Fin (r + 1), ∑ h : ChannelIx d.family,
        ∑' c : Fin (r + 1) → Item5InputComponent, ∑ k : Fin (r + 1), ∑' z, ∑' x,
          row r d ⟨owner, ⟨h, c, .inl k⟩, z, x⟩) ≤
      ∑' r : ℕ, ∑ owner : Fin (m + 1) → Fin (r + 1), ∑ k : Fin (r + 1),
        ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) *
          ((m + 1).factorial : ℝ)⁻¹ * ∏ i, ((l r owner i).factorial : ℝ)) *
        ENNReal.ofReal ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r) *
        (if tag then ∑ p, ∏ i, cap r owner k (i == p) i else ∏ i, cap r owner k false i) := by
  intro J X Y H K ζ ξ s t R keep w side l emptyPred B row
    hx hy hmax hreserve hg hK hΔ hC hEmpty hReg hTaylor hPred hFinite cap
  let product (r : ℕ) (a : Bool → Fin (r + 1) → ENNReal) :=
    if tag then ∑ p, ∏ i, a (i == p) i else ∏ i, a false i
  let W r owner := ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) *
    ((m + 1).factorial : ℝ)⁻¹ * ∏ i, ((l r owner i).factorial : ℝ)) *
    ENNReal.ofReal ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r)
  let scale := ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1)))
  let block r d owner k (c : Fin (r + 1) → Item5InputComponent) :=
    ∑ h : ChannelIx d.family, ∑' z, ∑' x, row r d ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
  have hblock r owner k c : scale * (∑' d, block r d owner k c) ≤
      W r owner * product r (B r owner k c) :=
    sum_vacuumChildBirth_le_of_predecessors P Q j e he owner c k F tags tag u
      hκ hτ hb hc₁ hcΓ hM (pred r owner k) hx hy hmax hreserve hg hK hΔ
      (hC r k) (fun flag _ => hEmpty flag) (hReg r owner k) (hTaylor r owner k)
      (hPred r owner k) (hFinite r owner k c)
  have hprod r owner k (f : Fin (r + 1) → Bool) :
      (∑' c : Fin (r + 1) → Item5InputComponent, ∏ i, B r owner k c (f i) i) =
        ∏ i, cap r owner k (f i) i :=
    inheritedChildLabelCap_tsum_componentProduct
      (fun flag i c => B r owner k (fun _ => c) flag i) f
  have hprod' r owner k :
      (∑' c, product r (B r owner k c)) = product r (cap r owner k) := by
    cases tag
    · exact hprod r owner k (fun _ => false)
    · change (∑' c, ∑ p, ∏ i, B r owner k c (i == p) i) = ∑ p, ∏ i, cap r owner k (i == p) i
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      exact Finset.sum_congr rfl fun p _ => hprod r owner k (fun i => i == p)
  have hpack r d owner :
      (∑ h : ChannelIx d.family, ∑' c : Fin (r + 1) → Item5InputComponent, ∑ k : Fin (r + 1),
        ∑' z, ∑' x, row r d ⟨owner, ⟨h, c, .inl k⟩, z, x⟩) =
        ∑ k : Fin (r + 1), ∑' c, block r d owner k c := by
    simp_rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ =>
      (Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)).symm
  have hpacked r d :
      (∑ owner : Fin (m + 1) → Fin (r + 1), ∑ h : ChannelIx d.family,
        ∑' c : Fin (r + 1) → Item5InputComponent, ∑ k : Fin (r + 1), ∑' z, ∑' x,
          row r d ⟨owner, ⟨h, c, .inl k⟩, z, x⟩) =
        ∑ owner : Fin (m + 1) → Fin (r + 1), ∑ k : Fin (r + 1), ∑' c, block r d owner k c :=
    Finset.sum_congr rfl fun owner _ => hpack r d owner
  simp_rw [hpacked]
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro r
  simp_rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), Finset.mul_sum]
  refine Finset.sum_le_sum fun owner _ => Finset.sum_le_sum fun k _ => ?_
  rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun c => hblock r owner k c).trans_eq ?_
  rw [ENNReal.tsum_mul_left, hprod']

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
