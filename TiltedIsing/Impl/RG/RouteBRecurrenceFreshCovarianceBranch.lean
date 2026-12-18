-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshCovarianceTestedArity
public import TiltedIsing.Impl.RG.RouteBRecurrenceUntouchedArity
public import TiltedIsing.Impl.RG.RouteBRecurrenceUntouchedProducts

import Mathlib.Tactic

/-! # Sum the arities of the fresh covariance branch -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The line and residual-entry branch pays its chronological activity
once. The full-word allocations keep the incoming unmarked cap and the
strict allocations use only the lower-order subword bounds. -/
theorem packet9_freshCovarianceBranch_le_of_subwordInputs :
    ∃ K : ℝ, 0 < K ∧
    ∀ {D : KernelChart} (P Q : Item5PrescribedExpansion D) (J l j : ℕ) (hj : j + 1 = J + l)
    (pivot : ∀ (n : ℕ) (d : JetKernelOneStepColorDatum (n + 2)) i, Fin (d.family.words i).length)
    (sibling : (r : ℕ) → Fin (r + 2) → Fin (r + 2)) (hsibling : ∀ r i, i ≠ sibling r i)
    (first : CoefficientRgEdge) (rest : List CoefficientRgEdge)
    (F : Item5Cutoff)
    (A : Fin (rest.length + 1) → CoefficientRgEdge → ℂ)
    {κ τ b κWide c₁ cΓ M θ δ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hP : D.item5ShellControl (j + 1) (P.oldPair (j + 1)) κWide c₁ cΓ M)
    (hQ : D.item5ShellControl (j + 1) (Q.oldPair (j + 1)) κWide c₁ cΓ M)
    (hScaledP : D.item5ShellControl (j + 1) (P.toPrimitive.paired (j + 1)) κWide c₁ cΓ M)
    (hScaledQ : D.item5ShellControl (j + 1) (Q.toPrimitive.paired (j + 1)) κWide c₁ cΓ M)
    (hPQ : P.RelativePairing Q (j + 1) κWide c₁ cΓ M δ)
    (hζP : 1 + (P.history (j + 1)).2 ≠ 0) (hζQ : 1 + (Q.history (j + 1)).2 ≠ 0)
    (hU : max ‖1 + (P.history (j + 1)).2‖ ‖1 + (Q.history (j + 1)).2‖ ≤ 17 / 16)
    (δo U₀ K₀ : ℝ) (hδo : 0 ≤ δo) (hδo' : δo ≤ 1) (hδsmall : c₁ / cΓ * δo ≤ 1)
    (hK₀ : 1 ≤ K₀) (hθ₂ : 2 * θ ≤ 1 / 4),

    let d := j + 1
    let X := P.toPrimitive.replaceBefore Q.toPrimitive d
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (d + 1)
    let H : Hist d := fun a => Y.history a.val
    let s := infraredScale D.shell d
    let t := s / 2
    let ζ := 1 + KernelChart.z H
    let U := packet9SourcedCutoffInput (D := D) H (Y.source d) F τ (fun _ => True) (Y.addressRemainder d)
    let ordinary r i c := emptyChildLabelMass Y Y j F κ τ b (M * s) (fun _ => True) (sibling r i) i c
    let m := rest.length
    let n := m + 1
    let S r (owner : Fin n → Fin (r + 2)) i :=
      packet9TestedPositiveCoverMass U (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s
    let E r i := ∑ c ∈ Item5CenteredState.selection D d [], ∑' n, ∑ l, ordinary r i c n l
    let w q := packet9RouteBSubwordWeight D.shell θ J q (some 0) * decay (1 / 4) ^ l
    let lam := c₁ / cΓ
    let activity := ‖1 + (Q.history d).2‖ * δ + ‖(Q.history d).2 - (P.history d).2‖
    let W := X.sourceWickAddresses Y d false
    let R := item5RelativeOccurrenceRow W (D.item5PositiveAddressTransport.wick X Y d false m)
      F (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t
    ζ ≠ 0 →
    (17 / 16 : ℝ) ^ 2 * (1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ / ‖ζ‖) / b)) ≤ 1 →
    (∀ r i, Item5OrdinaryRow.mass
      (Y.inheritedOrdinaryRegularRows Y d F τ (fun _ => True) (sibling r i) i) κ b s s < ⊤) →
    (∀ r i, D.loc = .taylor →
      Item5OrdinaryRow.mass (fun v => Y.inheritedTaylorChild Y d F τ (fun _ => True) (sibling r i) i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∀ r i, E r i ≤ ENNReal.ofReal δo) →
    (∀ r (owner : Fin n → Fin (r + 2)) i, i ∈ Set.range owner →
      let q := (item5AllocationSlots owner i).length - 1
      S r owner i ≤ ENNReal.ofReal (w q * (if q = m then U₀ else K₀))) →
    ENNReal.ofReal (t ^ (2 - (n : ℝ))) *
      (∑' (u : Pt) (a : Σ p : Item5RelativeSourceSlot m, (W (p.atAnchor 0)).Ix),
        if X.sourceWickMarkKind Y d false (a.1.atAnchor 0) a.2 = .child then 0
        else R u a * packet9RelativeSourceTest A u a.1) ≤
      (ENNReal.ofReal activity * ENNReal.ofReal K) *
        (ENNReal.ofReal (w m * U₀) * ENNReal.ofReal (lam * δo / 2) +
          ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) - 2) * (max 1 (cΓ / c₁)) ^ n) *
            (ENNReal.ofReal (w m * K₀ ^ n) * (ENNReal.ofReal ((max 1 lam) ^ (n + 1)) *
              ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (n + 2) * (1 / 2 : ℝ) ^ r)))) := by
  obtain ⟨K, hK, hArity⟩ := packet9_groupedFreshCovariance_testedArity_le_of_coverMass
  refine ⟨K, hK, ?_⟩
  intro D P Q J l j hj pivot sibling hsibling first rest F A κ τ b κWide c₁ cΓ M θ δ
    hb hκ hτ hRate hWide hθ hθ' h₁ hΓ hM hδ hP hQ hScaledP hScaledQ hPQ hζP hζQ hU
    δo U₀ K₀ hδo hδo' hδsmall hK₀ hθ₂
    d X Y H s t ζ U ordinary m n S E w lam activity W R hζ hReserve hreg hTaylor hE hS
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hact : 0 ≤ activity := by unfold activity; positivity
  let B r (owner : Fin n → Fin (r + 2)) :=
    ∏ i, if i ∈ Set.range owner then S r owner i else E r i
  have hFull r (owner : Fin n → Fin (r + 2))
      (hfull : (item5AllocationSlots owner (owner 0)).length = n) :
      B r owner ≤ ENNReal.ofReal (w m * U₀) * ENNReal.ofReal δo ^ (r + 1) := by
    apply packet9_untouchedFullProduct_le owner (S r owner) (E r) _ _ hfull
    · have h := hS r owner (owner 0) ⟨0, rfl⟩
      simpa only [hfull, n, Nat.add_sub_cancel, if_true] using h
    · exact fun i _ => hE r i
  let pins r (owner : Fin n → Fin (r + 2)) :=
    (Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} => i.val ∈ Set.range owner)).card
  have hStrict r (owner : Fin n → Fin (r + 2))
      (hstrict : ∀ i, (item5AllocationSlots owner i).length < n) :
      ENNReal.ofReal (s ^ (-(2 * θ * (pins r owner : ℝ)))) * B r owner ≤
        ENNReal.ofReal (w m * K₀ ^ n) * ENNReal.ofReal
          (δo ^ inheritedOrdinaryCount owner (owner 0) (owner 0)) := by
    have h := packet9_untouchedStrictProduct_le D.shell J l owner hθ₂ hK₀ hδo (S r owner) (E r)
    have htest (i : Fin (r + 2)) (hi : i ∈ Set.range owner) :
        S r owner i ≤ ENNReal.ofReal (w ((item5AllocationSlots owner i).length - 1) * K₀) := by
      obtain ⟨a, ha⟩ := hi
      have hp := List.length_pos_of_mem (item5AllocationSlots_mem owner i ⟨a, ha⟩)
      have hl := hstrict i
      have hq : (item5AllocationSlots owner i).length - 1 ≠ m := by
        unfold n at hl
        omega
      simpa only [hq, ite_false] using hS r owner i ⟨a, ha⟩
    have hb' := h (fun i hi => htest i (Finset.mem_filter.mp hi).2) (fun i _ => hE r i)
    simpa only [← hj, s, B, pins, w, n] using hb'
  have hsum := packet9_untouchedAritySeries_le_of_products first rest s c₁ cΓ θ δo
    (ENNReal.ofReal (w m * U₀)) (ENNReal.ofReal (w m * K₀ ^ n)) hs.le h₁ hΓ hθ hθ' hδo hδo' hδsmall
    B hFull hStrict
  let row := packet9CovarianceColourFibreMass X Y d A pivot F κ b τ s t
  let O := ENNReal.ofReal (t ^ (2 - (n : ℝ)))
  have hcover := packet9_testedFreshCovarianceRows_le_colourFibres X Y d A pivot F κ b τ s t row
    (fun _ => le_rfl)
  let wA r := ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1)) * lam ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2))
  let pin r (owner : Fin n → Fin (r + 2)) :=
    (2 : ℝ) ^ ((n : ℝ) - 2) * (cΓ / c₁) ^ ((1 - θ) * (pins r owner : ℝ)) *
      s ^ (-(2 * θ * (pins r owner : ℝ)))
  let alloc r (owner : Fin n → Fin (r + 2)) := item5InheritedAllocationFactor (first :: rest) owner
  have harity r (owner : Fin n → Fin (r + 2)) :
      (∑' (c : Fin (r + 2) → Item5InputComponent) (d' : JetKernelOneStepColorDatum (r + 2))
        (π : Equiv.Perm (Fin d'.external)) (h : ChannelIx d'.family), O * row ⟨r, owner, c, d', π, h⟩) ≤
      (ENNReal.ofReal activity * ENNReal.ofReal K) * (wA r * (ENNReal.ofReal (pin r owner * alloc r owner) * B r owner)) := by
    have hSF (i) (hi : i ∈ Set.range owner) := (hS r owner i hi).trans_lt ENNReal.ofReal_lt_top
    have hEF i := (hE r i).trans_lt ENNReal.ofReal_lt_top
    have h := hArity P Q j pivot owner (sibling r) (hsibling r) first rest rfl F A hb hκ hτ
      hRate hWide hθ hθ' h₁ hΓ hM hδ hP hQ hScaledP hScaledQ hPQ hζP hζQ hU hζ hReserve
      (fun i _ => hreg r i) (fun i _ => hTaylor r i) hSF (fun i _ => hEF i)
    refine h.trans_eq ?_
    change ENNReal.ofReal (activity * pin r owner) *
        (ENNReal.ofReal K * (ENNReal.ofReal (alloc r owner) * (wA r * B r owner))) = _
    have hpin : 0 ≤ pin r owner := by unfold pin; positivity
    rw [ENNReal.ofReal_mul hact, ENNReal.ofReal_mul hpin]
    ac_rfl
  refine (mul_le_mul_right hcover O).trans ?_
  rw [← ENNReal.tsum_mul_left]
  have hjoin :
      (∑' c, O * row c) =
        ∑' (r : ℕ) (owner : Fin n → Fin (r + 2)) (c : Fin (r + 2) → Item5InputComponent)
          (d' : JetKernelOneStepColorDatum (r + 2)) (π : Equiv.Perm (Fin d'.external))
          (h : ChannelIx d'.family), O * row ⟨r, owner, c, d', π, h⟩ := by
    simp only [Packet9CovarianceColourIndex, ENNReal.tsum_sigma']
    rfl
  rw [hjoin]
  refine (ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum (harity r)).trans ?_
  let price := ENNReal.ofReal activity * ENNReal.ofReal K
  have hprice :
      (∑' (r : ℕ) (owner : Fin n → Fin (r + 2)),
        price * (wA r * (ENNReal.ofReal (pin r owner * alloc r owner) * B r owner))) =
      price * (∑' r, wA r * ∑ owner : Fin n → Fin (r + 2),
        ENNReal.ofReal (pin r owner * alloc r owner) * B r owner) := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun r => ?_
    rw [tsum_fintype, ← mul_assoc price, Finset.mul_sum]
    simp only [mul_assoc]
  rw [hprice]
  exact mul_le_mul_right hsum price

end TiltedIsing.Impl.RG.Weak51
end
