-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedUnaryPinned
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceWeights

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthInitialUnary
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedUnaryComponents
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthRequests
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressChildren
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryFirstUnary
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursiveWick
import Mathlib.Tactic

/-! # Ordinary unary covariance births at positive shells -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- On a positive-shell ordinary self contraction, sum the actual
covariance-marked rows over the allowed components. At the contracted
degree only the regular predecessor and the prescribed quartic
component can contribute. The covariance mark uses the same complete
signed Wick factor on all components. -/
theorem item5_ordinaryUnary_covariance_sum_components_eq
    {D : KernelChart} {q n j : ℕ}
    (a : GaussianOccurrenceFamily (Fin 1) (q + q + n)) (h : ChannelIx a)
    (hdegree : 2 < (a.words 0).length)
    (H K : Hist j) (hj : j ≠ 0) (hζ : 1 + KernelChart.z H ≠ 0) (hξ : 1 + KernelChart.z K ≠ 0)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (z : Fin (q + q) → JetLeg × Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (mark : Fin h.1.val.toList.length ⊕
      (Fin (q - h.1.val.toList.length) × Fin (q - h.1.val.toList.length)))
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let S := Item5CenteredState.selection D j []
    let addr (c : Item5InputComponent) : Item5CenteredAddress a [] :=
      ⟨fun u => u.elim0, h, z, fun _ _ => c, .inr mark⟩
    let slot := (addr .regular).childSlot l x 0
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let ξ := 1 + KernelChart.z K
    (∑ c ∈ Finset.univ.pi (fun _ : Fin 1 => S),
        let v : Item5CenteredAddress a [] := ⟨fun u => u.elim0, h, z, c, .inr mark⟩
        (v.addressChildren (D := D) H K Γ Γ' mask g g' l x old new marked).cutoffMass F w) =
      ‖(addr .regular).wickFactor (D := D) H K Γ Γ' mask g g' l x‖ₑ *
        (if mask 0 slot.legs then ‖ξ⁻¹ ^ (slot.degree / 2)‖ₑ *
          ((new slot).cutoffMass F w +
            if keep [some j] then ‖(D.item5OrdinaryUnaryOldLocal K).value
              slot.degree slot.legs slot.positions‖ₑ else 0)
         else 0) := by
  intro S addr slot w ξ
  let full := jetKernelOneStepOccurrences z l x
  let unmarked (c : Item5InputComponent) : Item5CenteredUnmarkedAddress a [] :=
    ⟨fun u => u.elim0, h, z, fun _ _ => c⟩
  let W (c : Item5InputComponent) := (addr c).wickFactor (D := D) H K Γ Γ' mask g g' l x
  let M := mask 0 slot.legs
  let kind := if D.loc = .taylor then Item5InputComponent.regular else .quartic
  let R := (new slot).cutoffMass F w
  let N := ‖ξ⁻¹ ^ (slot.degree / 2)‖ₑ
  let L := ‖(D.item5OrdinaryUnaryOldLocal K).value slot.degree slot.legs slot.positions‖ₑ
  let A (c : Item5InputComponent) :=
    (Item5ChildRequest.addressList new (fun _ => .single 0) (fun _ => .single 0) (some j)
      ((unmarked c).childRequests (D := D) K Γ' mask l x 0)).cutoffMass F w
  have hReg : Item5InputComponent.regular ∈ S := by
    cases hD : D.loc <;> simp [S, hD, hj, Item5CenteredState.selection, Item5InputComponent.all]
  have hLoc : kind ∈ S := by
    cases hD : D.loc <;> simp [kind, S, hD, hj, Item5CenteredState.selection, Item5InputComponent.all]
  have hchild (J : Hist j) (hJ : 1 + KernelChart.z J ≠ 0)
      (γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (c : Item5InputComponent) (hc : c ∈ S) :
      item5CenteredChild a mask ((Item5CenteredState.localState D).component J γ [] c) 0 full =
        (none, if c = kind ∧ M then (1 + KernelChart.z J)⁻¹ ^ (slot.degree / 2) *
          (D.item5OrdinaryUnaryOldLocal J).value slot.degree slot.legs slot.positions else 0) :=
    item5_centeredChild_unary_of_selection a 0 hdegree mask J hj hJ γ c hc full
  have hW (c : Item5InputComponent) (hc : c ∈ S) : W c = W .regular := by
    have ho (J : Hist j) (hJ : 1 + KernelChart.z J ≠ 0)
        (γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (d : Item5InputComponent) (hd : d ∈ S) :
        (fun i => (item5CenteredChild a mask ((Item5CenteredState.localState D).component J γ
          (subword [] (addr d).1 i) ((addr d).2.2.2.1 i (Finset.mem_univ i))) i full).1) =
        fun _ => none := by
      funext i
      have hi : i = 0 := Fin.ext (by have h := i.isLt; omega)
      subst i
      exact congrArg Prod.fst (hchild J hJ γ d hd)
    unfold W Item5CenteredAddress.wickFactor
    dsimp only
    rw [ho H hζ Γ c hc, ho H hζ Γ .regular hReg, ho K hξ Γ' c hc, ho K hξ Γ' .regular hReg]
  have hA (c : Item5InputComponent) (hc : c ∈ S) :
      A c = (if c = kind ∧ M then N * L else 0) * w [some j] [] [] +
        if c = .regular ∧ M then N * R else 0 := by
    have hreq : (unmarked c).childRequests (D := D) K Γ' mask l x 0 =
        [.localTerm (item5CenteredChild a mask ((Item5CenteredState.localState D).component K Γ'
          [] c) 0 full).2, .oldRemainder slot (if c = .regular ∧ M then ξ⁻¹ ^ (slot.degree / 2) else 0)] := by
      rfl
    unfold A
    rw [hreq, Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
    change (∑ i : Fin 2, _) = _
    rw [Fin.sum_univ_two]
    let V := (item5CenteredChild a mask ((Item5CenteredState.localState D).component K Γ' [] c) 0 full).2
    change ((Item5AddressFamily.single V).atOrdinaryEndpoint (some j)).cutoffMass F w +
      ((new slot).scale (if c = .regular ∧ M then ξ⁻¹ ^ (slot.degree / 2) else 0)).cutoffMass F w = _
    have hLocal (v : ℂ) :
        ((Item5AddressFamily.single v).atOrdinaryEndpoint (some j)).cutoffMass F w =
          ‖v‖ₑ * w [some j] [] [] := by
      simp [Item5AddressFamily.atOrdinaryEndpoint, Item5AddressFamily.single, Item5AddressFamily.cutoffMass]
    rw [hLocal, Item5AddressFamily.cutoffMass_scale]
    have he : V = if c = kind ∧ M then ξ⁻¹ ^ (slot.degree / 2) *
        (D.item5OrdinaryUnaryOldLocal K).value slot.degree slot.legs slot.positions else 0 :=
      congrArg Prod.snd (hchild K hξ Γ' c hc)
    have hnorm : ‖V‖ₑ = if c = kind ∧ M then N * L else 0 := by
      rw [he]
      by_cases h₀ : c = kind ∧ M
      · rw [ite_eq_left h₀, ite_eq_left h₀, enorm_mul]
      · rw [ite_eq_right h₀, ite_eq_right h₀, enorm_zero]
    rw [hnorm]
    congr 1
    by_cases h₁ : c = .regular ∧ M
    · rw [ite_eq_left h₁, ite_eq_left h₁]
    · rw [ite_eq_right h₁, ite_eq_right h₁, enorm_zero, zero_mul]
  have haddr (c : Item5InputComponent) (hc : c ∈ S) :
      ((addr c).addressChildren (D := D) H K Γ Γ' mask g g' l x old new marked).cutoffMass F w =
        ‖W .regular‖ₑ * A c := by
    let B (i : Fin 1) := Item5ChildRequest.addressList old new marked (some j)
      ((addr c).childRequests (D := D) H K Γ Γ' mask l x i)
    have hlen := (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
    have hlinks : item5WickLinks j h.2.val (Prod.snd ∘ full) = [] :=
      List.length_eq_zero_iff.mp (List.length_ofFn.trans hlen)
    have he : (addr c).addressChildren (D := D) H K Γ Γ' mask g g' l x old new marked =
        ((Item5AddressFamily.product B).scale (W c)).withWickLinks
          (item5WickLinks j h.2.val (Prod.snd ∘ full)) := by
      unfold Item5CenteredAddress.addressChildren
      simp [addr, B, W, full, subword, hj]
    rw [he, hlinks, show ∀ A : Item5AddressFamily, A.withWickLinks [] = A by
      intro A
      cases A
      rfl, cutoffMass_unaryProduct_scale, hW c hc]
    apply congrArg (‖W .regular‖ₑ * ·)
    exact (addr c).cutoffMass_covarianceRequests_eq_unmarked H K Γ Γ' mask l x 0 mark rfl
      old new marked (some j) F w
  let T (c : Item5InputComponent) :=
    ((addr c).addressChildren (D := D) H K Γ Γ' mask g g' l x old new marked).cutoffMass F w
  have hC : (∑ c ∈ Finset.univ.pi (fun _ : Fin 1 => S),
        (Item5CenteredAddress.addressChildren (D := D) (a := a) (e := [])
          ⟨fun u => u.elim0, h, z, c, .inr mark⟩ H K Γ Γ' mask g g' l x old new marked).cutoffMass F w) =
      ∑ c ∈ S, T c := by
    refine Eq.trans (Finset.sum_congr rfl (fun c _ => ?_)) (item5_sum_unary_components S T)
    have hc : c = fun _ _ => c 0 (Finset.mem_univ 0) := by
      funext i hi
      have he : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    exact congrArg (fun v => (Item5CenteredAddress.addressChildren (D := D) (a := a)
      (e := []) ⟨fun u => u.elim0, h, z, v, .inr mark⟩ H K Γ Γ' mask g g' l x
      old new marked).cutoffMass F w) hc
  have hweight : w [some j] [] [] = if keep [some j] then 1 else 0 := by
    by_cases h : keep [some j] <;> simp [w, Item5AddressFamily.allSegmentsWeight, h]
  rw [hC]
  calc
    _ = ∑ c ∈ S, ‖W .regular‖ₑ *
        ((if c = kind ∧ M then N * L else 0) * w [some j] [] [] +
          if c = .regular ∧ M then N * R else 0) :=
      Finset.sum_congr rfl fun c hc => (haddr c hc).trans (congrArg _ (hA c hc))
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
      change _ = ‖W .regular‖ₑ * (if M then N * (R + if keep [some j] then L else 0) else 0)
      by_cases hp : M
      · simp only [hp, and_true, ite_true, Finset.sum_ite_eq', hReg, hLoc, hweight]
        by_cases ht : keep [some j]
        · simp only [ht, ite_true, mul_one, mul_add]
          ac_rfl
        · simp only [ht, ite_false, mul_zero, zero_add, add_zero]
      · simp only [hp, and_false, ite_false, Finset.sum_const_zero, zero_mul, add_zero]

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

private theorem regularUnary_wickFactor_historyIndependent
    {D : KernelChart} {q n j : ℕ} {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)}
    (v : Item5CenteredAddress a []) (hc : v.2.2.2.1 0 (Finset.mem_univ 0) = .regular)
    (H K H' K' : Hist j) (Γ Δ Γ' Δ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    v.wickFactor (D := D) H K Γ Δ mask g g' l x =
      v.wickFactor (D := D) H' K' Γ' Δ' mask g g' l x := by
  let z := jetKernelOneStepOccurrences v.2.2.1 l x
  have hnone (J : Hist j) (γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) :
      (fun i => (item5CenteredChild a mask ((Item5CenteredState.localState D).component J γ
        (subword [] v.1 i) (v.2.2.2.1 i (Finset.mem_univ i))) i z).1) = fun _ => none := by
    funext i
    have hi : i = 0 := Fin.ext (by have h := i.isLt; omega)
    subst i
    rw [hc]
    rfl
  unfold Item5CenteredAddress.wickFactor
  dsimp only
  rw [hnone H Γ, hnone K Δ, hnone H' Γ', hnone K' Δ']

/-- One complete cofactor column, summed over the allowed ordinary
components, is bounded by the actual new-side incoming mass at the
same ordered child slot. -/
theorem ordinaryUnary_covariance_components_le_column
    {D : KernelChart} (P Q : Item5PrescribedExpansion D) (j : ℕ) (hj : j ≠ 0)
    {κ b c₁ cΓ M d U activity : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    (hP : D.item5ShellControl j (P.oldPair j) κ c₁ cΓ M)
    (hQ : D.item5ShellControl j (Q.oldPair j) κ c₁ cΓ M)
    (hPQ : P.RelativePairing Q j κ c₁ cΓ M d)
    (hζP : 1 + (P.history j).2 ≠ 0) (hζQ : 1 + (Q.history j).2 ≠ 0)
    (hd : 0 ≤ d) (hM : 0 ≤ M) (hΓ : 0 < cΓ) (hU : 1 ≤ U)
    (hUP : ‖1 + (P.history j).2‖ ≤ U) (hUQ : ‖1 + (Q.history j).2‖ ≤ U)
    (hact : ‖1 + (Q.history j).2‖ * d + ‖(Q.history j).2 - (P.history j).2‖ ≤ activity)
    (c : JetKernelOneStepCanonicalSelfIndex) (h : ChannelIx c.datum.family)
    (l : Fin c.datum.external → JetLeg) (x : Fin c.datum.external → Pt)
    (z : Fin (c.datum.pairs + c.datum.pairs) → JetLeg × Pt)
    (i k : Fin (c.datum.pairs - h.1.val.toList.length))
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let old := P.toPrimitive.replaceBefore Q.toPrimitive j
    let new := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
    let H : Hist j := fun i => old.history i.val
    let K : Hist j := fun i => new.history i.val
    let s := infraredScale D.shell j
    let ζ := 1 + (Q.history j).2
    let n := c.datum.external
    let N := c.1 + 2
    let v : Item5CenteredAddress c.datum.family [] :=
      ⟨fun u => u.elim0, h, z, fun _ _ => .regular, .inr (.inr (i, k))⟩
    let p := v.childSlot l x 0
    let O := b ^ n * (s / 2) ^ ((n : ℝ) / 2 - 2) / n.factorial *
        ((s / 2) ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x)))
    let I := b ^ N * s ^ ((N : ℝ) / 2 - 2) / N.factorial *
        (s ^ jetWordOrder p.legs * Real.exp (κ * wickSpatialLength (wickSpatialSites s p.positions)))
    ENNReal.ofReal O *
      (∑ C ∈ Finset.univ.pi (fun _ : Fin 1 => Item5CenteredState.selection D j []),
        let u : Item5CenteredAddress c.datum.family [] :=
          ⟨fun u => u.elim0, h, z, C, .inr (.inr (i, k))⟩
        (u.addressChildren (D := D) H K (old.source j) (new.source j) c.datum.mask
          (old.paired j).value (new.paired j).value l x (old.addressRemainder j)
          (new.addressRemainder j) (old.addressRemainderChange new j)).cutoffMass F
            (Item5AddressFamily.allSegmentsWeight D τ keep)) ≤
      ENNReal.ofReal activity * item5PositiveUnaryColumnWeight c 0 ζ b (U * cΓ / ‖ζ‖) *
        (if c.datum.mask 0 p.legs then ENNReal.ofReal I *
          new.ordinaryUnchangedUnaryInput j F τ keep p.degree p.legs p.positions else 0) := by
  intro old new H K s ζ n N v p O I
  have ho : old.history j = P.history j := ite_eq_right (Nat.lt_irrefl j)
  have hn : new.history j = Q.history j := ite_eq_left (Nat.lt_succ_self j)
  have hζH : 1 + KernelChart.z H ≠ 0 := by change 1 + (old.history j).2 ≠ 0; rw [ho]; exact hζP
  have hζK : 1 + KernelChart.z K = ζ := congrArg (fun k : JetFlowLocalVector × ℂ => 1 + k.2) hn
  have hdegree : 2 < (c.datum.family.words 0).length := by
    have htot := c.datum.total_degree
    simp only [Fin.sum_univ_one] at htot
    rw [c.datum.length 0, htot]
    exact (show 2 < 1 + 1 + 2 by decide).trans_le
      (Nat.add_le_add (Nat.add_le_add c.pairs_pos c.pairs_pos) c.datum.nonconstant)
  have hsum := item5_ordinaryUnary_covariance_sum_components_eq (D := D) c.datum.family h hdegree H K hj
    hζH (hζK.trans_ne hζQ) (old.source j) (new.source j) c.datum.mask (old.paired j).value
    (new.paired j).value l x z (old.addressRemainder j) (new.addressRemainder j)
    (old.addressRemainderChange new j) (.inr (i, k)) F τ keep
  let W := v.wickFactor (D := D) H K (old.source j) (new.source j) c.datum.mask
    (old.paired j).value (new.paired j).value l x
  let A := new.ordinaryUnchangedUnaryInput j F τ keep p.degree p.legs p.positions
  have hsum' :
      (∑ C ∈ Finset.univ.pi (fun _ : Fin 1 => Item5CenteredState.selection D j []),
        let u : Item5CenteredAddress c.datum.family [] :=
          ⟨fun u => u.elim0, h, z, C, .inr (.inr (i, k))⟩
        (u.addressChildren (D := D) H K (old.source j) (new.source j) c.datum.mask
          (old.paired j).value (new.paired j).value l x (old.addressRemainder j)
          (new.addressRemainder j) (old.addressRemainderChange new j)).cutoffMass F
            (Item5AddressFamily.allSegmentsWeight D τ keep)) =
      ‖W‖ₑ * (if c.datum.mask 0 p.legs then ‖ζ⁻¹ ^ (p.degree / 2)‖ₑ * A else 0) := by
    rw [← hζK]
    exact hsum
  rw [hsum']
  by_cases hm : c.datum.mask 0 p.legs
  · simp only [hm, ite_true, ← mul_assoc]
    apply mul_le_mul_left
    rw [mul_assoc (ENNReal.ofReal O)]
    have hg : old.paired j = P.toPrimitive.paired j := ite_eq_right (Nat.lt_irrefl j)
    have hg' : new.paired j = Q.toPrimitive.paired j := ite_eq_left (Nat.lt_succ_self j)
    let W₀ := v.wickFactor (D := D) (j := j) (n := c.datum.external)
      (fun i : Fin (j + 1) => P.history i.val) (fun i : Fin (j + 1) => Q.history i.val)
      (P.source j) (Q.source j) c.datum.mask
      (P.toPrimitive.paired j).value (Q.toPrimitive.paired j).value l x
    have hW : W = W₀ := by
      unfold W W₀
      rw [hg, hg']
      exact regularUnary_wickFactor_historyIndependent v rfl H K
        (fun i => P.history i.val) (fun i => Q.history i.val) (old.source j) (new.source j)
        (P.source j) (Q.source j) c.datum.mask _ _ l x
    let O₀ := b ^ n * (s / 2) ^ (-engineeringDimension n ([] : SourceWord).length) / n.factorial *
      ((s / 2) ^ jetWordOrder l * Real.exp
        (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ ([] : SourceWord).get)))))
    let I₀ := b ^ N * s ^ (-engineeringDimension N ([] : SourceWord).length) / N.factorial *
      (s ^ jetWordOrder p.legs * Real.exp
        (κ * wickSpatialLength (wickSpatialSites s (Fin.append p.positions (anchor ∘ p.word.get)))))
    have hprice : ENNReal.ofReal O₀ * (‖W₀‖ₑ * ‖ζ⁻¹ ^ (p.degree / 2)‖ₑ) ≤
        ENNReal.ofReal activity * item5PositiveUnaryColumnWeight c 0 ζ b (U * cΓ / ‖ζ‖) *
          ENNReal.ofReal I₀ :=
      v.weighted_wickFactor_unaryCovariance_le_of_budget P Q j hκ hb hP hQ hPQ
        hζP hζQ hd hM hΓ hU hUP hUQ hact c l x rfl i k rfl
    have hdim (d : ℕ) : -engineeringDimension d 0 = (d : ℝ) / 2 - 2 := by
      simp [engineeringDimension]
    have hout : O₀ = O := by
      unfold O₀ O
      rw [show -engineeringDimension n ([] : SourceWord).length = (n : ℝ) / 2 - 2 from hdim n,
        Item5PrimitivePrefix.initialUnary_sites s x (anchor ∘ ([] : SourceWord).get)]
    have hin : I₀ = I := by
      have hs₀ (e : SourceWord) (he : e = []) :
          wickSpatialSites s (Fin.append p.positions (anchor ∘ e.get)) =
            wickSpatialSites s p.positions := by
        subst e
        exact Item5PrimitivePrefix.initialUnary_sites s p.positions _
      have hword : p.word = [] := by
        change subword [] v.1 (0 : Fin 1) = []
        simp [subword]
      unfold I₀ I
      rw [show -engineeringDimension N ([] : SourceWord).length = (N : ℝ) / 2 - 2 from hdim N,
        hs₀ p.word hword]
    rw [hout, hin, ← hW] at hprice
    with_reducible exact hprice
  · simp only [hm, ite_false, mul_zero, le_rfl]

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
