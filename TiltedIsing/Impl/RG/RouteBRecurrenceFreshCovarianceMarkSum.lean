-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshCovarianceLineTested
public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshCovarianceCofactorTested

import Mathlib.Tactic

/-! # Complete covariance mark sum at a fixed colour and allocation -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

private theorem mark_tsum_order {Z X K U : Type} (f : Z → X → K → U → ENNReal) :
    (∑' z, ∑' x, ∑' k, ∑' u, f z x k u) = ∑' k, ∑' u, ∑' z, ∑' x, f z x k u := by
  calc
    _ = ∑' z, ∑' k, ∑' x, ∑' u, f z x k u := tsum_congr fun _ => ENNReal.tsum_comm
    _ = ∑' k, ∑' z, ∑' x, ∑' u, f z x k u := ENNReal.tsum_comm
    _ = ∑' k, ∑' z, ∑' u, ∑' x, f z x k u := tsum_congr fun _ => tsum_congr fun _ => ENNReal.tsum_comm
    _ = _ := tsum_congr fun _ => ENNReal.tsum_comm

private theorem cofactor_sum_order {K U Z X : Type} [Fintype K] (f : K → U → Z → X → ENNReal) :
    (∑ k, ∑' u, ∑' z, ∑' x, f k u z x) = ∑' u, ∑' z, ∑' x, ∑ k, f k u z x := by
  calc
    _ = ∑' k, ∑' u, ∑' z, ∑' x, f k u z x := (tsum_fintype _).symm
    _ = ∑' u, ∑' k, ∑' z, ∑' x, f k u z x := ENNReal.tsum_comm
    _ = ∑' u, ∑' z, ∑' k, ∑' x, f k u z x := tsum_congr fun _ => ENNReal.tsum_comm
    _ = ∑' u, ∑' z, ∑' x, ∑' k, f k u z x := tsum_congr fun _ => tsum_congr fun _ => ENNReal.tsum_comm
    _ = _ := tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ => tsum_fintype _

/-- Sum the line and residual-entry marks on the same restored allocation.
The single chronological activity stays outside the degree allowance. -/
theorem packet9_fieldCovariance_testedMarkSum_le_of_labelSlices
    {D : KernelChart} {r m : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent)
    (sibling : Fin (r + 2) → Fin (r + 2)) (hsibling : ∀ i, i ≠ sibling i)
    (F : Item5Cutoff) (keep : Fin (r + 2) → List (Option ℕ) → Prop)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ b t κWide c₁ cΓ M θ δ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ + τ)
    (ht : 0 ≤ t) (hts : t ≤ infraredScale D.shell (j + 1))
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hP : D.item5ShellControl (j + 1) (P.oldPair (j + 1)) κWide c₁ cΓ M)
    (hQ : D.item5ShellControl (j + 1) (Q.oldPair (j + 1)) κWide c₁ cΓ M)
    (hScaledP : D.item5ShellControl (j + 1) (P.toPrimitive.paired (j + 1)) κWide c₁ cΓ M)
    (hScaledQ : D.item5ShellControl (j + 1) (Q.toPrimitive.paired (j + 1)) κWide c₁ cΓ M)
    (hPQ : P.RelativePairing Q (j + 1) κWide c₁ cΓ M δ)
    (hζP : 1 + (P.history (j + 1)).2 ≠ 0) (hζQ : 1 + (Q.history (j + 1)).2 ≠ 0)
    (hU : max ‖1 + (P.history (j + 1)).2‖ ‖1 + (Q.history (j + 1)).2‖ ≤ 17 / 16) :
    let J := j + 1
    let X := P.toPrimitive.replaceBefore Q.toPrimitive J
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (J + 1)
    let H : Hist J := fun a => Y.history a.val
    let s := infraredScale D.shell J
    let I i := Item5ChildAllocation (L := JetLeg) d.family pivot owner i
    let Space := {x : Fin (r + 2) → Pt // x (owner 0) = 0}
    let g i :=
      let n := (d.family.words i).length
      if i ∈ Set.range owner then b ^ n / n.factorial * s ^ ((n : ℝ) / 2)
      else sineBranchDegreeWeight b s n
    let U i := packet9SourcedCutoffInput (D := D) H (Y.source J) F τ (keep i)
      (Y.addressRemainder J)
    let cap i := ‖(1 + KernelChart.z H)⁻¹ ^ ((d.family.words i).length / 2)‖ₑ *
      (ENNReal.ofReal (g i))⁻¹ * if i ∈ Set.range owner then
        ∑ l, if d.mask i l then packet9TestedCoverLabelMass (U i)
          (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s l else 0
      else ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        Item5BranchPlacementLabel.emptyChildLabelMass Y Y j F κ τ b (M * s) (keep i) (sibling i) i (c i)
          (d.degree i) l else 0
    let N : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 2).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization d.family * ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
    let E := (d.external.factorial : ENNReal)⁻¹ * ENNReal.ofReal
      (b ^ d.external / d.external.factorial * t ^ (-engineeringDimension d.external (m + 1))) * ‖N‖ₑ
    let ℓ := h.1.val.toList.length
    let res := d.pairs - ℓ
    let pin := ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 2) // v ≠ owner 0} // v.val ∈ Set.range owner},
          (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ) *
      ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 2) // v ≠ owner 0} // v.val ∉ Set.range owner}, c₁ / s)
    let base := (E * ENNReal.ofReal ((cΓ * s) ^ res)) * ((∏ i, cap i) * pin)
    let degree := ∑ i, (d.degree i + 2)
    let allowance := (17 / 16 : ℝ) ^ degree
    let activity := ‖1 + (Q.history J).2‖ * δ + ‖(Q.history J).2 - (P.history J).2‖
    1 + KernelChart.z H ≠ 0 →
    (∀ (z : ∀ i, I i) i, c i ∈ Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (z i).2)) →
    (∀ i ∉ Set.range owner, Item5OrdinaryRow.mass
      (Y.inheritedOrdinaryRegularRows Y J F τ (keep i) (sibling i) i) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => Y.inheritedTaylorChild Y J F τ (keep i) (sibling i) i (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    let row (z : ∀ i, I i) (x : Space) (mark : Fin ℓ ⊕ (Fin res × Fin res)) (u : Pt) :=
      let p := (item5PinnedBranchEquiv d.family pivot owner u).symm (z, x)
      let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inr mark⟩, z, x⟩
      rootedBranchFactor X Y J d pivot v κ b t τ 0 *
        (∏ i, ∑' a, rootedRequestMass X Y J d pivot v F κ τ i (keep i) u a) *
        ∏ a, ‖A a (p.2.val a)‖ₑ
    (∑' z, ∑' x, ∑' mark, ∑' u, row z x mark u) ≤
      ENNReal.ofReal (activity * ((ℓ + res ^ 2 : ℕ) : ℝ) * allowance) * base := by
  intro J X Y H s I Space g U cap N E ℓ res pin base degree allowance activity hζ hc hreg hTaylor row
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hactivity : 0 ≤ activity := by unfold activity; positivity
  have hall : 1 ≤ allowance := one_le_pow₀ (by norm_num)
  have hall₀ : 0 ≤ allowance := zero_le_one.trans hall
  rw [mark_tsum_order, tsum_fintype, Fintype.sum_sum_type]
  have hL (l : Fin ℓ) :
      (∑' u, ∑' z, ∑' x, row z x (.inl l) u) ≤ ENNReal.ofReal activity * base := by
    have h := packet9_fieldLineBirth_testedSum_le_of_labelSlices P Q j d pivot π owner h c l sibling hsibling
      F keep A hb hκ ht hts hRate hWide hθ hθ' h₁ hΓ hM hδ hP hScaledP hScaledQ hPQ hζ hc hreg hTaylor
    refine h.trans_eq ?_
    change (E * ENNReal.ofReal ((cΓ * s) ^ res)) * ((∏ i, cap i) * (ENNReal.ofReal activity * pin)) =
      ENNReal.ofReal activity * base
    unfold base
    ac_rfl
  have hline : (∑ l : Fin ℓ, ∑' u, ∑' z, ∑' x, row z x (.inl l) u) ≤
      ENNReal.ofReal (activity * (ℓ : ℝ) * allowance) * base := by
    refine (Finset.sum_le_sum fun l _ => hL l).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ℓ)]
    rw [mul_comm (ℓ : ℝ) activity]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_right (mul_nonneg hactivity (by positivity)) hall)) _
  have hcof : (∑ kl : Fin res × Fin res, ∑' u, ∑' z, ∑' x, row z x (.inr kl) u) ≤
      ENNReal.ofReal (activity * (res : ℝ) ^ 2 * allowance) * base := by
    by_cases hzero : res = 0
    · letI : IsEmpty (Fin res × Fin res) := ⟨fun kl => by have hh := kl.1.isLt; omega⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_le]
    · obtain ⟨k, hr⟩ := Nat.exists_eq_succ_of_ne_zero hzero
      let eqv : Fin (k + 1) ≃ Fin res := finCongr hr.symm
      have horder := cofactor_sum_order (fun (kl : Fin (k + 1) × Fin (k + 1)) u z x =>
        row z x (.inr ((eqv.prodCongr eqv) kl)) u)
      rw [← (eqv.prodCongr eqv).sum_comp, horder]
      simp only [Fintype.sum_prod_type]
      let ζ := max ‖1 + (P.history J).2‖ ‖1 + (Q.history J).2‖
      let gram := ((k + 1 : ℕ) : ℝ) ^ 2 * ((activity * (cΓ * s)) * (ζ * cΓ * s) ^ k)
      have hcof := packet9_fieldCofactorBirth_testedSum_le_of_labelSlices P Q j d pivot π owner h c k hr.symm
        sibling hsibling F keep A hb hκ ht hts hRate hWide hθ hθ' h₁ hΓ hM hδ hP hQ hScaledQ
        hPQ hζP hζQ hζ hc hreg hTaylor
      have hcof' : (∑' u, ∑' z, ∑' x, ∑ i : Fin (k + 1), ∑ l : Fin (k + 1),
          row z x (.inr (eqv i, eqv l)) u) ≤
          (E * ENNReal.ofReal gram) * ((∏ i, cap i) * pin) := by
        exact hcof
      refine hcof'.trans ?_
      have hζ₀ : 0 ≤ ζ := by unfold ζ; positivity
      have hkD : k ≤ degree := by
        have hres : res ≤ d.pairs := Nat.sub_le ..
        have hdeg := d.total_degree
        unfold degree
        omega
      have hζD : ζ ^ k ≤ allowance :=
        (pow_le_pow_left₀ hζ₀ hU k).trans (pow_le_pow_right₀ (by norm_num) hkD)
      have hgram : gram ≤ (activity * (res : ℝ) ^ 2 * allowance) * (cΓ * s) ^ res := by
        have hh : 0 ≤ (cΓ * s) ^ res := pow_nonneg (mul_nonneg hΓ hs.le) _
        calc
          _ = (activity * (res : ℝ) ^ 2 * ζ ^ k) * (cΓ * s) ^ res := by
            unfold gram
            rw [hr, pow_succ (cΓ * s), show ζ * cΓ * s = ζ * (cΓ * s) by ring, mul_pow]
            norm_cast
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hζD (by positivity)) hh
      have hscalar : ENNReal.ofReal gram ≤
          ENNReal.ofReal (activity * (res : ℝ) ^ 2 * allowance) * ENNReal.ofReal ((cΓ * s) ^ res) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hgram
      exact (mul_le_mul_left (mul_le_mul_right hscalar E) ((∏ i, cap i) * pin)).trans_eq (by unfold base; ac_rfl)
  refine (add_le_add hline hcof).trans_eq ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  push_cast
  congr 2
  ring

end TiltedIsing.Impl.RG.Weak51
end
