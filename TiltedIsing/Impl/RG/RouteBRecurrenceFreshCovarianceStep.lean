-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshCovarianceBranch
public import TiltedIsing.Impl.RG.RouteBRecurrenceUntouchedInputs
public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedOrdinaryCaps

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyLabelBudget
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceAdmissible
import Mathlib.Tactic

/-! # Common-predecessor inputs for the tested covariance branch -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- On the original chronological pair, use unmarked subword caps for
each sourced covariance child. An ordinary child uses the new prefix's
common predecessor, on the same cutoff as the tests. -/
theorem packet9_freshCovarianceBranch_le_of_subwordCaps :
    ∃ Kcov : ℝ, 0 < Kcov ∧
    ∀ {D : KernelChart} (P Q : Item5PrescribedExpansion D) (J l j : ℕ) (hj : j + 1 = J + l)
      (first second : CoefficientRgEdge) (rest : List CoefficientRgEdge)
      (A : Fin (rest.length + 2) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
      (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i, Fin (d.family.words i).length)
      {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST δ a₀ θ : ℝ}
      (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
        D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
      (hP : P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
      (hQ : Q.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
      (hD : P.DifferenceBudget Q κWide (2 * b) ρ c₁ cΓ M 0 a₀
        (fun i => a₀ * decay (1 / 32) ^ i) (j + 1))
      (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hB₀ : 0 ≤ B₀) (ha₀ : 0 ≤ a₀)
      (hκ : 0 ≤ κ) (hb : 1 ≤ b) (hτ : 0 ≤ τ) (hM : 0 ≤ M)
      (hsmall : Cz * δ ^ 2 ≤ 1 / 96)
      {c₁' cΓ' : ℝ} (h₁ : 0 < c₁') (hΓ : 0 < cΓ')
      (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
      (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ₂ : 2 * θ ≤ 1 / 4)
      (side : ℕ → ℝ) (K L₀ C N : ℝ)
      (hK : 1 ≤ K) (hL₀ : 0 ≤ L₀) (hC : 0 ≤ C)
      (hside : ∀ q, 0 ≤ side q) (hLower : ∀ q < rest.length + 1, side q + L₀ ≤ K)
      (hA : ∀ a, Summable (fun e => ‖A a e‖) ∧ (∑' e, ‖A a e‖) ≤ N),
    let d := j + 1
    let X := P.toPrimitive.replaceBefore Q.toPrimitive d
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (d + 1)
    let s := infraredScale D.shell d
    let t := s / 2
    let won q := packet9RouteBSubwordWeight D.shell θ J q (some 0) * decay (1 / 4) ^ l
    let wmark q := packet9RouteBSubwordWeight D.shell θ J q none * decay (1 / 4) ^ l
    let n := rest.length + 2
    let m := n - 1
    let δo := (B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ
    let lam := c₁' / cΓ'
    let a := a₀ * decay (1 / 32) ^ d
    let W := X.sourceWickAddresses Y d false
    let R := item5RelativeOccurrenceRow W (D.item5PositiveAddressTransport.wick X Y d false m)
      F (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t
    (∀ e v w, ‖Y.source d e v w‖ ≤ C) →
    D.item5ShellControl d (P.oldPair d) κWide c₁' cΓ' M →
    D.item5ShellControl d (Q.oldPair d) κWide c₁' cΓ' M →
    D.item5ShellControl d (P.toPrimitive.paired d) κWide c₁' cΓ' M →
    D.item5ShellControl d (Q.toPrimitive.paired d) κWide c₁' cΓ' M →
    P.RelativePairing Q d κWide c₁' cΓ' M a →
    (17 / 16 : ℝ) ^ 2 * (1 / Real.sqrt (2 * ‖1 + (Q.history d).2‖) +
      4 * (Real.sqrt (cΓ' / ‖1 + (Q.history d).2‖) / b)) ≤ 1 →
    δo ≤ 1 → lam * δo ≤ 1 →
    2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * C * N) ≤ L₀ * decay (1 / 4) ^ l →
    (∀ q (slots : Fin (q + 1) ↪o Fin n),
      packet9RouteBTailIncomingMass Q P (A ∘ slots) F κ b τ d (some (d + 2)) ≤
        ENNReal.ofReal (won q * side q)) →
    ENNReal.ofReal (t ^ (2 - (n : ℝ))) *
      (∑' (u : Pt) (v : Σ p : Item5RelativeSourceSlot m, (W (p.atAnchor 0)).Ix),
        if X.sourceWickMarkKind Y d false (v.1.atAnchor 0) v.2 = .child then 0
        else R u v * packet9RelativeSourceTest A u v.1) ≤
      ENNReal.ofReal ((193 / 96) * a₀ * Kcov) *
        (ENNReal.ofReal (wmark m * side m) * ENNReal.ofReal (lam * δo / 2) +
          ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) - 2) * (max 1 (cΓ' / c₁')) ^ n) *
            (ENNReal.ofReal (wmark m * K ^ n) * (ENNReal.ofReal ((max 1 lam) ^ (n + 1)) *
              ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (n + 2) * (1 / 2 : ℝ) ^ r)))) := by
  obtain ⟨Kcov, hKcov, hCov⟩ := packet9_freshCovarianceBranch_le_of_subwordInputs
  refine ⟨Kcov, hKcov, ?_⟩
  intro D P Q J l j hj first second rest A F pivot κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST δ a₀ θ
    hCommon hP hQ hD hδ hδε hB₀ ha₀ hκ hb hτ hM hsmall c₁' cΓ' h₁ hΓ hRate hWide hθ hθ₂
    side K L₀ C N hK hL₀ hC hside hLower hA d X Y s t won wmark n m δo lam a W R
    hΓsrc hOldP hOldQ hScaledP hScaledQ hPair hReserve hδo hsmallOrd hLocal hIn
  have hθ' : θ ≤ 1 := by linarith only [hθ₂]
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hδo₀ : 0 ≤ δo :=
    mul_nonneg (add_nonneg hB₀ (D.item5OrdinaryBranchLocalConstant_nonneg b M)) hδ
  let H : Hist d := fun k => Y.history k.val
  have hζ : 1 + KernelChart.z H = 1 + (Q.history d).2 := by
    change 1 + (if d < d + 1 then Q.history d else P.history d).2 = _
    rw [ite_eq_left (Nat.lt_succ_self _)]
  obtain ⟨_, _, _, hζP, hζQ, ha, hratio, hact⟩ :=
    P.covarianceBirth_ratioPrice_le_of_admissible Q hP hQ hD hsmall (le_rfl : d ≤ j + 1)
  have hζ₂ : ‖1 + KernelChart.z H‖ ≤ 2 := by
    rw [hζ]
    exact (le_max_right _ _).trans (hratio.trans (by norm_num))
  let U := packet9SourcedCutoffInput (D := D) H (Y.source d) F τ (fun _ => True) (Y.addressRemainder d)
  have hS r (owner : Fin n → Fin (r + 2)) i (hi : i ∈ Set.range owner) :
      let q := (item5AllocationSlots owner i).length - 1
      packet9TestedPositiveCoverMass U (fun k => A (item5AllocationSlotsEquiv owner i k).val) κ b s ≤
        ENNReal.ofReal (won q * (if q = m then side m else K)) := by
    intro q
    have h := packet9_untouchedAllocatedSource_le_of_subwordCaps Q P j (d + 2) F A owner i hi
      hκ hb'.le hC (fun q => ENNReal.ofReal (won q * side q)) hA hIn
    dsimp only at h
    have hp : min (d + 1) (j + 2) = d + 1 := by unfold d; simp
    have hw r : 0 ≤ won r := by
      unfold won packet9RouteBSubwordWeight
      simp only [Option.isNone_some, Bool.false_eq_true, ite_false, mul_one]
      have hsJ : 0 < infraredScale D.shell J := div_pos D.shell.dStar.property (by positivity)
      exact mul_nonneg (Real.rpow_nonneg hsJ.le _) (pow_nonneg (decay_pos _).le _)
    have hread : packet9TestedPositiveCoverMass U
        (fun k => A (item5AllocationSlotsEquiv owner i k).val) κ b s ≤
        ENNReal.ofReal (won q * side q) +
          if q = 0 then ENNReal.ofReal
            (2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * C * N)) else 0 := by
      simpa only [hp, U, H, Y, s, q] using h
        (by simpa only [hp, Y, d] using hΓsrc)
        (by simpa only [hp, Y, d, H] using hζ₂)
    have hqle : q ≤ m := by
      have hl := Fintype.card_le_of_injective _ (packet9_item5AllocationSlots_strictMono owner i).injective
      simp only [Fintype.card_fin] at hl
      unfold q m n at *
      omega
    by_cases hq : q = m
    · have hn : q ≠ 0 := by unfold m n at hq; omega
      rw [ite_eq_right hn, add_zero] at hread
      simpa only [hq, ite_true] using hread
    · have hlow := hLower q (by omega : q < m)
      rw [ite_eq_right hq]
      by_cases hz : q = 0
      · have hw0 : won 0 = decay (1 / 4) ^ l := by simp [won, packet9RouteBSubwordWeight]
        rw [hz, ite_eq_left rfl] at hread
        have hloc : ENNReal.ofReal
            (2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * C * N)) ≤
            ENNReal.ofReal (won 0 * L₀) := by
          rw [hw0]
          exact ENNReal.ofReal_le_ofReal (hLocal.trans_eq (mul_comm _ _))
        rw [hz] at hlow ⊢
        refine hread.trans ((add_le_add le_rfl hloc).trans ?_)
        rw [← ENNReal.ofReal_add (mul_nonneg (hw 0) (hside 0)) (mul_nonneg (hw 0) hL₀), ← mul_add]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hlow (hw 0))
      · rw [ite_eq_right hz, add_zero] at hread
        exact hread.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hL₀).trans hlow) (hw q)))
  let sib (r : ℕ) (i : Fin (r + 2)) := Classical.choose (exists_ne i)
  have hsib r i : i ≠ sib r i := (Classical.choose_spec (exists_ne i)).symm
  have hOrd r i : inheritedEmptyChildBudget Y Y j F κ τ b (M * s) (fun _ => True) (sib r i) i ≤
      ENNReal.ofReal δo := by
    have h := packet9_untouchedOrdinaryChild_le_of_commonPredecessors (sib r i) i (hsib r i)
      hCommon P Q j (d + 2) F hδ hδε hb hM hB₀ hP hQ hD
    simpa only [Nat.min_self, Y, s, d, δo] using h
  have hOrdFin r i := packet9_inheritedOrdinaryMasses_lt_top_of_emptyBudget Y Y j F κ τ b M (sib r i) i
    ((hOrd r i).trans_lt ENNReal.ofReal_lt_top)
  have hOrdSum r i :
      (∑ c ∈ Item5CenteredState.selection D d [], ∑' n, ∑ l,
        emptyChildLabelMass Y Y j F κ τ b (M * s) (fun _ => True) (sib r i) i c n l) ≤ ENNReal.ofReal δo := by
    have h := emptyChildLabelMass_sum_components Y Y j F κ τ b (M * s) hb' (fun _ => True)
      (sib r i) i (hOrdFin r i).1 (hOrdFin r i).2
    exact h.trans_le (hOrd r i)
  have hm := hCov P Q J l j hj pivot sib hsib first (second :: rest) F A hb' hκ hτ
    hRate hWide hθ hθ' h₁ hΓ hM ha hOldP hOldQ hScaledP hScaledQ hPair hζP hζQ
    (hratio.trans (by norm_num)) δo (side m) K hδo₀ hδo hsmallOrd hK hθ₂
    (hζ.trans_ne hζQ) (by rw [hζ]; exact hReserve)
    (fun r i => (hOrdFin r i).1) (fun r i => (hOrdFin r i).2) hOrdSum hS
  let g := (2 : ℝ) ^ (-(1 / 32 : ℝ) * J)
  have hg : 0 ≤ g := by unfold g; positivity
  have htime : decay (1 / 32) ^ d ≤ g := by
    rw [decay_pow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hh : (J : ℝ) ≤ d := by exact_mod_cast (show J ≤ d by rw [show d = J + l from hj]; omega)
    linarith only [hh]
  have hact' : ‖1 + (Q.history d).2‖ * a + ‖(Q.history d).2 - (P.history d).2‖ ≤ (193 / 96) * a₀ * g :=
    hact.trans (by
      calc
        _ ≤ (193 / 96 : ℝ) * (a₀ * g) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left htime ha₀) (by norm_num)
        _ = _ := by ring)
  have hw r : g * won r = wmark r := by
    unfold g won wmark packet9RouteBSubwordWeight
    simp only [Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ite_true, ite_false, mul_one]
    ring
  refine hm.trans ((mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hact') _) _).trans_eq ?_)
  have hfirst : ENNReal.ofReal (((193 / 96 : ℝ) * a₀) * g) =
      ENNReal.ofReal ((193 / 96 : ℝ) * a₀) * ENNReal.ofReal g :=
    ENNReal.ofReal_mul (by positivity)
  rw [hfirst]
  have hscale (r : ℕ) (z : ℝ) :
      ENNReal.ofReal g * ENNReal.ofReal (won r * z) = ENNReal.ofReal (wmark r * z) := by
    rw [← ENNReal.ofReal_mul hg, ← mul_assoc, hw]
  let F₁ := ENNReal.ofReal (lam * δo / 2)
  let F₂ := ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) - 2) * (max 1 (cΓ' / c₁')) ^ n)
  let F₃ := ENNReal.ofReal ((max 1 lam) ^ (n + 1)) *
    ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (n + 2) * (1 / 2 : ℝ) ^ r)
  let price := ENNReal.ofReal (((193 / 96 : ℝ) * a₀) * Kcov)
  change (ENNReal.ofReal ((193 / 96 : ℝ) * a₀) * ENNReal.ofReal g * ENNReal.ofReal Kcov) *
      (ENNReal.ofReal (won m * side m) * F₁ + F₂ * (ENNReal.ofReal (won m * K ^ n) * F₃)) =
    price * (ENNReal.ofReal (wmark m * side m) * F₁ + F₂ * (ENNReal.ofReal (wmark m * K ^ n) * F₃))
  have hprice : price = ENNReal.ofReal ((193 / 96 : ℝ) * a₀) * ENNReal.ofReal Kcov :=
    ENNReal.ofReal_mul (by positivity)
  calc
    _ = price * ((ENNReal.ofReal g * ENNReal.ofReal (won m * side m)) * F₁ +
          F₂ * ((ENNReal.ofReal g * ENNReal.ofReal (won m * K ^ n)) * F₃)) := by
      rw [hprice, mul_add, mul_add]
      congr 1 <;> ac_rfl
    _ = _ := by rw [hscale, hscale, hprice]

end TiltedIsing.Impl.RG.Weak51
end
