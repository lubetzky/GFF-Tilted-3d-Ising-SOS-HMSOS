-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksBranchPretrim

import Mathlib.Tactic

/-! # Canonical sum of outgoing signed marked branching kernels -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

private theorem sineMarkedChildColorSum {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (i : Fin r)
    (F : {m : ℕ} → (Fin m → JetLeg) → ℝ) :
    (∑ a : Fin (d.family.words i).length → JetLeg, if d.mask i a then F a else 0) =
      ∑ a : Fin (d.degree i + 2) → JetLeg, if jetKernelOneStepWordColorMask (d.color i) a then F a else 0 := by
  let e : (Fin (d.degree i + 2) → JetLeg) ≃ (Fin (d.family.words i).length → JetLeg) :=
    Equiv.arrowCongr (finCongr (d.length i)).symm (Equiv.refl _)
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  change (if d.mask i (fun j => a (Fin.cast (d.length i) j)) then
    F (fun j => a (Fin.cast (d.length i) j)) else 0) = _
  have hcast {v w : ℕ} (h : v = w) (α : Fin w → JetLeg) :
      F (fun j : Fin v => α (Fin.cast h j)) = F α := by subst w; rfl
  rw [d.mask_original, hcast]

private theorem hpoint [JetSamplingKernel] :
    ∀ {κ : ℝ}, 0 ≤ κ → ∀ (D : KernelChart) {j : ℕ}
        (H : Hist (j + 1)) (R : KernelRoots D.p),
        ∀ {dg : JetKernelOneStepPairingData D.p} {s c₁ cΓ radius b η : ℝ}
            (S : JetKernelTreeShellControl (D.oldUnitPair H) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
            (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ))
            (_hS : S.HasDisplacementBound radius) (_hT : T.HasDisplacementBound radius)
            (_hr : 0 < radius) (_hη : 0 < η)
            (_hs : s = infraredScale D.shell (j + 1)) (_hb : 0 < b)
            (_hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤),
        let F (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
            (l m : JetLeg) (a b : Option (Fin 2)) (x : Pt) :=
          ‖sineWickCovariance G a b (l, x) (m, 0)‖ *
            jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
        let f (l : JetLeg) (a : Option (Fin 2)) := a.elim 1 (fun _ => radius) * s ^ l.2.order
        (∀ l m a b, Summable (F (D.oldUnitPair H).value l m a b) ∧
          (∑' x, F (D.oldUnitPair H).value l m a b x) ≤ (c₁ / s) * f l a * f m b) →
        (∀ l m a b, Summable (F dg.value l m a b) ∧
          (∑' x, F dg.value l m a b x) ≤ ((η * c₁) / s) * f l a * f m b) →
        ∀ {r q m : ℕ} [Nontrivial (Fin (r + 1))]
            (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + m))
            (hm : 2 ≤ m) (hdeg : ∀ i, 2 ≤ (d.words i).length)
            (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
            (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
            (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (⟨0, by omega⟩ : Fin m))
            (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
            (a : Fin (r + 1) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix)
            (u : (i : Fin (r + 1)) → sineAddressComponents (a i))
            (ζ : ℂ) (α : Fin (q + q + m) → JetLeg),
        let K i := D.sineInputComponent H R (a i) (u i)
        let W := b ^ m * (s / 2) ^ ((m : ℝ) / 2 - 2) *
          ‖ζ⁻¹ ^ (m / 2)‖ * ‖((r + 1).factorial : ℂ)⁻¹‖ *
          (‖jetKernelOneStepDatumNormalization d‖ / (m.factorial : ℝ))
        let B := 250 * η * ((cΓ * s) ^ (q - r) * (2 * c₁ / s) ^ r)
        (∑ o, ENNReal.ofReal ((4 / 5 : ℝ) ^ q) *
          (wickJoinedReweight (wickMarkedRoot (D.oldUnitPair H) dg s ζ d mask K ⟨h, α, o⟩)
            κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal
          ((W * B) * ∏ i, if mask i (fun j => α ((d.words i).get j)) then
            D.sineInputChargedSlice H R (a i) (u i) κ s radius (fun j => α ((d.words i).get j)) else 0) := by
  intro κ hκ D j H R dg s c₁ cΓ radius b η S T hS hT hr hη hs hb hR F f hg hdg r q m _ d hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  intro hdeg h root pivot hpin mask a u ζ α K W B
  let E := ENNReal.ofReal ((4 / 5 : ℝ) ^ q)
  let J := α ∘ Fin.natAdd (q + q)
  let C o := wickSineCompleteRetainedMass κ s
    (wickSineMarkedCompleteCoefficient d h (D.oldUnitPair H) dg s o mask K α)
  have hW : 0 ≤ W := by dsimp only [W]; positivity [S.scale_pos]
  have hHalf : (1 / 2 : ℝ) ^ jetWordOrder J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hC := D.sineComponent_markedIncomingMass_le_of_joined hκ H R S T hS hT hr hη hs hb hR
    hg hdg d hdeg h root pivot hpin mask a u α
  have hBound (o) : (wickJoinedReweight
      (wickMarkedRoot (D.oldUnitPair H) dg s ζ d mask K ⟨h, α, o⟩) κ s).pretrimNorm κ b s ≤
      ENNReal.ofReal W * C o := by
    refine (wickMarkedRoot_joinedPretrim_le (by omega) d (D.oldUnitPair H) dg
      κ b s hb.le S.scale_pos ζ mask K ⟨h, α, o⟩).trans ?_
    simpa only [W, J, C, Nat.cast_add, Nat.cast_one] using
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hW hHalf)) (C o))
  refine (Finset.sum_le_sum (fun o _ => mul_le_mul_right (hBound o) E)).trans ?_
  simp_rw [mul_left_comm E]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_right hC _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hW]
  congr 1
  dsimp only [B, KernelChart.sineInputChargedSlice]
  simp_rw [show ∀ (i : Fin (r + 1)),
      (if mask i (fun j => α ((d.words i).get j)) then
        (if (D.sineInputSlopeComponent H R (a i) (u i)).isSome then radius else 1) *
          D.sineComponentLabelBudget H R (a i) (u i) κ s (fun j => α ((d.words i).get j)) else 0) =
      (if (D.sineInputSlopeComponent H R (a i) (u i)).isSome then radius else 1) *
        (if mask i (fun j => α ((d.words i).get j)) then
          D.sineComponentLabelBudget H R (a i) (u i) κ s (fun j => α ((d.words i).get j)) else 0) from
    fun i => by split_ifs <;> simp, Finset.prod_mul_distrib]
  ring

/-- Each actual exterior-projected complete label is charged to its
original compatible history and selected covariance slot. The canonical
branch count keeps unchanged child factors and pays the mark choices
by the same squared Gram reserve as the fixed-trim estimate. -/
theorem KernelChart.sineComponent_markedCanonicalPretrim_le_of_joined [JetSamplingKernel] :
    ∀ {κ : ℝ}, 0 ≤ κ → ∀ (D : KernelChart) {j : ℕ}
        (H : Hist (j + 1)) (R : KernelRoots D.p),
        ∀ {dg : JetKernelOneStepPairingData D.p} {s c₁ cΓ radius b η : ℝ}
            (S : JetKernelTreeShellControl (D.oldUnitPair H) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
            (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ))
            (_hS : S.HasDisplacementBound radius) (_hT : T.HasDisplacementBound radius)
            (_hr : 0 < radius) (_hη : 0 < η)
            (_hs : s = infraredScale D.shell (j + 1)) (_hb : 0 < b)
            (_hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤),
        let F (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
            (l m : JetLeg) (a b : Option (Fin 2)) (x : Pt) :=
          ‖sineWickCovariance G a b (l, x) (m, 0)‖ *
            jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
        let f (l : JetLeg) (a : Option (Fin 2)) := a.elim 1 (fun _ => radius) * s ^ l.2.order
        (∀ l m a b, Summable (F (D.oldUnitPair H).value l m a b) ∧
          (∑' x, F (D.oldUnitPair H).value l m a b x) ≤ (c₁ / s) * f l a * f m b) →
        (∀ l m a b, Summable (F dg.value l m a b) ∧
          (∑' x, F dg.value l m a b x) ≤ ((η * c₁) / s) * f l a * f m b) →
        ∀ {r : ℕ} (d : JetKernelOneStepColorDatum (r + 2))
          (a : Fin (r + 2) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix)
          (u : (i : Fin (r + 2)) → sineAddressComponents (a i))
          (ζ : ℂ), ζ ≠ 0 →
        let K i := D.sineInputComponent H R (a i) (u i)
        let P (i : Fin (r + 2)) (l : Fin (d.degree i + 2) → JetLeg) :=
          sineBranchDegreeWeight b s (d.degree i + 2) * D.sineInputChargedSlice H R
            (a i) (u i) κ s radius l
        (∑ i : WickMarkedRootIndex d.family,
          (wickJoinedReweight (wickMarkedRoot (D.oldUnitPair H) dg s ζ d.family d.mask K i)
            κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal
          (250 * η * (sineBranchWeight d (1 / Real.sqrt (2 * ‖ζ‖))
            (Real.sqrt ((5 / 4) * cΓ) / b) (2 * (c₁ / cΓ)) *
            ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then P i l else 0)) := by
  intro κ hκ D j H R dg s c₁ cΓ radius b η S T hS hT hr hη hs hb hR F f hline hdline r d a u ζ hζ K P
  let W := b ^ d.external * (s / 2) ^ ((d.external : ℝ) / 2 - 2) *
    ‖ζ⁻¹ ^ (d.external / 2)‖ * ‖((r + 2).factorial : ℂ)⁻¹‖ *
    (‖jetKernelOneStepDatumNormalization d.family‖ / (d.external.factorial : ℝ))
  let N := (Nat.card (JetKernelOneStepAssignedWickTrees
    (fun i => d.degree i + 2 - d.retained i)) : ℝ)
  let L (i : Fin (r + 2)) :=
    ∑ l : Fin (d.degree i + 2) → JetLeg, if jetKernelOneStepWordColorMask (d.color i) l then
      D.sineInputChargedSlice H R (a i) (u i) κ s radius l else 0
  let V := (cΓ * s) ^ (d.pairs - (r + 1)) * (2 * c₁ / s) ^ (r + 1)
  have hm : 2 ≤ d.external := d.nonconstant
  obtain ⟨root, pivot, hpin⟩ := d.retained_pivot_exists ⟨0, by omega⟩
  have hdeg i : 2 ≤ (d.family.words i).length := by rw [d.length]; omega
  have hW : 0 ≤ W := by dsimp only [W]; positivity [S.scale_pos]
  by_cases h : Nonempty (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
  · obtain ⟨hist⟩ := h
    have hlen := wickSpanningTrees_card hist.1.property
    have hpair := contractionHistory_le hist.2.val
    simp only [Fintype.card_fin, Finset.length_toList] at hlen hpair
    change hist.1.val.card ≤ d.pairs at hpair
    have hpair' : r + 2 - 1 ≤ d.pairs := by omega
    have hengineering := sineBranch_markedWeight_eq_engineering_of_history d hpair' b s c₁ cΓ η ζ
      hb S.scale_pos S.gram_pos hζ
    have hWP : W * (250 * η * ((5 / 4 : ℝ) ^ d.pairs * V)) * N =
        (250 * η) * (sineBranchWeight d (1 / Real.sqrt (2 * ‖ζ‖))
          (Real.sqrt ((5 / 4) * cΓ) / b) (2 * (c₁ / cΓ)) *
          ∏ i, sineBranchDegreeWeight b s (d.degree i + 2)) := by
      simpa only [W, V, N, show r + 2 - 1 = r + 1 by omega] using hengineering
    let N' := (Nat.card (JetKernelOneStepAssignedWickTrees
      (fun v => Nat.card {q : Fin d.pairs ⊕ Fin d.pairs //
        Sum.elim d.family.blackVertex d.family.whiteVertex q = v})) : ℝ)
    have hN : N' = N := congrArg (fun v : Fin (r + 2) → ℕ =>
      (Nat.card (JetKernelOneStepAssignedWickTrees v) : ℝ)) (funext d.capacity)
    have hP (i : Fin (r + 2)) : (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then P i l else 0) =
        sineBranchDegreeWeight b s (d.degree i + 2) * L i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      split_ifs <;> simp [P]
    have hM i := sineMarkedChildColorSum d i (D.sineInputChargedSlice H R (a i) (u i) κ s radius)
    let A (i : Fin (r + 2)) (l : Fin (d.family.words i).length → JetLeg) :=
      if d.mask i l then D.sineInputChargedSlice H R (a i) (u i) κ s radius l else 0
    let E := (4 / 5 : ℝ) ^ d.pairs
    have hE : 0 < E := by dsimp only [E]; positivity
    let B := 250 * η * V
    have hB : 0 ≤ B := by dsimp only [B, V]; positivity [S.gram_pos, S.line_pos, S.scale_pos]
    have hA i l : 0 ≤ A i l := by
      unfold A
      split_ifs
      · exact D.sineInputChargedSlice_nonneg H R _ _ κ s radius hr.le _
      · exact le_rfl
    let M (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
        (α : Fin (d.pairs + d.pairs + d.external) → JetLeg) :=
      ∑ o, ENNReal.ofReal E *
        (wickJoinedReweight (wickMarkedRoot (D.oldUnitPair H) dg s ζ d.family d.mask K ⟨h, α, o⟩)
          κ s).pretrimNorm κ b s
    have hp (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) (α) :
        M h α ≤ ENNReal.ofReal ((W * B) * ∏ i, A i (fun j => α ((d.family.words i).get j))) := by
      exact hpoint hκ D H R S T hS hT hr hη hs hb hR hline hdline d.family hm hdeg
        h root pivot hpin d.mask a u ζ α
    have hall : (∑ h, ∑ α, M h α) ≤ ENNReal.ofReal
        (N * ((W * B) * ∏ i, L i)) := by
      let C := (W * B) * ∏ i, L i
      have hL i : 0 ≤ L i := by
        have hsum : 0 ≤ ∑ l, A i l := Finset.sum_nonneg (fun l _ => hA i l)
        simpa only [A, L, hM] using hsum
      have hC : 0 ≤ C :=
        mul_nonneg (mul_nonneg hW hB) (Finset.prod_nonneg (fun i _ => hL i))
      calc
        _ ≤ ∑ _h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
            ENNReal.ofReal C := by
          apply Finset.sum_le_sum
          intro h _
          have hsum := wickSineFixedTrim_sum_completeLabels_le_of_rows d.family (M h) A
            0 (W * B) le_rfl (mul_nonneg hW hB) hA (fun α => by simpa using hp h α)
          refine hsum.trans_eq ?_
          simp only [zero_mul, add_zero, one_mul, A, hM, C]
          rfl
        _ = ENNReal.ofReal ((Nat.card
            (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) : ℝ) * C) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hC)]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (by
            rw [← hN]
            dsimp only [N']
            exact_mod_cast jetKernelOneStep_wick_histories_card_le d.family.blackVertex d.family.whiteVertex) hC)
    have hreserve :
        ENNReal.ofReal E * (∑ i : WickMarkedRootIndex d.family,
          (wickJoinedReweight (wickMarkedRoot (D.oldUnitPair H) dg s ζ d.family d.mask K i)
            κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal (N * ((W * B) * ∏ i, L i)) := by
      rw [Finset.mul_sum, Fintype.sum_sigma]
      simp only [Fintype.sum_prod_type]
      exact hall
    have hEinv : (ENNReal.ofReal E)⁻¹ = ENNReal.ofReal ((5 / 4 : ℝ) ^ d.pairs) := by
      rw [← ENNReal.ofReal_inv_of_pos hE]
      dsimp only [E]
      rw [← inv_pow]
      norm_num
    have hh := mul_le_mul_right hreserve (ENNReal.ofReal E)⁻¹
    rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hE)
      ENNReal.ofReal_ne_top, one_mul, hEinv, ← ENNReal.ofReal_mul (by positivity)] at hh
    refine hh.trans_eq ?_
    congr 1
    calc
      _ = (W * (250 * η * ((5 / 4 : ℝ) ^ d.pairs * V)) * N) * ∏ i, L i := by
        dsimp only [B]
        ring
      _ = _ := by rw [hWP]; simp_rw [hP, Finset.prod_mul_distrib]; ring
  · letI emptyHist : IsEmpty (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) :=
      not_nonempty_iff.mp h
    simp [WickMarkedRootIndex]

end TiltedIsing.Impl.RG.Packet3
