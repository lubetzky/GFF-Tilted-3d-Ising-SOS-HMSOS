-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SineBirthLabel

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PlainRestrictedBirth

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksCanonicalPretrim
import TiltedIsing.Impl.RG.CommonSignedTreeMarksBranchPropagation
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CovarianceLinear
import TiltedIsing.Impl.RG.CommonSignedTreeMarksBranchSeed
import Mathlib.Tactic

/-! # Restricted sine branching marks at a moving old-unit pairing -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

private theorem item4_markedBranch_point [JetSamplingKernel] :
    ∀ {κ : ℝ}, 0 ≤ κ → ∀ (D : KernelChart) {j : ℕ}
        (H : Hist (j + 1)) (R : KernelRoots D.p) (g : JetKernelOneStepPairingData D.p),
        ∀ {dg : JetKernelOneStepPairingData D.p} {s c₁ cΓ radius b η : ℝ}
            (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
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
        (∀ l m a b, Summable (F g.value l m a b) ∧
          (∑' x, F g.value l m a b x) ≤ (c₁ / s) * f l a * f m b) →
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
          (wickJoinedReweight (wickMarkedRoot g dg s ζ d mask K ⟨h, α, o⟩)
            κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal
          ((W * B) * ∏ i, if mask i (fun j => α ((d.words i).get j)) then
            D.sineInputChargedSlice H R (a i) (u i) κ s radius (fun j => α ((d.words i).get j)) else 0) := by
  intro κ hκ D j H R g dg s c₁ cΓ radius b η S T hS hT hr hη hs hb hR F f hg hdg r q m _ d hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  intro hdeg h root pivot hpin mask a u ζ α K W B
  let E := ENNReal.ofReal ((4 / 5 : ℝ) ^ q)
  let J := α ∘ Fin.natAdd (q + q)
  let C o := wickSineCompleteRetainedMass κ s
    (wickSineMarkedCompleteCoefficient d h g dg s o mask K α)
  have hW : 0 ≤ W := by dsimp only [W]; positivity [S.scale_pos]
  have hHalf : (1 / 2 : ℝ) ^ jetWordOrder J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hC := D.item4_sineComponent_markedIncomingMass_le_of_pairing hκ H R g S T hS hT hr hη hs hb hR
    hg hdg d hdeg h root pivot hpin mask a u α
  have hBound (o) : (wickJoinedReweight
      (wickMarkedRoot g dg s ζ d mask K ⟨h, α, o⟩) κ s).pretrimNorm κ b s ≤
      ENNReal.ofReal W * C o := by
    refine (wickMarkedRoot_joinedPretrim_le (by omega) d g dg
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

private theorem item4_sineComponent_markedCanonicalPretrim_le [JetSamplingKernel] :
    ∀ {κ : ℝ}, 0 ≤ κ → ∀ (D : KernelChart) {j : ℕ}
        (H : Hist (j + 1)) (R : KernelRoots D.p) (g : JetKernelOneStepPairingData D.p),
        ∀ {dg : JetKernelOneStepPairingData D.p} {s c₁ cΓ radius b η : ℝ}
            (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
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
        (∀ l m a b, Summable (F g.value l m a b) ∧
          (∑' x, F g.value l m a b x) ≤ (c₁ / s) * f l a * f m b) →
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
          (wickJoinedReweight (wickMarkedRoot g dg s ζ d.family d.mask K i)
            κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal
          (250 * η * (sineBranchWeight d (1 / Real.sqrt (2 * ‖ζ‖))
            (Real.sqrt ((5 / 4) * cΓ) / b) (2 * (c₁ / cΓ)) *
            ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then P i l else 0)) := by
  intro κ hκ D j H R g dg s c₁ cΓ radius b η S T hS hT hr hη hs hb hR F f hline hdline r d a u ζ hζ K P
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
        (wickJoinedReweight (wickMarkedRoot g dg s ζ d.family d.mask K ⟨h, α, o⟩)
          κ s).pretrimNorm κ b s
    have hp (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) (α) :
        M h α ≤ ENNReal.ofReal ((W * B) * ∏ i, A i (fun j => α ((d.family.words i).get j))) := by
      exact item4_markedBranch_point hκ D H R g S T hS hT hr hη hs hb hR hline hdline d.family hm hdeg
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
          (wickJoinedReweight (wickMarkedRoot g dg s ζ d.family d.mask K i)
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

/-- On the moving old-unit pairing, the full branching mass keeps
two ordinary activities. With an initial tag, one child contributes
the tagged activity. The sine displacements are combined on each
complete label with its marked line or entry fixed. -/
theorem KernelChart.item4_sineFreshBranchPretrimMass_sum_of_splitBudget [JetSamplingKernel] :
    ∀ {κ : ℝ}, 0 ≤ κ → ∀ (D : KernelChart) {j : ℕ}
        (H : Hist (j + 1)) (R : KernelRoots D.p) (g : JetKernelOneStepPairingData D.p),
        ∀ {dg : JetKernelOneStepPairingData D.p} {s c₁ cΓ radius b η : ℝ}
            (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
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
        (∀ l m a b, Summable (F g.value l m a b) ∧
          (∑' x, F g.value l m a b x) ≤ (c₁ / s) * f l a * f m b) →
        (∀ l m a b, Summable (F dg.value l m a b) ∧
          (∑' x, F dg.value l m a b x) ≤ ((η * c₁) / s) * f l a * f m b) →
        let ζ := 1 + KernelChart.z H
        let lam := 2 * (c₁ / cΓ)
        let τ := Real.sqrt ((5 / 4) * cΓ) / b
        ζ ≠ 0 → 1 / Real.sqrt (2 * ‖ζ‖) + 4 * τ ≤ 1 →
        let Q := ((R.insert (D.oldLocal H)).insert ((D.kin (j + 1) (KernelChart.z H)).smul (-1))).insert
          ((jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).normalize ζ⁻¹)
        let I := Unit ⊕ Unit ⊕ Unit ⊕ R.Ix
        let B := (r : ℕ) × JetKernelOneStepColorDatum (r + 2) × (Fin (r + 2) → I)
        let F (a : I) := ∑ u : sineAddressComponents a, D.sineInputActivity H R a u κ b s radius
        ∀ x m : ℝ, 0 ≤ x → 0 ≤ m → lam * x ≤ 1 →
          (∑' i, F i) ≤ ENNReal.ofReal x →
          (∑' i : {i : I // Q.initialR i = true}, F i.val) ≤ ENNReal.ofReal m →
        let W (z : B) := ∑ u : (i : Fin (z.1 + 2)) → sineAddressComponents (z.2.2 i),
          ∑ i : WickMarkedRootIndex z.2.1.family,
            (wickJoinedReweight (wickMarkedRoot g dg s ζ z.2.1.family z.2.1.mask (fun l => D.sineInputComponent H R (z.2.2 l) (u l)) i) κ s).pretrimNorm κ b s
        (∑' z, W z) ≤ ENNReal.ofReal (500 * η * lam * x ^ 2) ∧
          (∑' z : {z : B // (Q.contract g).initialR (.inr (.inr z)) = true}, W z.val) ≤
            ENNReal.ofReal (500 * η * lam * x * m) := by
  intro κ hκ D j H R g dg s c₁ cΓ radius b η S T hS hT hr hη hs hb hR G f hline hdline
    ζ lam τ hζ hreserve Q I B F x m hx hm hsmall hF htag W
  let k := 1 / Real.sqrt (2 * ‖ζ‖)
  have hlam : 0 ≤ lam := by dsimp only [lam]; positivity [S.line_pos, S.gram_pos]
  let L (z : B) (u : (i : Fin (z.1 + 2)) → sineAddressComponents (z.2.2 i)) : ℝ :=
    sineBranchWeight z.2.1 k τ lam * ∏ i, ∑ a,
      if jetKernelOneStepWordColorMask (z.2.1.color i) a then
        sineBranchDegreeWeight b s (z.2.1.degree i + 2) *
          D.sineInputChargedSlice H R (z.2.2 i) (u i) κ s radius a
      else 0
  let P (z : B) : ENNReal := ∑ u, ENNReal.ofReal (L z u)
  have hWP (z : B) : W z ≤ ENNReal.ofReal (250 * η) * P z := by
    unfold W P
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u _
    rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 250) hη.le)]
    exact item4_sineComponent_markedCanonicalPretrim_le hκ D H R g S T hS hT hr hη hs hb hR hline hdline z.2.1 z.2.2 u ζ hζ
  have htuple (r : ℕ) (a : Fin (r + 2) → I) :
      (∑' d, P ⟨r, d, a⟩) ≤
        ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
          lam ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹) * ∏ i, F (a i) := by
    let J i := sineAddressComponents (a i)
    let A (i : Fin (r + 2)) (u : J i) (n : ℕ) (l : Fin n → JetLeg) :=
      D.sineInputChargedSlice H R (a i) u κ s radius l
    let E r := ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
      lam ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹)
    have hU (i : Fin (r + 2)) (u : J i) :
        wickSineLabelActivity b s (A i u) = D.sineInputActivity H R (a i) u κ b s radius := rfl
    have hfin (u : (i : Fin (r + 2)) → J i) (i : Fin (r + 2)) :
        wickSineLabelActivity b s (A i (u i)) < ⊤ := by
      rw [hU]
      exact (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ (u i))).trans_lt
        ((ENNReal.le_tsum (a i)).trans_lt (hF.trans_lt ENNReal.ofReal_lt_top))
    calc
      _ = ∑ u : (i : Fin (r + 2)) → J i, ∑' d : JetKernelOneStepColorDatum (r + 2),
          ENNReal.ofReal (L ⟨r, d, a⟩ u) := by
        unfold P
        simpa only [tsum_fintype (f := fun u : (i : Fin (r + 2)) → J i => _)] using
          (ENNReal.tsum_comm (f := fun (d : JetKernelOneStepColorDatum (r + 2))
            (u : (i : Fin (r + 2)) → J i) => ENNReal.ofReal (L ⟨r, d, a⟩ u)))
      _ ≤ ∑ u : (i : Fin (r + 2)) → J i, E r * ∏ i, wickSineLabelActivity b s (A i (u i)) := by
        apply Finset.sum_le_sum
        intro u _
        have hh := sineBranch_count_le_of_labelActivities (r := r + 2) (by omega)
          k τ lam b s (by dsimp only [k]; positivity) (by dsimp only [τ]; positivity) hlam
          hb S.scale_pos hreserve (fun i => A i (u i))
          (fun i _ l => D.sineInputChargedSlice_nonneg H R _ _ κ s radius hr.le l) (hfin u)
        simpa only [show r + 2 - 1 = r + 1 by omega, E, one_div, inv_pow] using hh
      _ = _ := by
        simp_rw [hU]
        rw [← Finset.mul_sum, ← Fintype.prod_sum
          (fun i (v : J i) => D.sineInputActivity H R (a i) v κ b s radius)]
  obtain ⟨hp, hpt⟩ := Q.branchSeries_le_of_tuple_mass g F lam x m hlam hx hm hsmall hF htag P htuple
  constructor
  · refine (ENNReal.tsum_le_tsum hWP).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right hp _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 250) hη.le)]
    congr 1
    ring
  · refine (ENNReal.tsum_le_tsum (fun z : {z : B // (Q.contract g).initialR
      (.inr (.inr z)) = true} => hWP z.val)).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right hpt _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 250) hη.le)]
    congr 1
    ring

/-- The split sine budget on a moving shell pays the relative covariance
activity linearly on every original marked address. Restricting to
addresses whose ordinary inputs meet the initial tag replaces one
ordinary activity by that tagged activity. -/
theorem KernelChart.item4_sineBranchCovariance_pretrimMass_of_splitBudget [JetSamplingKernel]
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    {g dg : JetKernelOneStepPairingData D.p} {κ b c₁ cΓ η M : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) (hη : 0 < η)
    (S : SineBranchShellControl g κ (infraredScale D.shell (j + 1)) c₁ cΓ M)
    (T : SineBranchShellControl dg κ (infraredScale D.shell (j + 1)) (η * c₁) (η * cΓ) M)
    (hR : S.radius = T.radius) (hr : 0 < S.radius) (z : ℂ) :
    let s := infraredScale D.shell (j + 1)
    let ζ := 1 + KernelChart.z H
    ζ ≠ 0 →
    1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1 →
    (∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤) →
    ∀ x m : ℝ, 0 ≤ x → 0 ≤ m → 2 * (c₁ / cΓ) * x ≤ 1 →
    (∑' a : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix, ∑ u : sineAddressComponents a,
      D.sineInputActivity H R a u κ b s S.radius) ≤ ENNReal.ofReal x →
    (∑' i : {i : R.Ix // R.initialR i = true}, wickJoinedNormAt (R.term i.val) κ b s) ≤ ENNReal.ofReal m →
    let U := D.taylorMarkInput H R
    let P (i : FreshBranchMarkIndex R.Ix) := (wickJoinedReweight
      (wickMarkedRoot g (rescalePairing dg z) s ζ i.1.2.1.family i.1.2.1.mask
        (fun l => D.sineInputComponent H R (i.1.2.2 l) (i.2.1 l)) i.2.2) κ s).pretrimNorm κ b s
    let C := 500 * (2 * (c₁ / cΓ))
    (∑' i, P i) ≤ ENNReal.ofReal (C * (‖z‖ * η) * x ^ 2) ∧
      (∑' i : {i : FreshBranchMarkIndex R.Ix // (U.contract g).initialR (.inr (.inr i.1)) = true},
        P i.val) ≤ ENNReal.ofReal (C * (‖z‖ * η) * x * m) := by
  intro s ζ hζ hGram hFin x m hx hm hSmall hOrd hTagged U P C
  have hDisp := T.displacement
  rw [← hR] at hDisp
  obtain ⟨_, hTag⟩ := D.sineInputActivity_initial_sum_eq_of_joined H R κ b s S.radius hb S.shell.scale_pos hFin
  have hTag' := hTag.le.trans hTagged
  obtain ⟨hFull, hRestricted⟩ :=
    D.item4_sineFreshBranchPretrimMass_sum_of_splitBudget hκ H R g S.shell T.shell S.displacement hDisp
      hr hη rfl hb hFin (fun l n a d => by simpa only [mul_assoc] using S.lines l n a d)
      (fun l n a d => by simpa only [← hR, mul_assoc] using T.lines l n a d) hζ hGram
      x m hx hm hSmall hOrd hTag'
  let W (i : FreshBranchMarkIndex R.Ix) := (wickJoinedReweight
    (wickMarkedRoot g dg s ζ i.1.2.1.family i.1.2.1.mask
      (fun l => D.sineInputComponent H R (i.1.2.2 l) (i.2.1 l)) i.2.2) κ s).pretrimNorm κ b s
  have hP (i : FreshBranchMarkIndex R.Ix) : P i = ENNReal.ofReal ‖z‖ * W i := by
    dsimp only [P, W]
    rw [wickMarkedRoot_smul_direction, item4_joinedPretrim_smul]
  let B := (r : ℕ) × JetKernelOneStepColorDatum (r + 2) × (Fin (r + 2) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix)
  let E := {a : B // (U.contract g).initialR (.inr (.inr a)) = true}
  let e : ((a : E) × (_u : (i : Fin (a.val.1 + 2)) → sineAddressComponents (a.val.2.2 i)) ×
      WickMarkedRootIndex a.val.2.1.family) ≃
      {i : FreshBranchMarkIndex R.Ix // (U.contract g).initialR (.inr (.inr i.1)) = true} :=
    ⟨fun a => ⟨⟨a.1.val, a.2.1, a.2.2⟩, a.1.property⟩,
      fun a => ⟨⟨a.val.1, a.property⟩, a.val.2.1, a.val.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  letI componentFintype (a : B) (i : Fin (a.1 + 2)) :
      Fintype (sineAddressComponents (a.2.2 i)) := sineAddressComponentsFintype _
  have hAtoms (a : B) :
      (∑' u : (_u : (i : Fin (a.1 + 2)) → sineAddressComponents (a.2.2 i)) ×
        WickMarkedRootIndex a.2.1.family, W ⟨a, u⟩) =
      ∑ u : (i : Fin (a.1 + 2)) → sineAddressComponents (a.2.2 i),
        ∑ i : WickMarkedRootIndex a.2.1.family, W ⟨a, u, i⟩ := by
    rw [ENNReal.tsum_sigma']
    simp_rw [tsum_fintype (f := fun _ : WickMarkedRootIndex _ => _)]
    rw [tsum_fintype]
  constructor
  · simp_rw [hP]
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right (c := ENNReal.ofReal (500 * η * (2 * (c₁ / cΓ)) * x ^ 2))
      ?_ (ENNReal.ofReal ‖z‖)).trans_eq ?_
    · change (∑' i : (a : B) × (_u : (i : Fin (a.1 + 2)) → sineAddressComponents (a.2.2 i)) ×
        WickMarkedRootIndex a.2.1.family, W i) ≤ _
      rw [ENNReal.tsum_sigma']
      refine (tsum_congr (g := fun a : B =>
        ∑ u, ∑ i, W ⟨a, u, i⟩) hAtoms).le.trans hFull
    · rw [← ENNReal.ofReal_mul (norm_nonneg _)]
      congr 1
      dsimp only [C]
      ring
  · simp_rw [hP]
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right (c := ENNReal.ofReal (500 * η * (2 * (c₁ / cΓ)) * x * m))
      ?_ (ENNReal.ofReal ‖z‖)).trans_eq ?_
    · rw [← e.tsum_eq (fun i => W i.val), ENNReal.tsum_sigma']
      change (∑' a : E, ∑' u : (_u : (i : Fin (a.val.1 + 2)) →
        sineAddressComponents (a.val.2.2 i)) × WickMarkedRootIndex a.val.2.1.family,
        W ⟨a.val, u⟩) ≤ _
      refine (tsum_congr (g := fun a : E =>
        ∑ u, ∑ i, W ⟨a.val, u, i⟩) (fun a => hAtoms a.val)).le.trans hRestricted
    · rw [← ENNReal.ofReal_mul (norm_nonneg _)]
      congr 1
      dsimp only [C]
      ring

end TiltedIsing.Impl.RG.Packet3
