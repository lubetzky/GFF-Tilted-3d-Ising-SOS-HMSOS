-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4MarkedPlainLabel
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ContractEnvelope

import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlainGram
import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineDegreeReserve

/-! # Normal covariance birth bounds at plain Wick rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

/-- A child label is charged its share of the common completed colour mass,
in the input field units of the marked contraction. -/
private noncomputable def plainBirthChildWeight {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (b s : ℝ) (A : Fin r → ℕ → ℝ) (i : Fin r)
    (l : Fin (d.family.words i).length → JetLeg) : ℝ :=
  let a := fun j => l (Fin.cast (d.length i).symm j)
  (item4CompleteLabelProfile (d.color i) a).toReal *
    (item4ColorProfile (d.degree i) (d.color i) * A i (d.degree i)) /
    sineBranchDegreeWeight b s (d.degree i + 2)

private theorem plainBirthChildWeight_nonneg {r : ℕ} (d : JetKernelOneStepColorDatum r)
    {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (A : Fin r → ℕ → ℝ)
    (hA : ∀ i n, 0 ≤ A i n) (i : Fin r) (l : Fin (d.family.words i).length → JetLeg) :
    0 ≤ plainBirthChildWeight d b s A i l := by
  unfold plainBirthChildWeight sineBranchDegreeWeight
  exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (item4ColorProfile_nonneg _ _) (hA _ _)))
    (by positivity)

private theorem plainBirthChildWeight_bound {p : Fin 2 → ℝ × ℝ} {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (κ b s : ℝ) (hb : 0 < b) (hs : 0 < s)
    (K : Fin r → JetKernel p) (A : Fin r → ℕ → ℝ) (hA : ∀ i n, 0 ≤ A i n)
    (hK : ∀ i n, item4JoinedDegreeMass (K i) κ b s n ≤ ENNReal.ofReal (A i n))
    (i : Fin r) (l : Fin (d.family.words i).length → JetLeg) :
    (if d.mask i l then wickChildLabelBudget (K i) κ s l else 0) ≤
      plainBirthChildWeight d b s A i l := by
  let a := fun j => l (Fin.cast (d.length i).symm j)
  have hl : (fun j => a (Fin.cast (d.length i) j)) = l := by
    funext j
    simp [a]
  have hcast {m n : ℕ} (h : m = n) (u : Fin n → JetLeg) :
      wickChildLabelBudget (K i) κ s (fun j => u (Fin.cast h j)) =
        wickChildLabelBudget (K i) κ s u := by subst n; rfl
  have h := item4_markedOrdinaryLabelMass_le_of_degreeEnvelope (K i) κ b s hb hs
    (d.degree i) (d.color i) a (A i (d.degree i)) (hA _ _) (hK _ _)
  rw [← hcast (d.length i) a, ← d.mask_original, hl] at h
  have hweight : 0 < sineBranchDegreeWeight b s (d.degree i + 2) := by
    unfold sineBranchDegreeWeight
    positivity
  unfold plainBirthChildWeight
  apply (le_div_iff₀ hweight).2
  rw [mul_comm, mul_ite, mul_zero]
  exact h

/-- The fixed complete-label envelope indexed by an actual Wick history,
complete label and selected covariance occurrence. -/
@[expose] noncomputable def item4MarkedLabelEnvelope {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (b s c₁ cΓ η : ℝ) (ζmin : ℂ)
    (A : (i : Fin (r + 1)) → (Fin (d.family.words i).length → JetLeg) → ℝ)
    (j : WickMarkedRootIndex d.family) : ℝ :=
  let m := d.external
  let q := d.pairs
  let W := b ^ m * (s / 2) ^ ((m : ℝ) / 2 - 2) * ‖ζmin⁻¹ ^ (m / 2)‖ *
    ‖((r + 1).factorial : ℂ)⁻¹‖ * (‖jetKernelOneStepDatumNormalization d.family‖ / (m.factorial : ℝ))
  let B := (5 / 4 : ℝ) ^ q * (250 * η * ((cΓ * s) ^ (q - r) * (2 * c₁ / s) ^ r))
  (W * B) * ∏ i, A i (fun v => j.2.1 ((d.family.words i).get v))

/-- Use the complete-label profile for plain child words. -/
noncomputable def item4PlainBirthEnvelope {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (b s c₁ cΓ η : ℝ) (ζmin : ℂ) (A : Fin (r + 1) → ℕ → ℝ)
    (j : WickMarkedRootIndex d.family) : ℝ :=
  item4MarkedLabelEnvelope d b s c₁ cΓ η ζmin (plainBirthChildWeight d b s A) j

theorem item4MarkedLabelEnvelope_nonneg {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    {b s c₁ cΓ η : ℝ} (hb : 0 < b) (hs : 0 < s) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hη : 0 ≤ η)
    (ζmin : ℂ) (A : (i : Fin (r + 1)) → (Fin (d.family.words i).length → JetLeg) → ℝ)
    (hA : ∀ i l, 0 ≤ A i l) (j : WickMarkedRootIndex d.family) :
    0 ≤ item4MarkedLabelEnvelope d b s c₁ cΓ η ζmin A j := by
  unfold item4MarkedLabelEnvelope
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hA i _)

theorem item4PlainBirthEnvelope_nonneg {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    {b s c₁ cΓ η : ℝ} (hb : 0 < b) (hs : 0 < s) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hη : 0 ≤ η)
    (ζmin : ℂ) (A : Fin (r + 1) → ℕ → ℝ) (hA : ∀ i n, 0 ≤ A i n) (j : WickMarkedRootIndex d.family) :
    0 ≤ item4PlainBirthEnvelope d b s c₁ cΓ η ζmin A j := by
  exact item4MarkedLabelEnvelope_nonneg d hb hs hc₁ hcΓ hη ζmin _
    (fun i => plainBirthChildWeight_nonneg d hb hs A hA i) j

private theorem plainBirth_label_le [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ)
    {p : Fin 2 → ℝ × ℝ} {g dg : JetKernelOneStepPairingData p} {κ b c₁ cΓ η : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) (hη : 0 < η)
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D k) c₁ cΓ)
    (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D k) (η * c₁) (η * cΓ))
    {r q m : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + m))
    (hm : 2 ≤ m) (hdeg : ∀ i, 2 ≤ (d.words i).length)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (⟨0, by omega⟩ : Fin m))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (ζ ζmin : ℂ) (hζmin : ζmin ≠ 0) (hζ : ‖ζmin‖ ≤ ‖ζ‖)
    (hK : ∀ i, wickJoinedNormAt (K i) κ b (infraredScale D k) < ⊤)
    (j : WickMarkedRootIndex d) (A : Fin (r + 1) → ℝ) (hA : ∀ i, 0 ≤ A i)
    (hL : ∀ i, let l := fun v => j.2.1 ((d.words i).get v)
      (if mask i l then wickChildLabelBudget (K i) κ (infraredScale D k) l else 0) ≤ A i) :
    let s := infraredScale D k
    let W := b ^ m * (s / 2) ^ ((m : ℝ) / 2 - 2) * ‖ζmin⁻¹ ^ (m / 2)‖ *
      ‖((r + 1).factorial : ℂ)⁻¹‖ * (‖jetKernelOneStepDatumNormalization d‖ / (m.factorial : ℝ))
    let B := (5 / 4 : ℝ) ^ q * (250 * η * ((cΓ * s) ^ (q - r) * (2 * c₁ / s) ^ r))
    (wickJoinedReweight (wickMarkedRoot g dg s ζ d mask K j) κ s).pretrimNorm κ b s ≤
      ENNReal.ofReal ((W * B) * ∏ i, A i) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  intro s W B
  obtain ⟨S', hS'⟩ := plainGram_exists_with_displacement S
  obtain ⟨T', hT'⟩ := plainGram_exists_with_displacement T
  refine (item4_wickMarkedPlainLabel_pretrim_le_of_profile D k hκ hb S' T' hS' hT' (by norm_num)
    hη d (by omega) hdeg root pivot hpin mask K ζ hK j A hL).trans ?_
  have hpow : ‖ζ⁻¹ ^ ((n + 1) / 2)‖ ≤ ‖ζmin⁻¹ ^ ((n + 1) / 2)‖ := by
    simp only [norm_pow, norm_inv]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀
      (norm_pos_iff.mpr hζmin) hζ) _
  apply ENNReal.ofReal_le_ofReal
  dsimp only [W, B]
  have hprod : 0 ≤ ∏ i, A i := Finset.prod_nonneg fun i _ => hA i
  simp only [Nat.cast_add, Nat.cast_one]
  apply mul_le_mul_of_nonneg_right _ hprod
  apply mul_le_mul_of_nonneg_right _ (by positivity [S.scale_pos, S.line_pos, S.gram_pos])
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left hpow (by positivity [S.scale_pos])

/-- At a plain canonical birth the bound is uniform on every pencil whose
divisor has norm at least that of the common reference divisor. -/
theorem item4_plainBirth_pretrim_le_of_degreeEnvelope [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ)
    {p : Fin 2 → ℝ × ℝ} {g dg : JetKernelOneStepPairingData p} {κ b c₁ cΓ η : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) (hη : 0 < η)
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D k) c₁ cΓ)
    (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D k) (η * c₁) (η * cΓ))
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (K : Fin (r + 1) → JetKernel p)
    (ζ ζmin : ℂ) (hζmin : ζmin ≠ 0) (hζ : ‖ζmin‖ ≤ ‖ζ‖)
    (A : Fin (r + 1) → ℕ → ℝ) (hA : ∀ i n, 0 ≤ A i n) (hAs : ∀ i, Summable (A i))
    (hK : ∀ i n, item4JoinedDegreeMass (K i) κ b (infraredScale D k) n ≤ ENNReal.ofReal (A i n))
    (j : WickMarkedRootIndex d.family) :
    let s := infraredScale D k
    (wickJoinedReweight (wickMarkedRoot g dg s ζ d.family d.mask K j) κ s).pretrimNorm κ b s ≤
      ENNReal.ofReal (item4PlainBirthEnvelope d b s c₁ cΓ η ζmin A j) := by
  intro s
  have hKfin i := (item4_finiteJoined_of_degreeEnvelope (K i) κ b s S.scale_pos.le
    (A i) (hA i) (hAs i) (hK i)).trans_lt ENNReal.ofReal_lt_top
  have hm : 2 ≤ d.external := d.nonconstant
  obtain ⟨root, pivot, hpin⟩ := d.retained_pivot_exists ⟨0, by omega⟩
  have hdeg i : 2 ≤ (d.family.words i).length := by rw [d.length]; omega
  exact plainBirth_label_le D k hκ hb hη S T d.family hm hdeg root pivot hpin d.mask K ζ ζmin
    hζmin hζ hKfin j (fun i => plainBirthChildWeight d b s A i (fun v => j.2.1 ((d.family.words i).get v)))
    (fun i => plainBirthChildWeight_nonneg d hb S.scale_pos A hA i _)
    (fun i => plainBirthChildWeight_bound d κ b s hb S.scale_pos K A hA hK i _)

private theorem plainBirthChildWeight_sum_le {r : ℕ} (d : JetKernelOneStepColorDatum r)
    {b s : ℝ} (hb : 0 < b) (hs : 0 < s) (A : Fin r → ℕ → ℝ)
    (hA : ∀ i n, 0 ≤ A i n) (i : Fin r) :
    (∑ l, plainBirthChildWeight d b s A i l) ≤
      ((d.degree i + 2 : ℕ) + 1 : ℝ) ^ Fintype.card JetLeg *
        (item4ColorProfile (d.degree i) (d.color i) * A i (d.degree i)) /
        sineBranchDegreeWeight b s (d.degree i + 2) := by
  let e := Equiv.arrowCongr (finCongr (d.length i)).symm (Equiv.refl JetLeg)
  rw [← e.sum_comp]
  let P := item4CompleteLabelProfile (d.color i)
  let c := item4ColorProfile (d.degree i) (d.color i) * A i (d.degree i)
  let w := sineBranchDegreeWeight b s (d.degree i + 2)
  have hc : 0 ≤ c := mul_nonneg (item4ColorProfile_nonneg _ _) (hA _ _)
  have hw : 0 ≤ w := by dsimp [w, sineBranchDegreeWeight]; positivity
  have he (a : Fin (d.degree i + 2) → JetLeg) :
      plainBirthChildWeight d b s A i (e a) = (P a).toReal * c / w := by
    unfold plainBirthChildWeight
    have hword : (fun j => (e a) (Fin.cast (d.length i).symm j)) = a := by
      funext j
      simp [e, Equiv.arrowCongr, finCongr]
    rw [hword]
  simp_rw [he, ← Finset.sum_div, ← Finset.sum_mul]
  apply div_le_div_of_nonneg_right _ hw
  apply mul_le_mul_of_nonneg_right _ hc
  have h := item4CompleteLabelProfile_sum_le (d.color i)
  have hfin : (((↑(d.degree i + 2) : ENNReal) + 1) ^ Fintype.card JetLeg) ≠ ⊤ := by simp
  have hP a : P a ≠ ⊤ :=
    ((Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ a)).trans_lt
      (h.trans_lt (lt_top_iff_ne_top.mpr hfin))).ne
  rw [← ENNReal.toReal_sum (fun a _ => hP a)]
  simpa only [ENNReal.toReal_pow, ENNReal.toReal_add (by simp : (↑(d.degree i + 2) : ENNReal) ≠ ⊤)
    ENNReal.one_ne_top, ENNReal.toReal_natCast, ENNReal.toReal_one] using ENNReal.toReal_mono hfin h

private theorem one_add_sum_le_prod_one_add (I : Type) [Fintype I] (f : I → ℕ) :
    1 + ∑ i, f i ≤ ∏ i, (1 + f i) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h := Nat.mul_le_mul_left (1 + f i) ih
    nlinarith only [h, Nat.zero_le (f i * ∑ j ∈ S, f j)]

/-- Count the marked histories and complete labels with an arbitrary
nonnegative profile in incoming field units. The marked occurrence
choices cost a square of the degree budget per child. -/
theorem item4_markedLabelEnvelope_sum_le {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    {b s c₁ cΓ η : ℝ} (hb : 0 < b) (hs : 0 < s) (hc₁ : 0 ≤ c₁)
    (hcΓ : 0 < cΓ) (hη : 0 ≤ η) (ζmin : ℂ) (hζmin : ζmin ≠ 0)
    (A : (i : Fin (r + 1)) → (Fin (d.family.words i).length → JetLeg) → ℝ)
    (hA : ∀ i l, 0 ≤ A i l)
    (F : Fin (r + 1) → ℝ) (hF : ∀ i, (∑ l, A i l) * sineBranchDegreeWeight b s (d.degree i + 2) ≤ F i) :
    (∑ j : WickMarkedRootIndex d.family, item4MarkedLabelEnvelope d b s c₁ cΓ η ζmin A j) ≤
      (250 * η) * (sineBranchWeight d (1 / Real.sqrt (2 * ‖ζmin‖))
        (Real.sqrt ((5 / 4) * cΓ) / b) (2 * (c₁ / cΓ)) *
        ∏ i, (((d.degree i + 2 : ℕ) + 1 : ℝ) ^ 2) * F i) := by
  let H := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
  let N := (Nat.card (JetKernelOneStepAssignedWickTrees
    (fun i => d.degree i + 2 - d.retained i)) : ℝ)
  let q := d.pairs
  let m := d.external
  let W := b ^ m * (s / 2) ^ ((m : ℝ) / 2 - 2) * ‖ζmin⁻¹ ^ (m / 2)‖ *
    ‖((r + 1).factorial : ℂ)⁻¹‖ * (‖jetKernelOneStepDatumNormalization d.family‖ / (m.factorial : ℝ))
  let B := (5 / 4 : ℝ) ^ q * (250 * η * ((cΓ * s) ^ (q - r) * (2 * c₁ / s) ^ r))
  let L i := ∑ l, A i l
  let V (α : Fin (q + q + m) → JetLeg) :=
    ∏ i, A i (fun v => α ((d.family.words i).get v))
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hV α : 0 ≤ V α := Finset.prod_nonneg fun i _ =>
    hA i _
  by_cases h : Nonempty H
  · obtain ⟨hist⟩ := h
    have hpair : r + 1 - 1 ≤ d.pairs := by
      have htree := wickSpanningTrees_card hist.1.property
      have hhist := contractionHistory_le hist.2.val
      simp only [Fintype.card_fin, Finset.length_toList] at htree hhist
      change hist.1.val.card ≤ d.pairs at hhist
      omega
    have hmark (hist : H) :
        (Fintype.card (WickPrimitiveMark hist.1.val.toList.length
          (q - hist.1.val.toList.length)) : ℝ) ≤ (q + 1 : ℝ) ^ 2 := by
      have ht : hist.1.val.toList.length ≤ q := contractionHistory_le hist.2.val
      exact_mod_cast item4_wickPrimitiveMark_card_le ht
    have hN : (Fintype.card H : ℝ) ≤ N := by
      have hcap := congrArg (fun v : Fin (r + 1) → ℕ =>
        Nat.card (JetKernelOneStepAssignedWickTrees v)) (funext d.capacity)
      rw [← Nat.card_eq_fintype_card]
      dsimp only [H, N]
      exact_mod_cast (jetKernelOneStep_wick_histories_card_le d.family.blackVertex d.family.whiteVertex).trans_eq hcap
    have hvsum : (∑ α, V α) = ∏ i, L i :=
      wickCompleteLabels_sum_product d.family A
    have hsum : (∑ j : WickMarkedRootIndex d.family, item4MarkedLabelEnvelope d b s c₁ cΓ η ζmin A j) ≤
        (W * B) * N * ((q + 1 : ℝ) ^ 2 * ∏ i, L i) := by
      rw [Fintype.sum_sigma]
      simp only [Fintype.sum_prod_type]
      calc
        _ ≤ ∑ _hist : H, ∑ α, (q + 1 : ℝ) ^ 2 * ((W * B) * V α) := by
          apply Finset.sum_le_sum
          intro hist _
          apply Finset.sum_le_sum
          intro α _
          change (∑ _o, (W * B) * V α) ≤ _
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hmark hist) (mul_nonneg (mul_nonneg hW hB) (hV α))
        _ = (W * B) * (Fintype.card H : ℝ) * ((q + 1 : ℝ) ^ 2 * ∏ i, L i) := by
          simp only [← mul_assoc, ← Finset.mul_sum, hvsum, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          ring
        _ ≤ _ := by
          have hL i : 0 ≤ L i := Finset.sum_nonneg fun l _ =>
            hA i l
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg (fun i _ => hL i)))
          exact mul_le_mul_of_nonneg_left hN (mul_nonneg hW hB)
    have hp : (q + 1 : ℝ) ^ 2 ≤ ∏ i, (((d.degree i + 2 : ℕ) + 1 : ℝ) ^ 2) := by
      have hq : q + 1 ≤ ∏ i, (1 + (d.degree i + 2)) := by
        refine le_trans ?_ (one_add_sum_le_prod_one_add _ _)
        rw [d.total_degree]
        dsimp only [q]
        omega
      have hq' : (q + 1 : ℝ) ≤ ∏ i, (((d.degree i + 2 : ℕ) + 1 : ℝ)) := by
        exact_mod_cast (by simpa only [Nat.add_comm 1] using hq)
      rw [Finset.prod_pow]
      exact pow_le_pow_left₀ (by positivity) hq' _
    have hengine :
        (W * B) * N =
          (250 * η) * (sineBranchWeight d (1 / Real.sqrt (2 * ‖ζmin‖))
            (Real.sqrt ((5 / 4) * cΓ) / b) (2 * (c₁ / cΓ)) *
            ∏ i, sineBranchDegreeWeight b s (d.degree i + 2)) := by
      have he := sineBranch_markedWeight_eq_engineering_of_history d hpair b s c₁ cΓ η ζmin hb hs hcΓ hζmin
      dsimp only at he
      rw [Nat.add_sub_cancel] at he
      dsimp only [W, B, q, m, N]
      convert he using 1 <;> ring
    refine hsum.trans ?_
    rw [hengine]
    let a : ℝ := 1 / Real.sqrt (2 * ‖ζmin‖)
    let τ := Real.sqrt ((5 / 4) * cΓ) / b
    let lam := 2 * (c₁ / cΓ)
    let C := sineBranchWeight d a τ lam
    let U i := sineBranchDegreeWeight b s (d.degree i + 2)
    have hU i : 0 < U i := by dsimp only [U, sineBranchDegreeWeight]; positivity
    have hL i : 0 ≤ L i := Finset.sum_nonneg fun l _ =>
      hA i l
    have hC : 0 ≤ C := by dsimp only [C, sineBranchWeight, a, τ, lam]; positivity
    change ((250 * η) * (C * ∏ i, U i)) * ((q + 1 : ℝ) ^ 2 * ∏ i, L i) ≤
      (250 * η) * (C * ∏ i, (((d.degree i + 2 : ℕ) + 1 : ℝ) ^ 2) * F i)
    rw [show ((250 * η) * (C * ∏ i, U i)) * ((q + 1 : ℝ) ^ 2 * ∏ i, L i) =
        ((250 * η) * C) * ((q + 1 : ℝ) ^ 2 * ((∏ i, U i) * ∏ i, L i)) by ring, ← mul_assoc (250 * η) C]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have ht : 0 ≤ (∏ i, U i) * ∏ i, L i :=
      mul_nonneg (Finset.prod_nonneg fun i _ => (hU i).le) (Finset.prod_nonneg fun i _ => hL i)
    refine (mul_le_mul_of_nonneg_right hp ht).trans ?_
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · intro i _
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (hU i).le (hL i))
    · intro i _
      rw [mul_comm (U i)]
      exact mul_le_mul_of_nonneg_left (hF i) (sq_nonneg _)
  · letI emptyHistory : IsEmpty H := not_nonempty_iff.mp h
    letI emptyIndex : IsEmpty (WickMarkedRootIndex d.family) :=
      ⟨fun i => emptyHistory.false i.1⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hF₀ i : 0 ≤ F i := (mul_nonneg (Finset.sum_nonneg (fun l _ => hA i l))
      (by unfold sineBranchDegreeWeight; positivity)).trans (hF i)
    have hProd : 0 ≤ ∏ i, (((d.degree i + 2 : ℕ) + 1 : ℝ) ^ 2) * F i :=
      Finset.prod_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hF₀ i)
    unfold sineBranchWeight
    positivity

/-- The plain colour profiles partition the common child masses. The
complete labels and selected occurrences cost a fixed polynomial in
each complete degree before the canonical sum over data. -/
theorem item4_plainBirthEnvelope_sum_le {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    {b s c₁ cΓ η : ℝ} (hb : 0 < b) (hs : 0 < s) (hc₁ : 0 ≤ c₁)
    (hcΓ : 0 < cΓ) (hη : 0 ≤ η)
    (ζmin : ℂ) (hζmin : ζmin ≠ 0) (A : Fin (r + 1) → ℕ → ℝ) (hA : ∀ i n, 0 ≤ A i n) :
    let Ap i n := (((n + 2 : ℕ) + 1 : ℝ) ^ (Fintype.card JetLeg + 2)) * A i n
    (∑ j : WickMarkedRootIndex d.family, item4PlainBirthEnvelope d b s c₁ cΓ η ζmin A j) ≤
      (250 * η) * item4CountedEnvelope d Ap (1 / Real.sqrt (2 * ‖ζmin‖))
        (Real.sqrt ((5 / 4) * cΓ) / b) (2 * (c₁ / cΓ)) := by
  intro Ap
  let F (i : Fin (r + 1)) := (((d.degree i + 2 : ℕ) + 1 : ℝ) ^ Fintype.card JetLeg) *
    (item4ColorProfile (d.degree i) (d.color i) * A i (d.degree i))
  have hF i : (∑ l, plainBirthChildWeight d b s A i l) * sineBranchDegreeWeight b s (d.degree i + 2)
      ≤ F i := by
    apply (le_div_iff₀ ?_).mp (plainBirthChildWeight_sum_le d hb hs A hA i)
    unfold sineBranchDegreeWeight
    positivity
  refine (item4_markedLabelEnvelope_sum_le d hb hs hc₁ hcΓ hη ζmin hζmin (plainBirthChildWeight d b s A)
    (fun i => plainBirthChildWeight_nonneg d hb hs A hA i) F hF).trans_eq ?_
  have he : (∏ i, (((d.degree i + 2 : ℕ) + 1 : ℝ) ^ 2) * F i) =
      ∏ i, item4ColorProfile (d.degree i) (d.color i) * Ap i (d.degree i) := by
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [F, Ap]
    rw [pow_add]
    ring
  rw [he]
  simp only [item4CountedEnvelope, jetPropagatorMarkDatumEnvelope, sineBranchWeight, mul_assoc]

end TiltedIsing.Impl.RG.Packet3
