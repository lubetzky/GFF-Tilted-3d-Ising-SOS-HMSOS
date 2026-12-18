-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorCovarianceSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedCarry

import TiltedIsing.Impl.RG.JetKernelSharpCarrySplit
import TiltedIsing.Impl.RG.JetKernelLocalBound
import Mathlib.Tactic

/-! # Taylor preparation and carries in the joined norm -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private theorem retain_normalize_of_retain_zero {p} (K : JetKernel p) (ζ : ℂ)
    (h : K.retainIrrelevant = JetKernel.zero p) :
    (K.normalize ζ).retainIrrelevant = JetKernel.zero p := by
  classical
  apply JetKernel.ext_value
  funext n a x
  have hh := congrArg (fun U : JetKernel p => U.value n a x) h
  change (if jetIrrelevantWord a then ζ⁻¹ ^ (n / 2) * K.value n a x else 0) = 0
  change (if jetIrrelevantWord a then K.value n a x else 0) = 0 at hh
  split_ifs at hh ⊢
  · rw [hh, mul_zero]
  · rfl

private theorem trim_normalize_zero_of_onsite {p} [JetSamplingKernel] (K : JetKernel p)
    (ζ : ℂ) (hil : K.retainIrrelevant = JetKernel.zero p) (hK : K.IsOnsite)
    (D : InfraredShellData) (k : ℕ) :
    ((K.normalize ζ).trim D k) = JetKernel.zero p := by
  have hs : (K.normalize ζ).IsOnsite := by
    intro n a x hx
    simp only [JetKernel.normalize, hK n a x hx, mul_zero]
  unfold JetKernel.trim
  rw [retain_normalize_of_retain_zero K ζ hil,
    JetKernel.ofRelative_eq_zero p _ (hs.trimRelativeCoefficients_eq_zero D k)]
  apply JetKernel.ext_value
  funext n a x
  exact add_zero (0 : ℂ)

private theorem taylor_oldLocal_trim_normalize_zero (D : KernelChart) (hT : D.loc = .taylor)
    {j : ℕ} (H : Hist j) (ζ : ℂ) (k : ℕ) :
    D.rem k ((D.oldLocal H).normalize ζ) = JetKernel.zero D.p := by
  letI kernel : JetSamplingKernel := D.sampler
  unfold KernelChart.rem KernelChart.oldLocal KernelChart.kin KernelChart.embed
  rw [hT]
  apply trim_normalize_zero_of_onsite
  · rw [JetKernel.retainIrrelevant_add, JetKernel.localize_retainIrrelevant_eq_zero,
      JetKernel.localize_retainIrrelevant_eq_zero]
    apply JetKernel.ext_value
    funext n a x
    exact add_zero (0 : ℂ)
  · exact (JetKernel.localize_isOnsite _ _ _).add (JetKernel.localize_isOnsite _ _ _)

private theorem taylor_kin_trim_normalize_zero (D : KernelChart) (hT : D.loc = .taylor)
    (j : ℕ) (z ζ : ℂ) (k : ℕ) :
    D.rem k (((D.kin j z).smul (-1)).normalize ζ) = JetKernel.zero D.p := by
  classical
  letI kernel : JetSamplingKernel := D.sampler
  unfold KernelChart.rem KernelChart.kin KernelChart.embed
  rw [hT]
  apply trim_normalize_zero_of_onsite
  · have h := JetKernel.localize_retainIrrelevant_eq_zero D.p (infraredScale D.shell j)
      ⟨0, fun w a => z * D.unitJet w a, 0⟩
    apply JetKernel.ext_value
    funext n a x
    have hh := congrArg (fun U : JetKernel D.p => U.value n a x) h
    change (if jetIrrelevantWord a then (-1 : ℂ) *
      (JetKernel.localize D.p (infraredScale D.shell j) ⟨0, fun w a => z * D.unitJet w a, 0⟩).value
        n a x else 0) = 0
    change (if jetIrrelevantWord a then (JetKernel.localize D.p (infraredScale D.shell j)
      ⟨0, fun w a => z * D.unitJet w a, 0⟩).value n a x else 0) = 0 at hh
    split_ifs at hh ⊢
    · rw [hh, mul_zero]
    · rfl
  · intro n a x hx
    simp only [JetKernel.smul, (JetKernel.localize_isOnsite _ _ _) n a x hx, mul_zero]

private theorem taylor_quartic_trim_normalize_zero (D : KernelChart) (hT : D.loc = .taylor)
    (c ζ ξ : ℂ) (k : ℕ) :
    D.rem k (((jetLocalQuartic D.p c).normalize ξ).normalize ζ) = JetKernel.zero D.p := by
  letI kernel : JetSamplingKernel := D.sampler
  unfold KernelChart.rem
  rw [hT]
  apply trim_normalize_zero_of_onsite
  · apply retain_normalize_of_retain_zero
    apply JetKernel.retainIrrelevant_onsite_eq_zero
    intro h
    have hw := h.2.2 rfl
    simp [jetWordOrder, jetQuarticWord, JetMultiIndex.order, JetMultiIndex.zero] at hw
  · intro n a x hx
    have hw : (jetLocalQuartic D.p c).IsOnsite :=
      JetKernel.onsite_isOnsite _ _ _ _ _ _ _ _
    simp only [JetKernel.normalize, hw n a x hx, mul_zero]

private theorem insert_weight_sum {p} (r : KernelRoots p) (L : JetKernel p)
    (F : JetKernel p → ENNReal) :
    (∑' i, F ((r.insert L).term i)) = F L + ∑' i, F (r.term i) := by
  change (∑' i : Unit ⊕ r.Ix, F (Sum.elim (fun _ : Unit => L) r.term i)) = _
  rw [show (fun i : Unit ⊕ r.Ix => F (Sum.elim (fun _ : Unit => L) r.term i)) =
    Sum.elim (fun _ : Unit => F L) (fun i => F (r.term i)) by
      funext i
      cases i <;> rfl, ENNReal.summable.tsum_sum ENNReal.summable]
  simp

private theorem insert_tagged_weight_sum {p} (r : KernelRoots p) (L : JetKernel p)
    (F : JetKernel p → ENNReal) :
    (∑' i : {i : (r.insert L).Ix // (r.insert L).initialR i = true}, F ((r.insert L).term i.val)) =
      ∑' i : {i : r.Ix // r.initialR i = true}, F (r.term i.val) := by
  let e : {i : r.Ix // r.initialR i = true} ≃
      {i : (r.insert L).Ix // (r.insert L).initialR i = true} :=
    { toFun i := ⟨.inr i.val, i.property⟩
      invFun i := match i with
        | ⟨.inl _, h⟩ => nomatch h
        | ⟨.inr a, h⟩ => ⟨a, h⟩
      left_inv _ := rfl
      right_inv i := by
        rcases i with ⟨i | i, hi⟩
        · exact Bool.noConfusion hi
        · rfl }
  exact (e.tsum_eq (fun i => F ((r.insert L).term i.val))).symm

/-- Local insertion leaves the joined initial-tagged mass unchanged. -/
theorem KernelChart.taylorMarkInput_taggedJoinedMass_eq
    (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p) (κ b s : ℝ) :
    let Q := D.taylorMarkInput H R
    (∑' i : {i : Q.Ix // Q.initialR i = true}, wickJoinedNormAt (Q.term i.val) κ b s) =
      ∑' i : {i : R.Ix // R.initialR i = true}, wickJoinedNormAt (R.term i.val) κ b s := by
  dsimp only
  unfold KernelChart.taylorMarkInput
  rw [insert_tagged_weight_sum _ _ (fun K => wickJoinedNormAt K κ b s),
    insert_tagged_weight_sum _ _ (fun K => wickJoinedNormAt K κ b s),
    insert_tagged_weight_sum _ _ (fun K => wickJoinedNormAt K κ b s)]

/-- The three prescribed local addresses vanish after the fixed Taylor
trim. Each inherited remainder address instead keeps its own irrelevant
carry and, where present, its initial tag. -/
theorem KernelChart.taylorPreparedCarry_joinedMass_of_small
    (D : KernelChart) (hD : D.loc = .taylor) {j : ℕ}
    (H : Hist (j + 1)) (R : KernelRoots D.p) (κ b : ℝ)
    (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hz : ‖KernelChart.z H‖ ≤ 1 / 96)
    (hI : ∀ i, (R.term i).IsIrrelevant) :
    let ζ := 1 + KernelChart.z H
    let U := (D.taylorMarkInput H R).map (JetKernel.normalize ζ)
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    (∑' i, wickJoinedNormAt (D.rem (j + 2) (U.term i)) κ b t) ≤
        ENNReal.ofReal jetFlowCarryDecay * ∑' i, wickJoinedNormAt (R.term i) κ b s ∧
      (∑' i : {i : U.Ix // U.initialR i = true},
        wickJoinedNormAt (D.rem (j + 2) (U.term i.val)) κ b t) ≤
        ENNReal.ofReal jetFlowCarryDecay *
          ∑' i : {i : R.Ix // R.initialR i = true}, wickJoinedNormAt (R.term i.val) κ b s := by
  intro ζ U s t
  let Q := D.taylorMarkInput H R
  let F (K : JetKernel D.p) := wickJoinedNormAt (D.rem (j + 2) (K.normalize ζ)) κ b t
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : t = s / 2 := infraredScale_succ D.shell (j + 1)
  have hζ : ‖ζ - 1‖ ≤ 1 / 96 := by dsimp only [ζ]; rwa [add_sub_cancel_left]
  have hc (i : R.Ix) : F (R.term i) ≤ ENNReal.ofReal jetFlowCarryDecay * wickJoinedNormAt (R.term i) κ b s := by
    let sampler : JetSamplingKernel := D.sampler
    unfold F KernelChart.rem
    rw [hD]
    change wickJoinedNormAt (((R.term i).normalize ζ).trim D.shell (j + 2)) κ b t ≤ _
    rw [((hI i).normalize ζ).trim_eq, ht]
    exact wickJoinedNormAt_irrelevant_carry_bound (hI i) ζ hζ κ b s hκ hb hs
  change (∑' i, F (Q.term i)) ≤ _ ∧ (∑' i : {i : Q.Ix // Q.initialR i = true}, F (Q.term i.val)) ≤ _
  unfold Q KernelChart.taylorMarkInput
  simp only [insert_weight_sum, insert_tagged_weight_sum]
  have h0 : wickJoinedNormAt (JetKernel.zero D.p) κ b t = 0 := by simp [wickJoinedNormAt, JetKernel.zero]
  constructor
  · simp only [F, taylor_oldLocal_trim_normalize_zero D hD,
      taylor_kin_trim_normalize_zero D hD, taylor_quartic_trim_normalize_zero D hD, h0, zero_add]
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hc
  · rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum (fun i => hc i.val)

/-- The joined old-unit input charges all three prescribed local addresses
separately, with the quartic restored to the incoming field units. -/
theorem KernelChart.taylorMarkInput_joinedMass_le
    (D : KernelChart) (hD : D.loc = .taylor) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (κ b ε U : ℝ) (hb : 0 ≤ b) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hU : 0 ≤ U) (hunit : ∀ w a, ‖D.unitJet w a‖ ≤ U)
    (hnu : ∀ w, ‖(H (Fin.last (j + 1))).1.1 w‖ ≤ ε)
    (hslope : ∀ w a, ‖(H (Fin.last (j + 1))).1.2.1 w a‖ ≤ ε)
    (hquartic : ‖(H (Fin.last (j + 1))).1.2.2‖ ≤ ε) (hz : ‖KernelChart.z H‖ ≤ ε) :
    let s := infraredScale D.shell (j + 1)
    let a := D.taylorMarkInput H R
    (∑' i, wickJoinedNormAt (a.term i) κ b s) ≤
      ENNReal.ofReal (((6 * b ^ 2 + b ^ 4) * (1 + 2 * U) + (b * 2) ^ 4) * ε) +
        (∑' i, wickJoinedNormAt (R.term i) κ b s) := by
  intro s a
  let ζ := 1 + KernelChart.z H
  let Q := (jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).normalize ζ⁻¹
  let L := D.oldLocal H
  let K := (D.kin (j + 1) (KernelChart.z H)).smul (-1)
  let c := 6 * b ^ 2 + b ^ 4
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hKin : (D.kin (j + 1) (KernelChart.z H)).normAt κ b s ≤ ENNReal.ofReal (c * (ε * U)) := by
    unfold KernelChart.kin KernelChart.embed
    rw [hD]
    apply JetKernel.localize_normAt_le_of_coefficients_le _ _ _ _ hs _ _ (by positivity)
    · intro w
      simpa only [norm_zero] using mul_nonneg hε hU
    · intro w l
      simp only [norm_mul]
      exact mul_le_mul hz (hunit w l) (norm_nonneg _) hε
    · simpa only [norm_zero] using mul_nonneg hε hU
  have hL : L.normAt κ b s ≤ ENNReal.ofReal (c * ε) + ENNReal.ofReal (c * (ε * U)) := by
    unfold L KernelChart.oldLocal
    refine (JetKernel.add_normAt_le _ _ κ b s hs.le).trans (add_le_add ?_ hKin)
    unfold KernelChart.embed
    rw [hD]
    exact JetKernel.localize_normAt_le_of_coefficients_le _ _ _ _ hs _ ε hε hnu hslope
      (by simpa only [norm_zero])
  have hK : K.normAt κ b s ≤ ENNReal.ofReal (c * (ε * U)) := by
    dsimp only [K]
    rw [JetKernel.smul_normAt]
    simpa only [norm_neg, norm_one, ENNReal.ofReal_one, one_mul] using hKin
  have hζ : ‖(ζ⁻¹)⁻¹‖ ≤ 2 := by
    rw [inv_inv]
    exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hQ : Q.normAt κ b s ≤ ENNReal.ofReal ((b * 2) ^ 4 * ε) := by
    refine (normalize_normAt_le_of_degree_reserve _ ζ⁻¹ hb hs.le (by norm_num) hζ).trans ?_
    exact (jetLocalQuartic_normAt_le _ _ κ (b * 2) s hs).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hquartic (by positivity)))
  have hld : ∀ d : ℕ, 4 < d → ∀ v y, L.value d v y = 0 := by
    intro d hd v y
    unfold L KernelChart.oldLocal KernelChart.kin KernelChart.embed
    rw [hD]
    simp only [JetKernel.add, JetKernel.localize_value_eq_zero_of_four_lt _ _ _ _ hd, add_zero]
  have hkd : ∀ d : ℕ, 4 < d → ∀ v y, K.value d v y = 0 := by
    intro d hd v y
    unfold K KernelChart.kin KernelChart.embed
    rw [hD]
    simp only [JetKernel.smul, JetKernel.localize_value_eq_zero_of_four_lt _ _ _ _ hd, mul_zero]
  have hqd : ∀ d : ℕ, 4 < d → ∀ v y, Q.value d v y = 0 := by
    intro d hd v y
    have hn : d ≠ 4 := by omega
    simp [Q, JetKernel.normalize, jetLocalQuartic, JetKernel.onsite, hn]
  change (∑' i, wickJoinedNormAt ((((R.insert L).insert K).insert Q).term i) κ b s) ≤ _
  simp only [insert_weight_sum (F := fun J => wickJoinedNormAt J κ b s)]
  have hQ' := (wickJoinedNormAt_le_normAt_of_degree_le_four Q κ b s hs.le hqd).trans hQ
  have hK' := (wickJoinedNormAt_le_normAt_of_degree_le_four K κ b s hs.le hkd).trans hK
  have hL' := (wickJoinedNormAt_le_normAt_of_degree_le_four L κ b s hs.le hld).trans hL
  refine (add_le_add hQ' (add_le_add hK' (add_le_add hL' le_rfl))).trans_eq ?_
  rw [← add_assoc, ← add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

end TiltedIsing.Impl.RG.Packet3
