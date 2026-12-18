-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelPreparation

import TiltedIsing.Impl.RG.JetKernelSharpCarrySplit
import TiltedIsing.Impl.RG.JetKernelTreeDatumSum
import Mathlib.Tactic

/-! # Incoming prescribed activities and the irrelevant carry -/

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

private theorem tsum_insert_apply {p} (r : KernelRoots p) (L : JetKernel p)
    (F : JetKernel p → ENNReal) :
    (∑' i, F ((r.insert L).term i)) = F L + ∑' i, F (r.term i) := by
  change (∑' i : Unit ⊕ r.Ix, F (Sum.elim (fun _ : Unit => L) r.term i)) = _
  rw [show (fun i : Unit ⊕ r.Ix => F (Sum.elim (fun _ : Unit => L) r.term i)) =
    Sum.elim (fun _ : Unit => F L) (fun i => F (r.term i)) by
      funext i
      cases i <;> rfl, ENNReal.summable.tsum_sum ENNReal.summable]
  simp

/-- The three local carry contributions at positive depth are zero
after the fixed trim. The remaining sum uses the actual preceding
remainder family, with its original address multiplicities. -/
theorem KernelChart.taylorOldUnitCarry_mass_le (D : KernelChart) (hT : D.loc = .taylor)
    (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ) (j : ℕ)
    (κ b : ℝ) (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hζ : ‖(h (j + 1)).2‖ ≤ 1 / 96) :
    let H : Hist (j + 1) := fun i => h i.val
    let s := infraredScale D.shell (j + 1)
    let ζ := 1 + KernelChart.z H
    let a := D.oldUnitRootInput H (D.rootFull V h (j + 1))
    let r := (D.rootOut V h j).map (D.rem (j + 1))
    (∑' i, (D.rem (j + 2) ((a.term i).normalize ζ)).normAt κ b (s / 2)) ≤
      ENNReal.ofReal jetFlowCarryDecay * (∑' i, (r.term i).normAt κ b s) := by
  intro H s ζ a r
  let Q := (jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).normalize ζ⁻¹
  let L := D.oldLocal H
  let K := (D.kin (j + 1) (KernelChart.z H)).smul (-1)
  have he : a = ((r.insert L).insert K).insert Q := by
    dsimp only [a, KernelChart.oldUnitRootInput]
    rw [if_neg (by omega : j + 1 ≠ 0)]
    rfl
  let F (U : JetKernel D.p) := (D.rem (j + 2) (U.normalize ζ)).normAt κ b (s / 2)
  change (∑' i, F (a.term i)) ≤ _
  rw [he, tsum_insert_apply, tsum_insert_apply, tsum_insert_apply]
  have hQ : F Q = 0 := by
    dsimp only [F, Q]
    rw [taylor_quartic_trim_normalize_zero D hT, JetKernel.zero_normAt]
  have hL : F L = 0 := by
    dsimp only [F, L]
    rw [taylor_oldLocal_trim_normalize_zero D hT, JetKernel.zero_normAt]
  have hK : F K = 0 := by
    dsimp only [F, K]
    rw [taylor_kin_trim_normalize_zero D hT, JetKernel.zero_normAt]
  have hi (i : r.Ix) : (r.term i).IsIrrelevant := D.rem_isIrrelevant _ _
  have hf (i : r.Ix) : F (r.term i) = ((r.term i).normalize ζ).normAt κ b (s / 2) := by
    letI kernel : JetSamplingKernel := D.sampler
    dsimp only [F, KernelChart.rem]
    rw [hT]
    exact congrArg (fun U : JetKernel D.p => U.normAt κ b (s / 2))
      (((hi i).normalize ζ).trim_eq D.shell (j + 2))
  simp only [hQ, hL, hK, zero_add, hf]
  have hz : ‖ζ - 1‖ ≤ 1 / 96 := by
    change ‖1 + (h (j + 1)).2 - 1‖ ≤ _
    simpa only [add_sub_cancel_left] using hζ
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  exact jetKernelTree_carry_sum r.term hi ζ hz κ b s hκ hb hs

/-- Uniform prescribed activity in the actual old-unit incoming family.
Its three local addresses are counted separately, including the
removed kinetic term and the quartic returned to the old units. -/
theorem KernelChart.taylorOldUnitInput_mass_le (D : KernelChart) (hT : D.loc = .taylor)
    (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ) (j : ℕ)
    (κ b ε U : ℝ) (hb : 0 ≤ b) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hU : 0 ≤ U) (hunit : ∀ w a, ‖D.unitJet w a‖ ≤ U)
    (hnu : ∀ w, ‖(h (j + 1)).1.1 w‖ ≤ ε)
    (hslope : ∀ w a, ‖(h (j + 1)).1.2.1 w a‖ ≤ ε)
    (hquartic : ‖(h (j + 1)).1.2.2‖ ≤ ε) (hz : ‖(h (j + 1)).2‖ ≤ ε) :
    let H : Hist (j + 1) := fun i => h i.val
    let s := infraredScale D.shell (j + 1)
    let a := D.oldUnitRootInput H (D.rootFull V h (j + 1))
    let r := (D.rootOut V h j).map (D.rem (j + 1))
    (∑' i, (a.term i).normAt κ b s) ≤
      ENNReal.ofReal (((6 * b ^ 2 + b ^ 4) * (1 + 2 * U) + (b * 2) ^ 4) * ε) +
        (∑' i, (r.term i).normAt κ b s) := by
  intro H s a r
  let ζ := 1 + KernelChart.z H
  let Q := (jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).normalize ζ⁻¹
  let L := D.oldLocal H
  let K := (D.kin (j + 1) (KernelChart.z H)).smul (-1)
  let c := 6 * b ^ 2 + b ^ 4
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have he : a = ((r.insert L).insert K).insert Q := by
    dsimp only [a, KernelChart.oldUnitRootInput]
    rw [if_neg (by omega : j + 1 ≠ 0)]
    rfl
  have hKin : (D.kin (j + 1) (KernelChart.z H)).normAt κ b s ≤ ENNReal.ofReal (c * (ε * U)) := by
    unfold KernelChart.kin KernelChart.embed
    rw [hT]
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
    rw [hT]
    exact JetKernel.localize_normAt_le_of_coefficients_le _ _ _ _ hs _ ε hε hnu hslope
      (by simpa only [norm_zero])
  have hK : K.normAt κ b s ≤ ENNReal.ofReal (c * (ε * U)) := by
    dsimp only [K]
    rw [JetKernel.smul_normAt]
    simpa only [norm_neg, norm_one, ENNReal.ofReal_one, one_mul] using hKin
  have hζ : ‖(ζ⁻¹)⁻¹‖ ≤ 2 := by
    rw [inv_inv]
    change ‖1 + (h (j + 1)).2‖ ≤ 2
    exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hQ : Q.normAt κ b s ≤ ENNReal.ofReal ((b * 2) ^ 4 * ε) := by
    refine (normalize_normAt_le_of_degree_reserve _ ζ⁻¹ hb hs.le (by norm_num) hζ).trans ?_
    exact (jetLocalQuartic_normAt_le _ _ κ (b * 2) s hs).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hquartic (by positivity)))
  rw [he, KernelRoots.insert_mass, KernelRoots.insert_mass, KernelRoots.insert_mass]
  refine (add_le_add hQ (add_le_add hK (add_le_add hL le_rfl))).trans_eq ?_
  rw [← add_assoc, ← add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

end TiltedIsing.Impl.RG.Packet3
