-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioQuarticChargeGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredWords
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuarticGerm
import TiltedIsing.Impl.Reference.GMT17PrintedJets
import TiltedIsing.Impl.Reference.GMT17NativeChartReadouts
import TiltedIsing.Impl.RG.JetKernelSymbolPermutation
import Mathlib.Tactic

/-! # The printed quartic on the full rotated charge sum -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG Filter

private noncomputable def quarticChargeWeight (α : Fin 4 → Fin 4) : ℂ :=
  ∏ i, chartMajoranaEntry (α i) i

private theorem quarticCharge_reciprocal (α : Fin 4 → Fin 4)
    (hα : quarticChargeWeight α ≠ 0) :
    InfraredReciprocalMomentum (jetWordMomentum chartCellFermi (fun i => (α i, JetMultiIndex.zero))) := by
  have h (i : Fin 4) : (infraredLabelFlavor (α i)).val = i.val % 2 := by
    by_contra hn
    apply hα
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hn)
  have hzero (a : Fin 4) (ha : (infraredLabelFlavor a).val = 0) :
      infraredSignedMomentum a (chartCellFermi (infraredLabelFlavor a)) = 0 := by
    have ha' : infraredLabelFlavor a = 0 := Fin.ext ha
    rw [ha']
    simp [chartCellFermi, infraredSignedMomentum]
  have hone (a : Fin 4) (ha : (infraredLabelFlavor a).val = 1) : a = 2 ∨ a = 3 := by
    simp only [infraredLabelFlavor] at ha
    have ha' := a.isLt
    have he : a.val = 2 ∨ a.val = 3 := by omega
    exact he.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  have h₀ := hzero (α 0) (h 0)
  have h₂ := hzero (α 2) (h 2)
  obtain h₁ | h₁ := hone (α 1) (h 1) <;> obtain h₃ | h₃ := hone (α 3) (h 3) <;>
    rw [jetWordMomentum, Fin.sum_univ_four, h₀, h₂, h₁, h₃]
  · refine ⟨1, 1, ?_⟩
    norm_num [chartCellFermi, infraredLabelFlavor, infraredSignedMomentum, Prod.mk_add_mk]
    ring
  · refine ⟨0, 0, ?_⟩
    norm_num [chartCellFermi, infraredLabelFlavor, infraredSignedMomentum, Prod.mk_add_mk]
  · refine ⟨0, 0, ?_⟩
    norm_num [chartCellFermi, infraredLabelFlavor, infraredSignedMomentum, Prod.mk_add_mk]
  · refine ⟨-1, -1, ?_⟩
    norm_num [chartCellFermi, infraredLabelFlavor, infraredSignedMomentum, Prod.mk_add_mk]
    ring

private theorem quarticCharge_weighted_symbol_zero (K : JetKernel chartCellFermi) :
    (∑ α : Fin 4 → Fin 4, quarticChargeWeight α * K.symbol 3 α 0) = 4 * K.symbol 3 id 0 := by
  classical
  let e : Equiv.Perm (Fin 4) ≃ {α : Fin 4 → Fin 4 // Function.Injective α} :=
    { toFun := fun σ => ⟨σ, σ.injective⟩
      invFun := fun α => Equiv.ofBijective α.val α.property.bijective_of_finite
      left_inv := fun σ => Equiv.ext fun _ => rfl
      right_inv := fun α => Subtype.ext rfl }
  let W (α : Fin 4 → Fin 4) := quarticChargeWeight α * K.symbol 3 α 0
  have hrep (α : Fin 4 → Fin 4) (hα : ¬ Function.Injective α) : W α = 0 := by
    by_cases hw : quarticChargeWeight α = 0
    · simp [W, hw]
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hα
    have hrec := quarticCharge_reciprocal α hw
    have hz := K.symbol_eq_zero_of_repeated 3 α 0
      (by simpa [jetQuasiMomentum] using hrec) i j hne hij rfl
    simp [W, hz]
  have hsum : (∑ α, W α) = ∑ α : {α : Fin 4 → Fin 4 // Function.Injective α}, W α := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Function.Injective W]
    have hz : (∑ α ∈ Finset.univ.filter (fun α => ¬ Function.Injective α), W α) = 0 :=
      Finset.sum_eq_zero fun α hα => hrep α (Finset.mem_filter.mp hα).2
    rw [hz, add_zero]
    exact Finset.sum_subtype _ (by simp) _
  have hzero : InfraredReciprocalMomentum
      (jetWordMomentum chartCellFermi (fun i : Fin 4 => (id i, JetMultiIndex.zero)) + jetQuasiMomentum id 0) := by
    rw [show jetWordMomentum chartCellFermi (fun i : Fin 4 => (id i, JetMultiIndex.zero)) = 0 from
      quarticWord_cellMomentum]
    refine ⟨0, 0, ?_⟩
    simp [jetQuasiMomentum]
    rfl
  change (∑ α, W α) = _
  rw [hsum, ← e.sum_comp]
  have hperm (σ : Equiv.Perm (Fin 4)) :
      W (e σ).val = ((Equiv.Perm.sign σ : ℂ) * ∏ i, chartMajoranaEntry (σ i) i) * K.symbol 3 id 0 := by
    have h := K.symbol_permute 3 id 0 hzero σ
    change K.symbol 3 σ 0 = _ at h
    simp only [W, show (e σ).val = ⇑σ from rfl, h, quarticChargeWeight]
    ring
  change (∑ σ : Equiv.Perm (Fin 4), W (e σ).val) = _
  simp only [hperm, ← Finset.sum_mul]
  let M := Matrix.of fun α γ : Fin 4 => chartMajoranaEntry α γ
  change (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * ∏ i, M (σ i) i) *
    K.symbol 3 id 0 = _
  rw [← Matrix.det_apply', show M.det = 4 from chartMajoranaEntry_det]

/-- Recover the raw quartic of the printed action from the complete charge
pairing. The determinant of the basis change accounts for all four-leg
colors together, and the cell anchors contribute the factor one half. -/
theorem printedQuartic_eq_cellReadout_of_chargeForm (D : InfraredShellData) {a : ℝ} {j : ℕ}
    {s : ShellHistory j} {V : Action (j + 1)} (hV : Functional.Step a j s V)
    (K : JetKernel chartCellFermi) {κ b t : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) (ht : 0 < t) (hK : K.FiniteAt κ b t)
    (hform : ∀ q : Probe (j + 1) 4, K.lowForm 2 (preparedParentCellProbe D q) =
      printedPreparedFibreFactor 4 * ∑ γ : Fin 4 → Fin 4, V 1 (preparedParentChargeProbe q γ))
    {ell z : ℝ} (hjets : Jets (j + 1) V ell z) :
    (K.localReadout t).quartic / 2 = (ell : ℂ) / 4 := by
  classical
  obtain ⟨F₀, _, hF₀, _, hEll, _⟩ := hjets
  let I := Fin 4 → Fin 4
  have heach (α : I) : ∃ F : (Fin 4 → Momentum) → ℂ, Continuous F ∧
      (∀ q : Probe (j + 1) 4, q.color = id →
        quarticChargeWeight α * K.lowForm 2 (preparedParentCellProbe D (printedInverseChargeProbe q α)) =
          torusPairing q F) ∧
      F 0 = quarticChargeWeight α * ((printedPreparedFibreFactor 4 / 2) * K.symbol 3 α 0) := by
    by_cases hw : quarticChargeWeight α = 0
    · exact ⟨0, continuous_const, by simp [hw, torusPairing], by simp [hw]⟩
    obtain ⟨F, hF, hq, h0⟩ := printedQuarticChargeGerm D (j := j + 1) (Nat.succ_le_succ (Nat.zero_le j)) K α
      (quarticCharge_reciprocal α hw) (fun m => hK.pinned_summable hκ hb ht 2 (fun i => (α i, m i)))
    refine ⟨fun k => quarticChargeWeight α * F k, hF.const_mul _, ?_, by simp only [h0]⟩
    intro q hc
    rw [hq q hc, torusPairing_const_mul]
  choose F hF hq h0 using heach
  let G (k : Fin 4 → Momentum) := (printedPreparedFibreFactor 4)⁻¹ * ∑ α, F α k
  have hG : HasConservingGerm (V 1) id (G ∘ conservingMomenta) := by
    apply hasConservingGerm_torusPairing_of_color (n := 3) sum_fermiPoint_quartic
      ((continuous_finsetSum _ (fun α _ => hF α)).const_mul _)
    intro q hc
    have htest := printedInverseChargeProbe_of_step hV 1 q
    have htest' : (∑ α : I, quarticChargeWeight α *
        ∑ γ : I, V 1 (preparedParentChargeProbe (printedInverseChargeProbe q α) γ)) = V 1 q := by
      simpa only [hc, quarticChargeWeight, id_eq] using htest
    have hs : (∑ α : I, torusPairing q (F α)) = printedPreparedFibreFactor 4 * V 1 q := by
      calc
        _ = ∑ α : I, printedPreparedFibreFactor 4 * (quarticChargeWeight α *
            ∑ γ : I, V 1 (preparedParentChargeProbe (printedInverseChargeProbe q α) γ)) := by
          apply Finset.sum_congr rfl
          intro α _
          rw [← hq α q hc, hform, mul_left_comm]
        _ = _ := by rw [← Finset.mul_sum, htest']
    change V 1 q = torusPairing q G
    unfold G
    rw [torusPairing_const_mul, torusPairing_finset_sum q Finset.univ F (fun α _ => hF α), hs]
    rw [← mul_assoc, inv_mul_cancel₀ (by norm_num [printedPreparedFibreFactor_four]), one_mul]
  have hread := (hF₀.eventuallyEq hG).eq_of_nhds
  rw [hEll, Function.comp_apply, conservingMomenta_zero] at hread
  have hg : G 0 = 2 * K.symbol 3 id 0 := by
    unfold G
    have hs : (∑ α, F α 0) =
        (printedPreparedFibreFactor 4 / 2) * (∑ α, quarticChargeWeight α * K.symbol 3 α 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => (h0 α).trans (mul_left_comm _ _ _)
    rw [hs, quarticCharge_weighted_symbol_zero]
    norm_num [printedPreparedFibreFactor_four]
    ring
  rw [hg] at hread
  change K.symbol 3 id 0 / 2 = _
  linear_combination -(1 / 4 : ℂ) * hread

end TiltedIsing.Impl.Reference.GMT17Printed
