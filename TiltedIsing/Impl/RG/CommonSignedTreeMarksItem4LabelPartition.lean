-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SineColorEnvelope

/-! # Complete-label profiles for the individually marked Wick rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

private noncomputable def item4_labelHistogram {A : Type} [Fintype A]
    {n : ℕ} (a : Fin n → A) : A → Fin (n + 1) :=
  fun c => ⟨(Finset.univ.filter (fun i => a i = c)).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (by simp))⟩

private theorem item4_labelHistogram_permute {A : Type} [Fintype A] {n : ℕ}
    {a b : Fin n → A} (h : item4_labelHistogram a = item4_labelHistogram b) :
    ∃ π : Equiv.Perm (Fin n), b ∘ π = a := by
  have he (c : A) : Fintype.card {i // a i = c} = Fintype.card {i // b i = c} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact congrArg Fin.val (congrFun h c)
  let e (c : A) : {i // a i = c} ≃ {i // b i = c} := Fintype.equivOfCardEq (he c)
  let π := (Equiv.sigmaFiberEquiv a).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv b))
  refine ⟨π, funext fun i => ?_⟩
  exact (e (a i) ⟨i, rfl⟩).property

private noncomputable def item4_completeLabelFiber {n : ℕ}
    (c : Fin n → Bool) (h : JetLeg → Fin (n + 1)) : Finset (Fin n → JetLeg) :=
  Finset.univ.filter fun a => jetKernelOneStepWordColorMask c a ∧ item4_labelHistogram a = h

/-- Each complete label in a fixed colour mask is paid by the reciprocal
size of its fibre of equal label counts. The total cost is at most the
number of histograms, polynomial in the number of child fields. -/
noncomputable def item4CompleteLabelProfile {n : ℕ} (c : Fin n → Bool)
    (a : Fin n → JetLeg) : ENNReal :=
  if jetKernelOneStepWordColorMask c a then
    ((item4_completeLabelFiber c (item4_labelHistogram a)).card : ENNReal)⁻¹ else 0

theorem item4CompleteLabelProfile_sum_le {n : ℕ} (c : Fin n → Bool) :
    (∑ a : Fin n → JetLeg, item4CompleteLabelProfile c a) ≤
      (n + 1 : ENNReal) ^ Fintype.card JetLeg := by
  let f (h : JetLeg → Fin (n + 1)) := item4_completeLabelFiber c h
  have hsum (a : Fin n → JetLeg) :
      item4CompleteLabelProfile c a = ∑ h : JetLeg → Fin (n + 1),
        if a ∈ f h then ((f h).card : ENNReal)⁻¹ else 0 := by
    rw [Finset.sum_eq_single (item4_labelHistogram a)]
    · simp only [item4CompleteLabelProfile, f, item4_completeLabelFiber, Finset.mem_filter,
        Finset.mem_univ, true_and, and_true]
    · intro h _ hh
      simp only [f, item4_completeLabelFiber, Finset.mem_filter, Finset.mem_univ, true_and, ne_comm.mp hh, and_false, ite_false]
    · simp
  simp_rw [hsum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _h : JetLeg → Fin (n + 1), (1 : ENNReal) := by
      apply Finset.sum_le_sum
      intro h _
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact ENNReal.inv_mul_le_one _
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_succ]

/-- A complete label in a fixed colour mask inherits the common masked
degree budget. The orbit estimate holds for every antisymmetric child,
so the same profile works on the full endpoint ball. -/
theorem item4_sectorNorm_le_completeLabelProfile {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ s : ℝ) (n : ℕ) (c : Fin (n + 2) → Bool)
    (a : Fin (n + 2) → JetLeg) (ha : jetKernelOneStepWordColorMask c a) :
    (((n + 2).factorial : ℕ) : ENNReal)⁻¹ * K.sectorNorm κ s (n + 1) a ≤
      item4CompleteLabelProfile c a *
        K.maskedDegreeNorm κ s n (jetKernelOneStepWordColorMask c) := by
  let f := item4_completeLabelFiber c (item4_labelHistogram a)
  have hf (b : Fin (n + 2) → JetLeg) (hb : b ∈ f) :
      K.sectorNorm κ s (n + 1) b = K.sectorNorm κ s (n + 1) a := by
    have h := (Finset.mem_filter.mp hb).2.2
    obtain ⟨π, hπ⟩ := item4_labelHistogram_permute h
    rw [← hπ, item4_sectorNorm_comp]
  have hne : f.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, rfl⟩⟩
  have hcard : (f.card : ENNReal) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hne).ne'
  have hle :
      (f.card : ENNReal) * K.sectorNorm κ s (n + 1) a ≤
        ∑ b : Fin (n + 2) → JetLeg, if jetKernelOneStepWordColorMask c b then
          K.sectorNorm κ s (n + 1) b else 0 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ f)
      (fun _ _ _ => bot_le))
    apply Finset.sum_le_sum
    intro b hb
    rw [hf b hb, ite_eq_left (Finset.mem_filter.mp hb).2.1]
  unfold item4CompleteLabelProfile JetKernel.maskedDegreeNorm
  rw [ite_eq_left ha, tsum_fintype, mul_left_comm]
  calc
    _ = (((n + 2).factorial : ℕ) : ENNReal)⁻¹ *
        ((f.card : ENNReal)⁻¹ * ((f.card : ENNReal) * K.sectorNorm κ s (n + 1) a)) := by
      rw [← mul_assoc (f.card : ENNReal)⁻¹, ENNReal.inv_mul_cancel hcard (by simp), one_mul]
    _ ≤ _ := by
      change _ ≤ (((n + 2).factorial : ℕ) : ENNReal)⁻¹ *
        ((f.card : ENNReal)⁻¹ * ∑ b, if jetKernelOneStepWordColorMask c b then
          K.sectorNorm κ s (n + 1) b else 0)
      gcongr

/-- A plain child at one complete marked Wick label inherits its
degree envelope with both the colour and complete-label profiles. -/
theorem item4_markedOrdinaryLabelMass_le_of_degreeEnvelope {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ b s : ℝ) (_hb : 0 < b) (hs : 0 < s) (n : ℕ)
    (c : Fin (n + 2) → Bool) (a : Fin (n + 2) → JetLeg)
    (m : ℝ) (hm : 0 ≤ m) (hK : item4JoinedDegreeMass K κ b s n ≤ ENNReal.ofReal m) :
    (if jetKernelOneStepWordColorMask c a then
      sineBranchDegreeWeight b s (n + 2) * wickChildLabelBudget K κ s a else 0) ≤
        (item4CompleteLabelProfile c a).toReal * (item4ColorProfile n c * m) := by
  by_cases ha : jetKernelOneStepWordColorMask c a
  · rw [ite_eq_left ha]
    let L := wickJoinedReweight K κ s
    let E := b ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)
    have hE : 0 ≤ E := by dsimp only [E]; positivity
    have hq (z : Fin (n + 2) → Bool) :
        (item4_exists_colorPartition n).choose z ≤ 1 :=
      (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ z)).trans
        (item4_exists_colorPartition n).choose_spec.1
    have hprof : item4CompleteLabelProfile c a < ⊤ :=
      (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ a)).trans_lt
        ((item4CompleteLabelProfile_sum_le c).trans_lt (by simp))
    have h := mul_le_mul_right (item4_sectorNorm_le_completeLabelProfile L κ s n c a ha) (ENNReal.ofReal E)
    have hR : ENNReal.ofReal E *
        (item4CompleteLabelProfile c a *
          L.maskedDegreeNorm κ s n (jetKernelOneStepWordColorMask c)) ≤
        item4CompleteLabelProfile c a * ((item4_exists_colorPartition n).choose c * ENNReal.ofReal m) := by
      rw [(item4_exists_colorPartition n).choose_spec.2, mul_left_comm, mul_left_comm (ENNReal.ofReal E)]
      gcongr
      exact hK
    have hf : item4CompleteLabelProfile c a *
        ((item4_exists_colorPartition n).choose c * ENNReal.ofReal m) ≠ ⊤ :=
      ENNReal.mul_ne_top hprof.ne
        (ENNReal.mul_ne_top ((hq c).trans_lt ENNReal.one_lt_top).ne ENNReal.ofReal_ne_top)
    have ht := ENNReal.toReal_mono hf (h.trans hR)
    simp only [sineBranchDegreeWeight, wickChildLabelBudget, item4_childLabelSlice_eq_sector K κ s hs.le,
      Nat.cast_add, Nat.cast_ofNat]
    change E / ((n + 2).factorial : ℝ) * (L.sectorNorm κ s (n + 1) a).toReal ≤ _
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hE, ENNReal.toReal_ofReal hm,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, item4ColorProfile, div_eq_mul_inv, mul_assoc] using ht
  · simp only [ite_eq_right ha, item4CompleteLabelProfile, ENNReal.toReal_zero, zero_mul, le_refl]

end TiltedIsing.Impl.RG.Packet3
