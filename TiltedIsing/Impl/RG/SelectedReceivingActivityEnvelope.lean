-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedOccurrenceEnvelopeSum
import TiltedIsing.Impl.RG.SelectedReceivingWordReserve
import Mathlib.Tactic

/-! # Common raw receiving prices from a reserved activity bound -/

public section

open Filter
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem sum_le_of_reservedActivity
    (δ : ℝ) (hδ : 0 < δ) (U : ℕ → ℝ) (hU : ∀ m, 0 ≤ U m)
    (e : PlaneInputIndex → ℝ≥0∞)
    (hAct : ∀ f m (β : Fin f → SelectedPlaneLeg) (c : Fin m → Fin 3),
      e ⟨f,m,β,c⟩ ≤ ENNReal.ofReal (δ^m) *
        (if m ≤ 2 then ((2 : ℝ≥0∞)⁻¹ ^ f * ENNReal.ofReal (U m)) /
          (Fintype.card ((Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)) : ℝ≥0∞)
        else 0)) :
    (∑' q, e q) ≤ ENNReal.ofReal (2 * ∑ m ∈ Finset.range 3, δ^m * U m) := by
  rw [ENNReal.tsum_sigma']
  simp_rw [ENNReal.tsum_sigma']
  have hSlice (f m : ℕ) :
      (∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
        e ⟨f,m,z⟩) ≤
          if m ≤ 2 then (2 : ℝ≥0∞)⁻¹ ^ f * ENNReal.ofReal (δ^m * U m) else 0 := by
    refine (ENNReal.tsum_le_tsum fun z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3) =>
      hAct f m z.1 z.2).trans_eq ?_
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    by_cases hm : m ≤ 2
    · have hCard : 0 < Fintype.card ((Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)) :=
        Fintype.card_pos_iff.mpr ⟨(fun _ => ((false,false), JetMultiIndex.zero), fun _ => 0)⟩
      rw [ite_eq_left hm, ite_eq_left hm, ENNReal.ofReal_mul (pow_nonneg hδ.le m)]
      rw [← mul_assoc, mul_comm _ (ENNReal.ofReal (δ^m)), mul_assoc,
        mul_comm (Fintype.card _ : ℝ≥0∞), ENNReal.div_mul_cancel (by exact_mod_cast hCard.ne')
          (by finiteness)]
      ac_rfl
    · simp [hm]
  refine (ENNReal.tsum_le_tsum fun f => ENNReal.tsum_le_tsum (hSlice f)).trans_eq ?_
  have hDegree (f : ℕ) :
      (∑' m : ℕ, if m ≤ 2 then (2 : ℝ≥0∞)⁻¹ ^ f * ENNReal.ofReal (δ^m * U m) else 0) =
        (2 : ℝ≥0∞)⁻¹ ^ f * ENNReal.ofReal (∑ m ∈ Finset.range 3, δ^m * U m) := by
    rw [tsum_eq_sum (s := Finset.range 3) (fun m hm => ite_eq_right (by simp at hm; omega)), ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg (pow_nonneg hδ.le m) (hU m)),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun m hm => ite_eq_left (by simp at hm; omega)
  simp_rw [hDegree]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat]

/-- The degree reserve and the count of the ordered labels pay for taking a
period-independent price. Only the zero-source slice must already be small.
The two positive-source slices are paid by shrinking the source disc. -/
theorem commonReceivingEnvelope_of_reservedActivity
    {ι : Type*} {l : Filter ι} (A B : ℝ) (j : ℕ) (hA : 0 < A) (hB : 0 ≤ B)
    (raw : ι → PlaneInputIndex → ℝ≥0∞)
    (U : ℕ → ℝ) (hU : ∀ m, 0 ≤ U m) (hSmall : B * (2 * U 0) < 1)
    (hMass : ∀ᶠ L in l, ∀ f m : ℕ, m ≤ 2 →
      (2 : ℝ≥0∞)^f *
        (Fintype.card ((Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)) : ℝ≥0∞) *
        (∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
          envelopeActivity A 1 j (raw L) ⟨f,m,z⟩) ≤ ENNReal.ofReal (U m)) :
    ∃ δ > 0, ∃ M : PlaneInputIndex → ℝ≥0∞,
      (∀ p, M p ≠ ⊤) ∧ (∑' p, envelopeActivity A δ j M p) < ⊤ ∧
      ENNReal.ofReal B * (∑' p, envelopeActivity A δ j M p) < 1 ∧
      ∀ᶠ L in l, ∀ f m (β : Fin f → SelectedPlaneLeg) (c : Fin m → Fin 3),
        Even f → 0 < f → m ≤ 2 → raw L ⟨f,m,β,c⟩ ≤ M ⟨f,m,β,c⟩ := by
  let radiusBudget (x : ℝ) := ∑ m ∈ Finset.range 3, x^m * U m
  have hc : Continuous (fun x : ℝ => B * (2 * radiusBudget x)) := by
    unfold radiusBudget
    fun_prop
  have h0 : B * (2 * radiusBudget 0) < 1 := by
    simpa [radiusBudget, Finset.sum_range_succ] using hSmall
  have hPositive : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hδB⟩ :=
    (hPositive.and (((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds h0))).exists
  change 0 < δ at hδ
  let p (f m : ℕ) : ℝ≥0∞ :=
    if m ≤ 2 then ((2 : ℝ≥0∞)⁻¹ ^ f * ENNReal.ofReal (U m)) /
      (Fintype.card ((Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)) : ℝ≥0∞)
    else 0
  let engineering := envelopeActivity A 1 j (fun _ => 1)
  let M : PlaneInputIndex → ℝ≥0∞ := fun q =>
    if engineering q = 0 then 0 else p q.1 q.2.1 / engineering q
  have hPrice : ∀ᶠ L in l, ∀ f m (β : Fin f → SelectedPlaneLeg) (c : Fin m → Fin 3),
      envelopeActivity A 1 j (raw L) ⟨f,m,β,c⟩ ≤ p f m := by
    filter_upwards [hMass] with L hL
    have h := (selectedReceivingWord_prices_of_reservedSlices
      (fun _ => envelopeActivity A 1 j (raw L)) (fun _ => 0) (fun m => ENNReal.ofReal (U m))
      (fun _ _ _ _ _ => rfl)
      (fun _ f m β c hm => by simp [envelopeActivity, Nat.not_le.mpr hm])
      (fun f m hm => by simp) (Eventually.of_forall fun _ => hL)).2
    exact eventually_const.mp h
  have hFinite (f m : ℕ) : p f m ≠ ⊤ := by
    classical
    have hCard : 0 < Fintype.card ((Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)) :=
      Fintype.card_pos_iff.mpr ⟨(fun _ => ((false,false), JetMultiIndex.zero), fun _ => 0)⟩
    dsimp only [p]
    split
    · exact ENNReal.div_ne_top (by finiteness) (by exact_mod_cast hCard.ne')
    · exact ENNReal.zero_ne_top
  have hEng (q : PlaneInputIndex) : engineering q ≠ ⊤ := by
    rcases q with ⟨f,m,β,c⟩
    simp only [engineering, envelopeActivity, mul_one]
    split <;> finiteness
  have hpos (f m : ℕ) (β : Fin f → SelectedPlaneLeg) (c : Fin m → Fin 3)
      (hf : Even f ∧ 0 < f ∧ m ≤ 2) : engineering ⟨f,m,β,c⟩ ≠ 0 := by
    simp only [engineering, envelopeActivity, ite_eq_left hf, one_pow, mul_one]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hraw : ∀ᶠ L in l, ∀ f m (β : Fin f → SelectedPlaneLeg) (c : Fin m → Fin 3),
      Even f → 0 < f → m ≤ 2 → raw L ⟨f,m,β,c⟩ ≤ M ⟨f,m,β,c⟩ := by
    filter_upwards [hPrice] with L hL f m β c he hf hm
    let q : PlaneInputIndex := ⟨f,m,β,c⟩
    have hEq : envelopeActivity A 1 j (raw L) q = engineering q * raw L q := by
      have h : Even f ∧ 0 < f ∧ m ≤ 2 := ⟨he,hf,hm⟩
      simp only [q, envelopeActivity, engineering, ite_eq_left h, mul_one]
    have hp := hL f m β c
    change envelopeActivity A 1 j (raw L) q ≤ p f m at hp
    rw [hEq] at hp
    have hn : engineering q ≠ 0 := hpos f m β c ⟨he,hf,hm⟩
    have hMq : M q = p f m / engineering q := ite_eq_right hn
    change raw L q ≤ M q
    rw [hMq]
    exact (ENNReal.le_div_iff_mul_le (.inl hn) (.inl (hEng q))).2
      (by simpa only [mul_comm] using hp)
  have hAct (f m : ℕ) (β : Fin f → SelectedPlaneLeg) (c : Fin m → Fin 3) :
      envelopeActivity A δ j M ⟨f,m,β,c⟩ ≤ ENNReal.ofReal (δ^m) * p f m := by
    let q : PlaneInputIndex := ⟨f,m,β,c⟩
    by_cases h : Even f ∧ 0 < f ∧ m ≤ 2
    · have hn : engineering q ≠ 0 := hpos f m β c h
      have hMq : M q = p f m / engineering q := ite_eq_right hn
      have heq : envelopeActivity A δ j M q =
          ENNReal.ofReal (δ^m) * (engineering q * M q) := by
        simp only [q, envelopeActivity, engineering, ite_eq_left h, one_pow, mul_one,
          ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ δ^m)]
        congr 2
        ring
      rw [show envelopeActivity A δ j M ⟨f,m,β,c⟩ = envelopeActivity A δ j M q from rfl,
        heq, hMq, mul_comm (engineering q), ENNReal.div_mul_cancel hn (hEng q)]
    · simp [envelopeActivity, h]
  have hSum : (∑' q, envelopeActivity A δ j M q) ≤ ENNReal.ofReal (2 * radiusBudget δ) :=
    sum_le_of_reservedActivity δ hδ U hU _ hAct
  refine ⟨δ, hδ, M, ?_, hSum.trans_lt ENNReal.ofReal_lt_top, ?_, hraw⟩
  · intro q
    dsimp only [M]
    split
    · exact ENNReal.zero_ne_top
    · exact ENNReal.div_ne_top (hFinite q.1 q.2.1) (by assumption)
  · refine (mul_le_mul' le_rfl hSum).trans_lt ?_
    rw [← ENNReal.ofReal_mul hB]
    exact ENNReal.ofReal_lt_one.mpr hδB

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
