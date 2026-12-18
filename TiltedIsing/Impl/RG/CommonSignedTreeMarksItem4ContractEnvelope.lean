-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CountedEnvelope

import TiltedIsing.Impl.RG.JetKernelOneStepWickCanonicalIntegration

/-! # Normal contraction envelopes from ordinary child degree profiles -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

/-- The two counted contraction profiles sum on one degree reserve. -/
theorem item4_countedEnvelope_summable_of_degreeEnvelope
    {I : Type} {a τ lam : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hSelf : a + τ ≤ 4 / 5) (hBranch : a + 4 * τ ≤ 1)
    (A : I → ℕ → ℝ) (hA : ∀ i n, 0 ≤ A i n) (hAs : ∀ i, Summable (A i))
    (m : ℝ) (hm : 0 ≤ m) (hsmall : lam * m ≤ 1)
    (hMass : (∑' i, ENNReal.ofReal (∑' n, A i n)) ≤ ENNReal.ofReal m) :
    let wS (i : JetKernelOneStepCanonicalSelfIndex × I) :=
      item4CountedEnvelope i.1.datum (fun _ => A i.2) a τ lam
    let wB (i : (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → I)) :=
      item4CountedEnvelope i.2.1 (fun l => A (i.2.2 l)) a τ lam
    (∀ i, 0 ≤ wS i) ∧ (∀ i, 0 ≤ wB i) ∧ Summable wS ∧ Summable wB ∧
    (∑' i, wS i) ≤ 4 * jetKernelOneStepSelfConstant * τ ^ 2 * m ∧
    (∑' i, wB i) ≤ 2 * lam * m ^ 2 := by
  let L := 4 * jetKernelOneStepSelfConstant * τ ^ 2
  have hL : 0 ≤ L := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    exact mul_nonneg (by linarith) (sq_nonneg _)
  intro wS wB
  have hwS i : 0 ≤ wS i := item4CountedEnvelope_nonneg _ _ (fun _ => hA _) ha hτ hlam
  have hwB i : 0 ≤ wB i := item4CountedEnvelope_nonneg _ _ (fun _ => hA _) ha hτ hlam
  have hS : (∑' i, ENNReal.ofReal (wS i)) ≤ ENNReal.ofReal (L * m) := by
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm, ENNReal.ofReal_mul hL]
    calc
      _ ≤ ∑' i, ENNReal.ofReal L * ENNReal.ofReal (∑' n, A i n) := by
        apply ENNReal.tsum_le_tsum
        intro i
        rw [← ENNReal.ofReal_mul hL]
        exact item4_countedUnaryEnvelope_of_degreeEnvelope (A i) (hA i) (hAs i) ha hτ hlam hSelf
      _ ≤ _ := by rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right hMass _
  have hsS : Summable wS :=
    (ENNReal.summable_toReal (hS.trans_lt ENNReal.ofReal_lt_top).ne).congr
      (fun i => ENNReal.toReal_ofReal (hwS i))
  rw [← ENNReal.ofReal_tsum_of_nonneg hwS hsS] at hS
  obtain ⟨hsB, hB⟩ := item4_branchEnvelope_sum_of_tuple (fun i => ENNReal.ofReal (∑' f, A i f))
    lam m hlam hm hsmall hMass wB hwB (fun k ch => by
      have hprod := ENNReal.ofReal_prod_of_nonneg (s := Finset.univ)
        (f := fun i => ∑' f, A (ch i) f) (fun i _ => tsum_nonneg (hA (ch i)))
      rw [← hprod, ← ENNReal.ofReal_mul (by positivity)]
      simpa only [show k + 2 - 1 = k + 1 by omega] using
        item4_countedBranchEnvelope_of_degreeEnvelope (r := k + 2) (by omega)
          (fun i => A (ch i)) (fun i => hA (ch i)) (fun i => hAs (ch i)) ha hτ hlam hBranch)
  exact ⟨hwS, hwB, hsS, hsB, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL hm)).mp hS, hB⟩

/-- The unary and branching rows on the entire parameter set share one
pair of envelopes. The current-shell normalization is charged on the
retained degree only. -/
theorem item4_contractedEnvelope_of_degreeEnvelope
    {p : Fin 2 → ℝ × ℝ} {I Y : Type} (U : Set Y)
    (K : I → Y → JetKernel p) (g : Y → JetKernelOneStepPairingData p)
    (ζ : Y → ℂ) {κ b s c₁ cΓ a : ℝ}
    (hb : 0 < b) (hs : 0 < s) (hκ : 0 ≤ κ) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
    (ha : 0 ≤ a) (hSelf : a + Real.sqrt cΓ / b ≤ 4 / 5)
    (hBranch : a + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hG : ∀ y ∈ U, Nonempty (JetKernelTreeShellControl (g y)
      (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ))
    (hζ : ∀ y ∈ U, ζ y ≠ 0 ∧ 1 / Real.sqrt (2 * ‖ζ y‖) ≤ a)
    (A : I → ℕ → ℝ) (hA : ∀ i n, 0 ≤ A i n) (hAs : ∀ i, Summable (A i))
    (m : ℝ) (hm : 0 ≤ m) (hsmall : (c₁ / cΓ) * m ≤ 1)
    (hMass : (∑' i, ENNReal.ofReal (∑' n, A i n)) ≤ ENNReal.ofReal m)
    (hK : ∀ y ∈ U, ∀ i n, item4JoinedDegreeMass (K i y) κ b s n ≤ ENNReal.ofReal (A i n)) :
    ∃ (wS : JetKernelOneStepCanonicalSelfIndex × I → ℝ)
      (wB : ((k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → I)) → ℝ),
      (∀ i, 0 ≤ wS i) ∧ (∀ i, 0 ≤ wB i) ∧ Summable wS ∧ Summable wB ∧
      (∑' i, wS i) ≤ 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2 * m ∧
      (∑' i, wB i) ≤ 2 * (c₁ / cΓ) * m ^ 2 ∧
      (∀ y ∈ U, ∀ i,
        (wickJoinedReweight ((JetKernel.oneStepCanonicalSelf (g y) i.1 (K i.2 y)).normalize (ζ y))
          κ s).pretrimNorm κ b s ≤ ENNReal.ofReal (wS i)) ∧
      ∀ y ∈ U, ∀ i,
        (wickJoinedReweight (((JetKernel.oneStepColorContraction (g y) (i.1 + 2) i.2.1
          (fun l => K (i.2.2 l) y)).smul ((i.1 + 2).factorial : ℂ)⁻¹).normalize (ζ y))
          κ s).pretrimNorm κ b s ≤ ENNReal.ofReal (wB i) := by
  let wS (i : JetKernelOneStepCanonicalSelfIndex × I) :=
    item4CountedEnvelope i.1.datum (fun _ => A i.2) a (Real.sqrt cΓ / b) (c₁ / cΓ)
  let wB (i : (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → I)) :=
    item4CountedEnvelope i.2.1 (fun l => A (i.2.2 l)) a (Real.sqrt cΓ / b) (c₁ / cΓ)
  obtain ⟨hwS, hwB, hsS, hsB, hS, hB⟩ :=
    item4_countedEnvelope_summable_of_degreeEnvelope ha (by positivity) (div_nonneg hc₁ hcΓ.le)
      hSelf hBranch A hA hAs m hm hsmall hMass
  refine ⟨wS, wB, hwS, hwB, hsS, hsB, hS, hB, ?_, ?_⟩
  · intro y hy i
    have h := item4_pretrim_le_countedEnvelope_of_degreeEnvelope i.1.datum (hG y hy).some
      hb hκ (ζ y) (hζ y hy).1 (fun _ => K i.2 y) (fun _ => A i.2)
      (fun _ => hA i.2) (fun _ => hAs i.2) (fun _ => hK y hy i.2) a (hζ y hy).2
    simpa only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, JetKernel.oneStep_smul_one,
      JetKernel.oneStepCanonicalSelf, wS] using h
  · intro y hy i
    exact item4_pretrim_le_countedEnvelope_of_degreeEnvelope i.2.1 (hG y hy).some hb hκ
      (ζ y) (hζ y hy).1 (fun l => K (i.2.2 l) y) (fun l => A (i.2.2 l))
      (fun l => hA (i.2.2 l)) (fun l => hAs (i.2.2 l))
      (fun l => hK y hy (i.2.2 l)) a (hζ y hy).2

end TiltedIsing.Impl.RG.Packet3
