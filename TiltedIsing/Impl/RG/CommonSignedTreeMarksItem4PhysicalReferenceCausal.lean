-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalReferenceReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkHistory
import all TiltedIsing.Impl.RG.CommonSignedTreeKernelReferencePrefix
import TiltedIsing.Impl.RG.CriticalFlowReferenceCausalMemory
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic

/-! # Causal substitution of the physical reference ratios -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric Weak51
open scoped Set.Notation

/-- The scalar recurrence with initial ratio zero and the packet's actual
reference update. Its sole independent history input is the quartic sequence. -/
@[expose] noncomputable def item4PhysicalCausalRatios (A : AdaptedInfraredCutoffData)
    (q : ℕ → ℂ) : ℕ → ℂ :=
  criticalComplexScalarHistory (physicalNativeShellChart A) q

/-- Causal scalar substitution on the independent quartic ball. At every
depth the ratio derivative applies the prescribed reference derivative to
the quartic direction and the derivatives of the strictly earlier ratios.
The same ball pays the squared activity bound, both coordinate marks and
the strict geometric feedback margin. -/
theorem physicalItem4_causalReferenceRatios_on_member (support : ℝ) (hsupport : 0 < support) :
    ∃ S e₀ η K Cq Cz : ℝ, 0 < S ∧ 0 < e₀ ∧ 0 < η ∧ 0 < K ∧ 0 < Cq ∧ 0 < Cz ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b) (e : ℝ),
          0 < e → e ≤ e₀ →
          let A := movingNativeChart (P.O i y)
          let m := (2 : ℝ) ^ (-(3 / 4 : ℝ))
          (Cz * e ^ 2) * (1 - jetFlowDecay / m)⁻¹ / m < 1 / 2 ∧
          ∀ J : ℕ,
            let Z (q : Fin (J + 1) → ℂ) := item4PhysicalCausalRatios A (physicalT2ExtendPrefix q)
            ∀ q ∈ ball (0 : Fin (J + 1) → ℂ) (4 * e),
              (∀ n, ‖Z q n‖ ≤ K * e^2 ∧ ‖Z q n‖ < η) ∧
              ∀ n : ℕ,
                let f (u : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ)) :=
                  physicalT2ReferenceScalar A n u.1 u.2
                let u : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) :=
                  (fun k => physicalT2ExtendPrefix q k, fun k => Z q k)
                HasFDerivAt (fun q' => Z q' (n + 1)) (fderiv ℂ (fun q' => Z q' (n + 1)) q) q ∧
                (∀ v : Fin (J + 1) → ℂ,
                  fderiv ℂ (fun q' => Z q' (n + 1)) q v =
                    fderiv ℂ f u (fun k => physicalT2ExtendPrefix v k,
                      fun k => fderiv ℂ (fun q' => Z q' k.val) q v)) ∧
                (∀ k : Fin (n + 1),
                  ‖fderiv ℂ f u (Pi.single k 1, 0)‖ ≤ Cq * e * jetFlowDecay ^ (n - k.val) ∧
                  ‖fderiv ℂ f u (0, Pi.single k 1)‖ ≤ Cz * e^2 * jetFlowDecay ^ (n - k.val)) := by
  obtain ⟨S, e₁, η, K, Cq, Cz, hS, he₁, hη, hK, hCq, hCz, hMarks⟩ :=
    physicalItem4_referenceMarks_on_member support hsupport
  obtain ⟨e₂, he₂, hFeedback⟩ := physicalItem4_referenceFeedbackReserve Cz hCz
  let e₀ := min e₁ (min e₂ (min 1 (η / (2 * K))))
  refine ⟨S, e₀, η, K, Cq, Cz, hS, lt_min he₁ (lt_min he₂ (lt_min one_pos (by positivity))),
    hη, hK, hCq, hCz, ?_⟩
  intro W s b P hS' i y e he he₀ A m
  refine ⟨hFeedback e he (he₀.trans ((min_le_right _ _).trans (min_le_left _ _))), ?_⟩
  intro J Z q hq
  let E := Fin (J + 1) → ℂ
  have hFour : 0 < 4 * e := by positivity
  have hSmall : K * e^2 < η := by
    have he' := he₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hle := (le_div_iff₀ (show 0 < 2 * K by positivity)).mp (he'.trans (min_le_right _ _))
    have hsq : e^2 ≤ e := by
      nlinarith [mul_nonneg he.le (sub_nonneg.mpr (he'.trans (min_le_left _ _)))]
    nlinarith only [mul_le_mul_of_nonneg_left hsq hK.le, hle, hη]
  have hqBound (k : ℕ) : ‖physicalT2ExtendPrefix q k‖ < 4 * e := by
    by_cases hk : k ≤ J
    · simp only [physicalT2ExtendPrefix, dite_eq_left hk]
      exact (norm_le_pi_norm q ⟨k, Nat.lt_succ_of_le hk⟩).trans_lt (mem_ball_zero_iff.mp hq)
    · simpa only [physicalT2ExtendPrefix, dite_eq_right hk, norm_zero] using hFour
  let U (n : ℕ) (q' : E) : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) :=
    (fun k => physicalT2ExtendPrefix q' k, fun k => Z q' k)
  have hStep (n : ℕ) (q' : E) :
      Z q' (n + 1) = physicalT2ReferenceScalar A n (U n q').1 (U n q').2 := by
    rw [physicalItem4_referenceScalar_eq_prefix]
    exact criticalComplexScalarHistory_succ_eq_prefix (physicalNativeShellChart A)
      (physicalT2ExtendPrefix q') n
  have hAt (n : ℕ) := hMarks W s b P hS' i y e he (he₀.trans (min_le_left _ _)) n
  have hDom (n : ℕ) (h : ∀ k < n + 1, ‖Z q k‖ < η) :
      U n q ∈ ball 0 (4 * e) ×ˢ ball 0 η :=
    ⟨mem_ball_zero_iff.mpr ((pi_norm_lt_iff hFour).mpr fun k => hqBound k),
      mem_ball_zero_iff.mpr ((pi_norm_lt_iff hη).mpr fun k => h k k.isLt)⟩
  have hMagnitude (n : ℕ) : ‖Z q n‖ ≤ K * e^2 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        change ‖item4PhysicalCausalRatios A (physicalT2ExtendPrefix q) 0‖ ≤ _
        rw [item4PhysicalCausalRatios, criticalComplexScalarHistory, norm_zero]
        positivity
      | succ n =>
        rw [hStep]
        exact ((hAt n).2 (U n q) (hDom n fun k hk => (ih k hk).trans_lt hSmall)).1
  have hAdmitted (n : ℕ) : U n q ∈ ball 0 (4 * e) ×ˢ ball 0 η :=
    hDom n fun k _ => (hMagnitude k).trans_lt hSmall
  have hPrefix (k : ℕ) (v : E) :
      ∃ L : E →L[ℂ] ℂ, HasFDerivAt (fun q' => physicalT2ExtendPrefix q' k) L q ∧
        L v = physicalT2ExtendPrefix v k := by
    by_cases hk : k ≤ J
    · let j : Fin (J + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
      let L : E →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (J + 1) => ℂ) j
      have hEval (w : E) : L w = physicalT2ExtendPrefix w k := by
        rw [physicalT2ExtendPrefix, dite_eq_left hk]
        exact ContinuousLinearMap.proj_apply (R := ℂ) (φ := fun _ : Fin (J + 1) => ℂ) j w
      refine ⟨L, ?_, hEval v⟩
      have heq : (fun q' : E => physicalT2ExtendPrefix q' k) = ⇑L := funext fun w => (hEval w).symm
      rw [heq]
      exact L.hasFDerivAt
    · exact ⟨0, by simpa only [physicalT2ExtendPrefix, dite_eq_right hk] using
        (hasFDerivAt_const (0 : ℂ) q), by simp only [physicalT2ExtendPrefix, dite_eq_right hk,
          zero_apply]⟩
  have hQ (k : ℕ) : DifferentiableAt ℂ (fun q' => physicalT2ExtendPrefix q' k) q :=
    (hPrefix k 0).choose_spec.1.differentiableAt
  have hDQ (k : ℕ) (v : E) :
      fderiv ℂ (fun q' => physicalT2ExtendPrefix q' k) q v = physicalT2ExtendPrefix v k := by
    obtain ⟨L, hL, hLv⟩ := hPrefix k v
    rwa [hL.fderiv]
  have hZ (n : ℕ) : DifferentiableAt ℂ (fun q' => Z q' n) q := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        simpa only [Z, item4PhysicalCausalRatios, criticalComplexScalarHistory] using
          (differentiableAt_const (c := (0 : ℂ)) : DifferentiableAt ℂ (fun _ : E => (0 : ℂ)) q)
      | succ n =>
        have hU : DifferentiableAt ℂ (U n) q :=
          (differentiableAt_pi.mpr fun k : Fin (n + 1) => hQ k).prodMk
            (differentiableAt_pi.mpr fun k : Fin (n + 1) => ih k k.isLt)
        simpa only [hStep, Function.comp_def] using
          (((hAt n).1 (U n q) (hAdmitted n)).differentiableAt.comp q hU)
  refine ⟨fun n => ⟨hMagnitude n, (hMagnitude n).trans_lt hSmall⟩, ?_⟩
  intro n f u
  have hP := (hasFDerivAt_pi.mpr fun k : Fin (n + 1) => (hQ k).hasFDerivAt).prodMk
    (hasFDerivAt_pi.mpr fun k : Fin (n + 1) => (hZ k).hasFDerivAt)
  have hF : HasFDerivAt f (fderiv ℂ f u) u :=
    ((hAt n).1 (U n q) (hAdmitted n)).differentiableAt.hasFDerivAt
  have h := hF.comp q hP
  have hEq : f ∘ U n = fun q' => Z q' (n + 1) := funext fun q' => (hStep n q').symm
  rw [hEq] at h
  refine ⟨(hZ (n + 1)).hasFDerivAt, ?_, ((hAt n).2 u (hAdmitted n)).2.2⟩
  intro v
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_pi', hDQ]

/-- The reference scalar recurrence on the generated quartic schedule
recovers the generated incoming ratio at every shell. -/
theorem physicalItem4_causalRatios_eq_generated (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) :
    let u := PhysicalT2BulkHistory.state A V
    let q (n : ℕ) := ((u n).1 (Fin.last n)).1.2.2
    ∀ n, item4PhysicalCausalRatios A q n = KernelChart.z (u n).1 := by
  intro u q n
  let D := physicalKernelChart A false
  let v₀ := jetFlowLocalEncode (V.localReadout (infraredScale D.shell 0))
  have hPrefix (j : ℕ) (k : Fin (j + 1)) :
      (u j).1 k = (u k.val).1 (Fin.last k.val) := by
    simpa only [KernelChart.referenceHistory, u, PhysicalT2BulkHistory.state, D, v₀] using
      D.referenceGenerated_prefix_eq (physicalT2ReferenceScalar A) V v₀ j k
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [item4PhysicalCausalRatios, criticalComplexScalarHistory]
      rfl
    | succ n =>
      have hq : (fun k : Fin (n + 1) => q k.val) = quarticPrefix (u n).1 := by
        funext k
        exact (congrArg (fun a : JetFlowLocalVector × ℂ => a.1.2.2) (hPrefix n k)).symm
      have hz : (fun k : Fin (n + 1) => item4PhysicalCausalRatios A q k.val) =
          ratioPrefix (u n).1 := by
        funext k
        exact (ih k.val k.isLt).trans (congrArg Prod.snd (hPrefix n k)).symm
      calc
        _ = physicalT2ReferenceScalar A n
            (fun k : Fin (n + 1) => q k.val)
            (fun k : Fin (n + 1) => item4PhysicalCausalRatios A q k.val) := by
          rw [physicalItem4_referenceScalar_eq_prefix]
          exact criticalComplexScalarHistory_succ_eq_prefix (physicalNativeShellChart A) q n
        _ = _ := by
          rw [hq, hz]
          exact (D.referenceAdvance_ratio (physicalT2ReferenceScalar A) (u n)).symm

/-- The causal response to a single quartic coordinate loses only the
difference between the (7/8) and (3/4) memory rates. The scalar feedback
retains both quartic activities and starts one shell after the mark. -/
theorem physicalItem4_causalReferenceQuarticMark_on_member (support : ℝ) (hsupport : 0 < support) :
    ∃ S e₀ Cq : ℝ, 0 < S ∧ 0 < e₀ ∧ 0 < Cq ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b) (e : ℝ),
          0 < e → e ≤ e₀ →
          let A := movingNativeChart (P.O i y)
          ∀ J : ℕ,
            let Z (q : Fin (J + 1) → ℂ) := item4PhysicalCausalRatios A (physicalT2ExtendPrefix q)
            ∀ q ∈ ball (0 : Fin (J + 1) → ℂ) (4 * e), ∀ k : Fin (J + 1),
              ‖fderiv ℂ (fun q' => Z q' (J + 1)) q (Pi.single k 1)‖ ≤
                2 * Cq * e * memory (3 / 4) J k.val := by
  obtain ⟨S, e₀, _, _, Cq, Cz, hS, he₀, _, _, hCq, hCz, h⟩ :=
    physicalItem4_causalReferenceRatios_on_member support hsupport
  refine ⟨S, e₀, Cq, hS, he₀, hCq, ?_⟩
  intro W s b P hS' i y e he he' A J Z q hq k
  let a := jetFlowDecay
  let m := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  have ha : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  have hm : 0 < m := Real.rpow_pos_of_pos (by norm_num) _
  have ham : a < m := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  obtain ⟨hFeedback, hAt⟩ := h W s b P hS' i y e he he'
  have hSmall : (Cz * e ^ 2) * (1 - a / m)⁻¹ ≤ m / 2 := by
    have h' := (div_lt_iff₀ hm).mp hFeedback
    linarith only [h']
  have hDer := (hAt J q hq).2
  let v : Fin (J + 1) → ℂ := Pi.single k 1
  let d (n : ℕ) := fderiv ℂ (fun q' => Z q' n) q v
  have hZero : d 0 = 0 := by
    have h0 : (fun q' => Z q' 0) = fun _ => (0 : ℂ) := by
      funext q'
      simp only [Z, item4PhysicalCausalRatios, criticalComplexScalarHistory]
    simp [d, h0]
  have hInput (i : ℕ) : physicalT2ExtendPrefix v i = if i = k.val then 1 else 0 := by
    by_cases hi : i ≤ J
    · simp only [v, physicalT2ExtendPrefix, dite_eq_left hi, Pi.single_apply, ← Fin.val_inj]
    · simp only [physicalT2ExtendPrefix, dite_eq_right hi, ite_eq_right
        (show i ≠ k.val from fun eq => hi (eq ▸ Nat.le_of_lt_succ k.isLt))]
  have hEarly (n : ℕ) (hn : n ≤ k.val) : d n = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact hZero
      | succ n =>
        change fderiv ℂ (fun q' => Z q' (n + 1)) q v = 0
        rw [(hDer n).2.1 v]
        have hIn : (fun i : Fin (n + 1) => physicalT2ExtendPrefix v i.val) = 0 := by
          funext i
          rw [hInput, ite_eq_right (by omega : i.val ≠ k.val)]
          rfl
        have hRat : (fun i : Fin (n + 1) => d i.val) = 0 := by
          funext i
          exact ih i.val i.isLt (i.isLt.le.trans hn)
        have hRat' : (fun i : Fin (n + 1) => fderiv ℂ (fun q' => Z q' i.val) q v) = 0 :=
          hRat
        rw [hIn, hRat']
        exact map_zero _
  have hStep (n : ℕ) :
      ‖d (k.val + n + 1)‖ ≤ (Cq * e) * a ^ n +
        (Cz * e ^ 2) * ∑ j ∈ Finset.range n, a ^ (n - 1 - j) * ‖d (k.val + j + 1)‖ := by
    let t := k.val + n
    let l : Fin (t + 1) := ⟨k.val, by dsimp [t]; omega⟩
    let f (u : (Fin (t + 1) → ℂ) × (Fin (t + 1) → ℂ)) := physicalT2ReferenceScalar A t u.1 u.2
    let u : (Fin (t + 1) → ℂ) × (Fin (t + 1) → ℂ) :=
      (fun j => physicalT2ExtendPrefix q j, fun j => Z q j)
    let M := fderiv ℂ f u
    have hIn : (fun j : Fin (t + 1) => physicalT2ExtendPrefix v j.val) = Pi.single l 1 := by
      funext j
      simp only [hInput, Pi.single_apply, ← Fin.val_inj, l]
    have hD := (hDer t).2.1 v
    change d (t + 1) = M ((fun j : Fin (t + 1) => physicalT2ExtendPrefix v j.val), fun j => d j.val) at hD
    rw [hIn] at hD
    have hl : t - l.val = n := by dsimp [t, l]; omega
    have hQ : ‖M (Pi.single l 1, 0)‖ ≤ (Cq * e) * a ^ n := by
      simpa only [M, f, u, a, hl] using ((hDer t).2.2 l).1
    have hZ (j : Fin (t + 1)) : ‖M (0, Pi.single j 1)‖ ≤ (Cz * e ^ 2) * a ^ (t - j.val) :=
      ((hDer t).2.2 j).2
    have hSum := criticalComplexPrefixScalar_mark_norm_le_of_coordinate_bounds l
      (fun j => d j.val) M _ _ hQ hZ
    rw [← hD] at hSum
    simp_rw [mul_assoc (Cz * e ^ 2)] at hSum
    rw [← Finset.mul_sum] at hSum
    have hTail : (∑ j : Fin (t + 1), a ^ (t - j.val) * ‖d j.val‖) =
        ∑ j ∈ Finset.range n, a ^ (n - 1 - j) * ‖d (k.val + j + 1)‖ := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => a ^ (t - j) * ‖d j‖),
        show t + 1 = (k.val + 1) + n by dsimp [t]; omega, Finset.sum_range_add]
      have hPrefix : (∑ j ∈ Finset.range (k.val + 1), a ^ (t - j) * ‖d j‖) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [hEarly j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), norm_zero, mul_zero]
      rw [hPrefix, zero_add]
      apply Finset.sum_congr rfl
      intro j _
      rw [show t - (k.val + 1 + j) = n - 1 - j by dsimp [t]; omega,
        show k.val + 1 + j = k.val + j + 1 by omega]
    rwa [hTail] at hSum
  have hb := criticalReferenceCausalMemory_le_of_recurrence
    (fun n => ‖d (k.val + n + 1)‖) ha hm ham (mul_nonneg hCq.le he.le)
    (mul_nonneg hCz.le (sq_nonneg e)) hSmall hStep (J - k.val)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)] at hb
  change ‖d (J + 1)‖ ≤ _
  convert hb using 1
  unfold m memory
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring

end TiltedIsing.Impl.RG.Packet3
