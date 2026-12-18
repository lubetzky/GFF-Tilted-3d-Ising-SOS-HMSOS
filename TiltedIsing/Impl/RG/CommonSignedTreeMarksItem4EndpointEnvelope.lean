-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ScaledReserve

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedInputMass
import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalEnumeration
import TiltedIsing.Impl.RG.JetKernelOneStepInputNormSeries

/-! # Geometric degree envelope of the initial addressed input

The stronger input degree weight is fixed with the output reserve.
In the signed shell induction of the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`], every fixed
degree selected at an initial child can be charged from this same sequence.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal BigOperators

/-- One field degree of the joined input mass, with the field factorial
and engineering scale included. -/
@[expose] noncomputable def item4JoinedDegreeMass {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ b s : ℝ) (n : ℕ) : ENNReal :=
  ENNReal.ofReal (b ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
    (wickJoinedReweight K κ s).degreeNorm κ s n

private theorem item4_joinedDegreeMass_le_total {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ b s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    item4JoinedDegreeMass K κ b s n ≤ wickJoinedNormAt K κ b s := by
  rw [← wickJoinedReweight_normAt K κ b s hs]
  exact ENNReal.le_tsum n

private theorem item4_joinedDegreeMass_changeWeight {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ b B s : ℝ) (hB : 0 < B) (hb : 0 ≤ b) (n : ℕ) :
    item4JoinedDegreeMass K κ b s n = ENNReal.ofReal ((b / B) ^ (n + 2)) *
      item4JoinedDegreeMass K κ B s n := by
  have hr : 0 ≤ (b / B) ^ (n + 2) := pow_nonneg (div_nonneg hb hB.le) _
  unfold item4JoinedDegreeMass
  rw [← mul_assoc, ← ENNReal.ofReal_mul hr, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hB.ne']

/-- The entire shell-zero prepared family has one summable geometric
degree envelope on the chosen activity-scaled ball. The estimate is
termwise in the literal kinetic, local and initial-remainder addresses. -/
theorem Item4Pencil.firstInput_degreeEnvelope_of_endpointBudget
    {D : KernelChart} (κ : {x : ℝ // 0 < x}) (b B : ℝ) (hb : 0 ≤ b)
    (hB : 1 ≤ B) (hbB : b < B) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (δ r : ℝ),
      0 ≤ δ → 0 ≤ r → 0 ≤ P.activity →
      κ.val ≤ Q.κ → B ≤ Q.ρ → Q.s = infraredScale D.shell 0 →
      wickJoinedNormAt P.V κ.val B (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
      (P.history 0).2 = 0 →
      let e (n : ℕ) := C * (δ + P.activity * r) * (b / B) ^ (n + 2)
      Summable e ∧
      ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Q J) r,
        let u := P.history + (x.pencil P.activity P.relativeActivity P.ratio).history
        let U := D.rootInput (j := 0) (fun i => u i.val)
          (D.initialRoots (P.V.add (x.endpoint.smul (P.activity : ℂ))))
        ∀ i n, item4JoinedDegreeMass (U.term i) κ.val b (infraredScale D.shell 0) n ≤
          ENNReal.ofReal (e n) := by
  obtain ⟨C, hC, hInput⟩ := Item4Pencil.firstInputMass_of_endpointBudget (D := D) κ B hB
  refine ⟨C, hC, ?_⟩
  intro J Q P δ r hδ hr hActivity hκ hρ hs hV h₀ e
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hq : 0 ≤ b / B := div_nonneg hb hB₀.le
  have hq₁ : b / B < 1 := (div_lt_one hB₀).2 hbB
  have hsum := (summable_geometric_of_lt_one hq hq₁).mul_left
    (C * (δ + P.activity * r) * (b / B) ^ 2)
  refine ⟨by simpa only [e, pow_add, mul_comm, mul_left_comm, mul_assoc] using hsum, ?_⟩
  intro x hx u U i n
  let s := infraredScale D.shell 0
  have hs₀ : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hx' := (norm_fst_le x).trans (mem_ball_zero_iff.mp hx).le
  have hm := (ENNReal.le_tsum i).trans
    (hInput P δ hδ hActivity hκ hρ hs hV h₀ x)
  have hi : wickJoinedNormAt (U.term i) κ.val B s ≤ ENNReal.ofReal (C * (δ + P.activity * r)) :=
    hm.trans (ENNReal.ofReal_le_ofReal (by
      exact mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_left hx' hActivity) δ) hC.le))
  rw [item4_joinedDegreeMass_changeWeight _ _ _ _ _ hB₀ hb, show e n =
    (b / B) ^ (n + 2) * (C * (δ + P.activity * r)) from mul_comm _ _,
    ENNReal.ofReal_mul (pow_nonneg hq _)]
  exact mul_le_mul_right ((item4_joinedDegreeMass_le_total _ _ _ _ hs₀.le n).trans hi) _

private theorem item4_inputMass_le_joinedDegree {p : Fin 2 → ℝ × ℝ} {N : ℕ}
    (a : JetKernelOneStepColorDatum N) (K : Fin N → JetKernel p) (κ b s : ℝ)
    (hb : 0 < b) (hs : 0 < s) (i : Fin N)
    (hfinite : item4JoinedDegreeMass (K i) κ b s (a.degree i) < ⊤) :
    a.inputMass (fun j => wickJoinedReweight (K j) κ s) κ s
      (fun j => ((b ^ (a.degree j + 2) * Real.sqrt s ^ (a.degree j + 2) : ℝ) : ℂ)) i ≤
      (item4JoinedDegreeMass (K i) κ b s (a.degree i)).toReal := by
  let V := wickJoinedReweight (K i) κ s
  have hw : 0 < b ^ (a.degree i + 2) * s ^ ((a.degree i + 2 : ℝ) / 2 - 2) :=
    mul_pos (pow_pos hb _) (Real.rpow_pos_of_pos hs _)
  have hdeg : V.degreeNorm κ s (a.degree i) ≠ ⊤ := by
    intro ht
    change ENNReal.ofReal _ * V.degreeNorm κ s (a.degree i) < ⊤ at hfinite
    rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hw).ne'] at hfinite
    exact (lt_irrefl _ hfinite)
  unfold JetKernelOneStepColorDatum.inputMass item4JoinedDegreeMass
  rw [jetKernelOneStep_input_engineering _ (a.even i) b s hb hs, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hw.le]
  push_cast
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hdeg (V.maskedDegreeNorm_le κ s _ _)) hw.le

private theorem item4_colorFiber_card_le {N : ℕ} (d e : Fin N → ℕ)
    (S : JetKernelOneStepSelections (fun i => d i + 2) e) :
    Fintype.card (JetKernelOneStepColorFiber d e S) ≤ ∏ i, (2 : ℕ) ^ (d i + 2) := by
  classical
  let A := (i : Fin N) → Fin (d i + 2) → Bool
  let f : JetKernelOneStepColorFiber d e S → A := Subtype.val
  apply (Fintype.card_le_of_injective f Subtype.val_injective).trans
  simp [A, Fintype.card_pi, Fintype.card_fun]

/-- Charge the first complete-color choice against the input degree slack.
The common majorant at a fixed degree is independent of the base point.
The color count occurs once, at the initial input, and the resulting degree
budget is summable if the outer input weight exceeds twice the inner weight. -/
theorem Item4Pencil.firstInput_colorEnvelope_of_endpointBudget
    {D : KernelChart} (κ : {x : ℝ // 0 < x}) (b B : ℝ) (hb : 0 < b)
    (hB : 1 ≤ B) (hbb : 2 * b < B) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (δ r : ℝ),
      0 ≤ δ → 0 ≤ r → 0 ≤ P.activity →
      κ.val ≤ Q.κ → B ≤ Q.ρ → Q.s = infraredScale D.shell 0 →
      wickJoinedNormAt P.V κ.val B (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
      (P.history 0).2 = 0 →
      let s := infraredScale D.shell 0
      let e (n : ℕ) := C * (δ + P.activity * r) * (b / B) ^ (n + 2)
      let E (n : ℕ) := (2 : ℝ) ^ (n + 2) * e n
      (∀ n, 0 ≤ e n) ∧ Summable E ∧
      (∀ {N : ℕ} (d f : Fin N → ℕ) (S : JetKernelOneStepSelections (fun i => d i + 2) f),
        (∑ _ : JetKernelOneStepColorFiber d f S, ∏ i, e (d i)) ≤ ∏ i, E (d i)) ∧
      ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Q J) r,
        let u := P.history + (x.pencil P.activity P.relativeActivity P.ratio).history
        let U := D.rootInput (j := 0) (fun i => u i.val)
          (D.initialRoots (P.V.add (x.endpoint.smul (P.activity : ℂ))))
        ∀ {N : ℕ} (ch : Fin N → (Unit ⊕ Bool)) (a : JetKernelOneStepColorDatum N) (i : Fin N),
          a.inputMass (fun j => wickJoinedReweight (U.term (ch j)) κ.val s) κ.val s
            (fun j => ((b ^ (a.degree j + 2) * Real.sqrt s ^ (a.degree j + 2) : ℝ) : ℂ)) i
            ≤ e (a.degree i) := by
  let hlt : b < B := (lt_mul_of_one_lt_left hb (by norm_num : (1 : ℝ) < 2)).trans hbb
  obtain ⟨C, hC, hMass⟩ := Item4Pencil.firstInput_degreeEnvelope_of_endpointBudget
    (D := D) κ b B hb.le hB hlt
  refine ⟨C, hC, ?_⟩
  intro J Q P δ r hδ hr hA hκ hBρ hs hV h₀ s e E
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hK : 0 ≤ C * (δ + P.activity * r) := by positivity
  have he (n : ℕ) : 0 ≤ e n := mul_nonneg hK (pow_nonneg (div_nonneg hb.le hB₀.le) _)
  have hq : 0 ≤ 2 * b / B := by positivity
  have hq₁ : 2 * b / B < 1 := (div_lt_one hB₀).2 hbb
  have hsum := (summable_geometric_of_lt_one hq hq₁).mul_left
    (C * (δ + P.activity * r) * (2 * b / B) ^ 2)
  have hE : Summable E := by
    have hEq (n : ℕ) :
        E n = (C * (δ + P.activity * r) * (2 * b / B) ^ 2) * (2 * b / B) ^ n := by
      dsimp only [E, e]
      rw [show 2 * b / B = 2 * (b / B) from mul_div_assoc ..]
      calc
        _ = C * (δ + P.activity * r) * (2 * (b / B)) ^ (n + 2) := by
          rw [mul_pow]
          ring
        _ = _ := by
          rw [pow_add]
          ring
    exact hsum.congr (fun n => (hEq n).symm)
  refine ⟨he, hE, ?_, ?_⟩
  · intro N d f S
    classical
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, E, Finset.prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast item4_colorFiber_card_le d f S)
      (Finset.prod_nonneg fun i _ => he (d i))
  · intro x hx u U N ch a i
    have hs₀ : 0 < s := div_pos D.shell.dStar.property (by positivity)
    have hg := (hMass P δ r hδ hr hA hκ hBρ hs hV h₀).2 x hx
    have hbound := hg (ch i) (a.degree i)
    refine (item4_inputMass_le_joinedDegree a (fun j => U.term (ch j)) κ.val b s hb hs₀ i
      (hbound.trans_lt ENNReal.ofReal_lt_top)).trans ?_
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq (ENNReal.toReal_ofReal (he _))

end TiltedIsing.Impl.RG.Packet3
