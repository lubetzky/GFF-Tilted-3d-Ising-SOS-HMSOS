-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalTaylorBounds
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositivePreparedEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositivePreparedEnvelope
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
import Mathlib.Tactic

/-! # Uniform old-unit preparation for the Taylor reserve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped ENNReal

/-- A positive member-independent bound on all four unit slopes, taken
at the actual moving chart. -/
theorem physicalItem4_unitJet_bound_on_member (support : ℝ) (hsupport : 0 < support) :
    ∃ cap U : ℝ, 0 < cap ∧ 0 < U ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          ‖(physicalKernelChart (movingNativeChart (P.O i y)) false).unitJet‖ ≤ U := by
  obtain ⟨_, M, cap, _, _, _, _, _, hM, hcap, _, _, _, _, hChart⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound support hsupport
  refine ⟨cap, 2 * M, hcap, by positivity, ?_⟩
  intro W s b P hs i y
  have hMap := (hChart i.val (P.fast i) rfl (P.support_eq i).le hs y (P.O i y) (P.chart i y)).2.1
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) hM.le)).2 fun w => (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) hM.le)).2 fun k => ?_
  let O := P.O i y
  change ‖linearDispersion O.shell w (jetMomentumBasis k)‖ ≤ 2 * M
  have hBasis : ‖jetMomentumBasis k‖ ≤ 1 := by
    fin_cases k <;> simp [jetMomentumBasis, Prod.norm_def]
  rw [adaptedLinearDispersion_norm O]
  calc
    _ ≤ Real.sqrt 2 * ‖O.A (jetMomentumBasis k)‖ := momentumNorm_le_sqrt_two_mul_productNorm _
    _ ≤ Real.sqrt 2 * M := mul_le_mul_of_nonneg_left
      ((O.A.toContinuousLinearMap.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right hMap (norm_nonneg _)).trans
          (mul_le_of_le_one_right hM.le hBasis))) (Real.sqrt_nonneg _)
    _ ≤ 2 * M := mul_le_mul_of_nonneg_right (by norm_num) hM.le

/-- A uniform budget for the old-unit inputs to Taylor rows. The unit
slope bound precedes the chart. -/
private theorem physicalItem4_taylorUnaryLocalEnvelope (U κ b : ℝ) (hU : 0 ≤ U) (hb : 1 ≤ b) :
    ∃ L : ℝ, 0 < L ∧ ∀ (D : KernelChart), D.loc = .taylor → ‖D.unitJet‖ ≤ U → ∀ (j : ℕ) (H : Hist (j + 1)) (ε : ℝ),
      0 ≤ ε → ε ≤ 1 →
      ‖(H (Fin.last (j + 1))).1‖ ≤ ε → ‖KernelChart.z H‖ ≤ ε →
      let R : KernelRoots D.p := ⟨Empty, Empty.elim, Empty.elim⟩
      let A := D.item4UnaryInput H R
      ∀ i, wickJoinedNormAt (A.term i) κ b (infraredScale D.shell (j + 1)) ≤
        ENNReal.ofReal (L * ε) := by
  let L := ((6 * b ^ 2 + b ^ 4) * (1 + 2 * U) + (b * 2) ^ 4)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L, hL, ?_⟩
  intro D hl hUnit j H ε hε hε₁ hH hz R A i
  let s := infraredScale D.shell (j + 1)
  let v := (H (Fin.last (j + 1))).1
  have hν w : ‖v.1 w‖ ≤ ε := (norm_le_pi_norm _ w).trans ((norm_fst_le _).trans hH)
  have hV w l : ‖v.2.1 w l‖ ≤ ε :=
    (norm_le_pi_norm _ l).trans ((norm_le_pi_norm _ w).trans
      ((norm_fst_le _).trans ((norm_snd_le _).trans hH)))
  have hQ : ‖v.2.2‖ ≤ ε := (norm_snd_le _).trans ((norm_snd_le _).trans hH)
  have hA : A = D.taylorMarkInput H R := by
    simp only [A, KernelChart.item4UnaryInput, KernelChart.taylorMarkInput, hl,
      show Loc.taylor ≠ Loc.sine from fun h => Loc.noConfusion h, ite_false]
  let F (K : KernelRoots D.p) := ∀ i, wickJoinedNormAt (K.term i) κ b s ≤ ENNReal.ofReal (L * ε)
  suffices F A from this i
  rw [hA]
  intro i
  have hsum := D.taylorMarkInput_joinedMass_le hl H R κ b ε U
    (zero_le_one.trans hb) hε hε₁ hU
    (fun w l => ((norm_le_pi_norm _ l).trans (norm_le_pi_norm _ w)).trans hUnit) hν hV hQ hz
  change (∑' i, wickJoinedNormAt ((D.taylorMarkInput H R).term i) κ b s) ≤
    ENNReal.ofReal (L * ε) + ∑' _ : Empty, _ at hsum
  simp only [tsum_empty, add_zero] at hsum
  exact (ENNReal.le_tsum i).trans hsum

/-- Uniform old-unit preparation for a positive Taylor shell. The
covariance reserve is in the full Taylor tree norm. The estimate
retains each canonical color and ordered child address. -/
theorem physicalItem4_positiveTaylorPreparedEnvelope (unitBound κ b : ℝ)
    (hUnitBound : 0 ≤ unitBound) (hκ : 0 < κ) (hb : 1 ≤ b) :
    ∃ L : ℝ, 0 < L ∧
      ∀ (D : KernelChart), D.loc = .taylor → ‖D.unitJet‖ ≤ unitBound →
      ∀ {j : ℕ} {I Y : Type} (U : Set Y) (H : Y → Hist (j + 1))
        (K : I → Y → JetKernel D.p) (tag : I → Bool) (g : Y → JetKernelOneStepPairingData D.p),
        ∀ {c₁ cΓ ε x : ℝ},
        0 < c₁ → 0 < cΓ → 0 ≤ ε → ε ≤ 1 → 0 ≤ x →
        Real.sqrt cΓ / b ≤ 6 / 125 →
        let s := infraredScale D.shell (j + 1)
        let ζ (y : Y) := 1 + KernelChart.z (H y)
        (∀ y ∈ U, ‖(H y (Fin.last (j + 1))).1‖ ≤ ε ∧ ‖KernelChart.z (H y)‖ ≤ ε ∧
          ‖KernelChart.z (H y)‖ ≤ 1 / 96) →
        (∀ y ∈ U, Nonempty (JetKernelTreeShellControl (g y) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)) →
        ∀ m : I → ℝ, Summable m → (∀ i, 0 ≤ m i) → (∑' i, m i) ≤ x →
        (∀ y ∈ U, ∀ i, wickJoinedNormAt (K i y) κ b s ≤ ENNReal.ofReal (m i)) →
        let G := ∑' n : ℕ, (24 / 25 : ℝ) ^ (n + 2)
        let τ := Real.sqrt cΓ / b / (24 / 25)
        let z := G * (x + L * ε)
        (c₁ / cΓ) * z ≤ 1 →
        let J := Unit ⊕ Unit ⊕ Unit ⊕ I
        let W := (JetKernelOneStepCanonicalSelfIndex × J) ⊕
          ((k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → J))
        let R (y : Y) : KernelRoots D.p := ⟨I, fun i => K i y, tag⟩
        let V (y : Y) := D.rootInput (H y) ((R y).insert (D.oldLocal (H y)))
        let O (y : Y) := (V y).contract (rescalePairing (g y) (ζ y))
        ∃ w : W → ℝ, Summable w ∧ (∀ i, 0 ≤ w i) ∧
          (∑' i, w i) ≤ 4 * jetKernelOneStepSelfConstant * τ ^ 2 * z + 2 * (c₁ / cΓ) * z ^ 2 ∧
          ∀ y ∈ U, ∀ i, (wickJoinedReweight ((O y).term (.inr i)) κ s).pretrimNorm κ b s ≤
            ENNReal.ofReal (w i) := by
  obtain ⟨B, hB, hLocal⟩ := physicalItem4_taylorUnaryLocalEnvelope unitBound κ b hUnitBound hb
  let L := 3 * B
  have hL : 0 < L := mul_pos (by norm_num) hB
  refine ⟨L, hL, ?_⟩
  intro D hl hUnit j I Y U H K tag g c₁ cΓ ε x hc₁ hcΓ hε hε₁ hx hτ s ζ hh hS
    m hm hm₀ hmx hK G τ z hsmall J W R V O
  let q : ℝ := 24 / 25
  let a : ℝ := 3 / 4
  have hG : 0 ≤ G := tsum_nonneg (fun _ => by positivity)
  have hτ₀ : 0 ≤ τ := by dsimp [τ]; positivity
  have hz₀ : 0 ≤ z := mul_nonneg hG (add_nonneg hx (mul_nonneg hL.le hε))
  have hrsv := item4_positive_counting_degree_margin 1 (by norm_num) b cΓ hτ
  have hζ (y : Y) (hy : y ∈ U) : ζ y ≠ 0 ∧ 1 / Real.sqrt (2 * ‖ζ y‖) ≤ q * a := by
    have hz : ‖ζ y - 1‖ ≤ 1 / 96 := by simpa only [ζ, add_sub_cancel_left] using (hh y hy).2.2
    have hne : ζ y ≠ 0 := by intro he; rw [he] at hz; norm_num at hz
    exact ⟨hne, (item4_positive_counting_degree_margin (ζ y) hz b cΓ hτ).1⟩
  let m' : J → ℝ := Sum.elim (fun _ => B * ε)
    (Sum.elim (fun _ => B * ε) (Sum.elim (fun _ => B * ε) m))
  have hm' (i : J) : 0 ≤ m' i := by
    rcases i with i | i | i | i
    · exact mul_nonneg hB.le hε
    · exact mul_nonneg hB.le hε
    · exact mul_nonneg hB.le hε
    · exact hm₀ i
  have hsum := item4_positiveCarry_sum m hm (B * ε) 1
  simp only [one_mul] at hsum
  change Summable m' ∧ (∑' i, m' i) = 3 * (B * ε) + ∑' i, m i at hsum
  have hM' : (∑' i, ENNReal.ofReal (m' i)) ≤ ENNReal.ofReal (x + L * ε) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hm' hsum.1, hsum.2]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [L]
    linarith only [hmx]
  let K' (i : J) (y : Y) := (D.item4UnaryInput (H y) (R y)).term i
  have hK' (y : Y) (hy : y ∈ U) (i : J) :
      wickJoinedNormAt (K' i y) κ b s ≤ ENNReal.ofReal (m' i) := by
    have h := hLocal D hl hUnit j (H y) ε hε hε₁ (hh y hy).1 (hh y hy).2.1
    rcases i with i | i | i | i
    · exact h (.inl i)
    · exact h (.inr (.inl i))
    · exact h (.inr (.inr (.inl i)))
    · exact hK y hy i
  obtain ⟨wS, wT, hwS, hwT, hsS, hsT, hMs, hMt, hSelf, hT⟩ :=
    item4_contractedEnvelope_of_joinedEnvelope U K' g ζ (zero_lt_one.trans_le hb) hκ.le
      hc₁.le hcΓ (a := a) (q := q) (by norm_num) (by norm_num) (by norm_num)
      hrsv.2.1 hrsv.2.2 hS hζ m' hm'
      (x + L * ε) (by positivity) hM' hK' hsmall
  let Bix := (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → J)
  have hRow (y : Y) (hy : y ∈ U) (i : Bix) :
      (wickJoinedReweight ((O y).term (.inr (.inr i))) κ s).pretrimNorm κ b s ≤
        ENNReal.ofReal (wT i) := by
    have he := item4_taylorPreparedBranch_eq_of_fieldUnits D hl (H y) (R y) (g y)
      (hζ y hy).1 i.2.1 i.2.2
    change (wickJoinedReweight ((JetKernel.oneStepColorContraction (rescalePairing (g y) (ζ y))
      (i.1 + 2) i.2.1 (fun l => (V y).term (i.2.2 l))).smul ((i.1 + 2).factorial : ℂ)⁻¹)
      κ s).pretrimNorm κ b s ≤ _
    rw [he]
    exact hT y hy i
  let w : W → ℝ := Sum.elim wS wT
  have he : (∑' i, w i) = (∑' i, wS i) + ∑' i, wT i := Summable.tsum_sum (f := w) hsS hsT
  refine ⟨w, Summable.sum w hsS hsT, ?_, he.le.trans (add_le_add hMs hMt), ?_⟩
  · rintro (i | i)
    · exact hwS i
    · exact hwT i
  · intro y hy i
    rcases i with i | i
    · change (wickJoinedReweight (JetKernel.oneStepCanonicalSelf (rescalePairing (g y) (ζ y))
        i.1 ((V y).term i.2)) κ s).pretrimNorm κ b s ≤ ENNReal.ofReal (wS i)
      rw [D.item4_preparedUnary_eq_of_fieldUnits (H y) (R y) (g y) (hζ y hy).1 i.1 i.2]
      exact hSelf y hy i
    · exact hRow y hy i

end TiltedIsing.Impl.RG.Packet3
