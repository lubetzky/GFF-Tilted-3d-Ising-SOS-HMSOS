-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearOutgoingCompleteBlock
import Mathlib.Tactic

/-! # Absolute outgoing mass of the signed physical bilinear branching series -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- At small causal normalization increments, the retained and Gram
costs fit the branching reserve with one common input and output degree
weight (Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem CoefficientRgMatchedBulkFlowOutput.bilinearOutgoingReserve_of_causal
    {D : AdaptedInfraredCutoffData} {κ ρ K : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κ ρ}
    (hflow : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hsmall : K * O.dBeta ^ 2 ≤ 1 / 32)
    {ρin cΓ : ℝ} (hρin : 0 < ρin) (hbudget : 16 * Real.sqrt cΓ ≤ ρin) (j : ℕ) :
    let ζ := O.prescribedHistory.normalization j
    let a := (ρin / ρin) * Real.sqrt (‖ζ⁻¹‖ / 2)
    let τ := Real.sqrt cΓ / ρin
    0 ≤ a ∧ 0 ≤ τ ∧ a + 4 * τ ≤ 1 := by
  intro ζ a τ
  have hinv := O.sourceNormalization_inv_norm_le_of_causal hflow hnorm
    (hsmall.trans (by norm_num)) j
  change ‖ζ⁻¹‖ ≤ _ at hinv
  have ha : a ≤ 3 / 4 := by
    dsimp only [a]
    rw [div_self hρin.ne', one_mul, Real.sqrt_le_left (by norm_num)]
    linarith
  have hτ : τ ≤ 1 / 16 := by
    dsimp only [τ]
    rw [div_le_iff₀ hρin]
    linarith
  exact ⟨by dsimp [a]; positivity, by dsimp [τ]; positivity, by linarith⟩

set_option backward.isDefEq.respectTransparency false in
/-- On the actual causal matched shell the physical bilinear branching
representatives can be chosen jointly with summable outgoing remainder
mass over arities, marked slots, complete degrees, retained choices,
colors and positions. The bound retains one ordinary endpoint norm
and the marked bilinear mass (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem matchedBulkFlow_physicalBilinear_outgoingSeries_of_causal
    (D : AdaptedInfraredCutoffData) (hcut : (D.shell.dStar : ℝ) ≤ 1) :
    ∃ ε κ cΓ lam : ℝ, 0 < ε ∧ 0 < κ ∧ 0 < cΓ ∧ 0 < lam ∧
    ∀ b > 0, b ≤ 1 → ∃ B > 0,
    ∀ ρ > 0, 16 * Real.sqrt cΓ ≤ ρ →
    ∀ {κFlow ρFlow K : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow),
      O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ ε →
    ∀ j,
      let s := infraredScale D.shell j
      let ζ := O.prescribedHistory.normalization j
      let g := sourceRGPairing D O.normalizedShells j
      ∀ (V : JetKernel D.shell.p) (U : SourceRGRawKernel),
        V.FiniteAt κ ρ s → lam * (V.normAt κ ρ s).toReal ≤ 1 / 2 →
      let M := sourceRGChildMassTerm True (0 : Fin 2) κ s b U
      Summable M →
      let I := Σ r : ℕ, Σ _ : Fin (r + 2), Fin (r + 2) → ℕ
      let valid (z : I) := z.2.2 z.2.1 = 2 ∧ ∀ l, 2 ≤ z.2.2 l ∧ Even (z.2.2 l)
      let Q (z : I) := SourceRGBilinearOutgoingSector (r := z.1 + 1) z.2.2
      ∃ raw : (z : I) → (q : Q z) →
          (Fin q.datum.external → JetLeg) → (Fin q.datum.external → ℤ × ℤ) → ℂ,
        (∀ (z : I) (q : Q z) (hz : valid z),
          SourceRGBilinearOutgoingRepresents D j g q.datum z.2.1
            (finCongr (by
              rw [q.datum.length]
              change 2 = z.2.2 z.2.1 - 2 + 2
              rw [hz.1]))
            (Function.update (fun _ => V.value) z.2.1 U) (raw z q)) ∧
        (∀ z (q : Q z), ¬valid z → raw z q = 0) ∧
        let X (q : Σ z, Q z) := (Fin (2 * q.2.orderExcess + 2) → JetLeg) ×
          (Fin (2 * q.2.orderExcess + 2) → ℤ × ℤ)
        let F (u : Σ q, X q) :=
          sourceRGBilinearOutgoingTerm (raw u.1.1 u.1.2) ζ κ ρ s u.1.2.orderExcess u.2
        Summable F ∧ (∑' u, F u) ≤
          B * (V.normAt κ ρ s).toReal * (ρ ^ 2 * s ^ 2 * ∑' z, M z) := by
  obtain ⟨ε, κ, cΓ, lam, Cmoment, hε, hκ, hΓ, hlam, hmoment, hblock⟩ :=
    matchedBulkFlow_physicalBilinear_outgoingCompleteBlock_of_causal D hcut
  refine ⟨min ε (1 / 32), κ, cΓ, lam, lt_min hε (by norm_num), hκ, hΓ, hlam, ?_⟩
  intro b hb hb₁
  obtain ⟨C, hC, hstep⟩ := hblock b hb hb₁
  let B := C * Cmoment * lam / 2
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro ρ hρ hbudget κFlow ρFlow K O hflow hnorm hsmall j s ζ g V U hV hsmallV M hM I valid Q
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let a := (ρ / ρ) * Real.sqrt (‖ζ⁻¹‖ / 2)
  let τ := Real.sqrt cΓ / ρ
  obtain ⟨ha, hτ, hres⟩ := O.bilinearOutgoingReserve_of_causal hflow hnorm
    (hsmall.trans (min_le_right _ _)) hρ hbudget j
  let N := V.oneStepInputDegreeMass κ ρ s
  let A₂ := (ρ * Real.sqrt s) ^ 2 / 2 * ∑' z, M z
  let H (f : ℕ) := if f = 2 then A₂ else 0
  have hA₂ : 0 ≤ A₂ := by
    have hm : 0 ≤ ∑' z, M z := tsum_nonneg fun z => by
      simp only [M, sourceRGChildMassTerm, ite_true, jetPositionWeight]
      positivity
    dsimp only [A₂]
    positivity
  have hH f : 0 ≤ H f := by unfold H; split_ifs <;> positivity
  have hHs : Summable H := summable_of_ne_finset_zero (s := {2})
    (fun f hf => ite_eq_right (fun he => hf (Finset.mem_singleton.mpr he)))
  have hHsum : (∑' f, H f) = A₂ := tsum_ite_eq 2 (fun _ => A₂)
  have hNsum : (∑' f, N f) = (V.normAt κ ρ s).toReal := hV.tsum_oneStepInputDegreeMass
  let P (z : I) := jetKernelOneStepCountedBranching z.2.2 a τ lam *
    ∏ l, Function.update (fun _ : Fin (z.1 + 2) => N) z.2.1 H l (z.2.2 l)
  have hP z : 0 ≤ P z := by
    apply mul_nonneg
    · unfold jetKernelOneStepCountedBranching
      positivity
    · apply Finset.prod_nonneg
      intro l _
      by_cases hl : l = z.2.1
      · rw [hl, Function.update_self]
        exact hH _
      · rw [Function.update_of_ne hl]
        exact V.oneStepInputDegreeMass_nonneg κ ρ s _
  let BC := (Cmoment * (s / 2)) * C
  have hBC : 0 ≤ BC := by dsimp only [BC]; positivity
  classical
  let block (z : I) (hz : valid z) :
      SourceRGBilinearOutgoingBlock D j g ζ κ ρ z.2.2 z.2.1 hz.1
        (Function.update (fun _ => V.value) z.2.1 U) (BC * P z) :=
    (hstep ρ hρ O hflow hnorm (hsmall.trans (min_le_left _ _)) j V U hV hM
      (Nat.succ_pos z.1) z.2.2 z.2.1 hz.1 hz.2).some
  let raw (z : I) (q : Q z) :
      (Fin q.datum.external → JetLeg) → (Fin q.datum.external → ℤ × ℤ) → ℂ :=
    if h : valid z then (block z h).raw q else 0
  refine ⟨raw, ?_, fun z q hz => dite_eq_right hz, ?_⟩
  · intro z q hz
    rw [show raw z q = (block z hz).raw q from dite_eq_left hz]
    exact (block z hz).pairing q
  intro X F
  have hF₀ (u : Σ q, X q) : 0 ≤ F u := by
    unfold F sourceRGBilinearOutgoingTerm sourceRGRawAnchoredRemainderWeight
      sourceRGRawRemainderWeight sourceRGRawSourceWeight jetPositionWeight
    split <;> positivity
  let T (z : I) := ∑' q : Q z, ∑' y : X ⟨z, q⟩, F ⟨⟨z, q⟩, y⟩
  have hT₀ z : 0 ≤ T z := tsum_nonneg fun q => tsum_nonneg fun y => hF₀ ⟨⟨z, q⟩, y⟩
  have hT (z : I) :
      (∀ q : Q z, Summable (fun y : X ⟨z, q⟩ => F ⟨⟨z, q⟩, y⟩)) ∧ T z ≤ BC * P z := by
    by_cases hz : valid z
    · refine ⟨fun q => ?_, ?_⟩
      · change Summable (sourceRGBilinearOutgoingTerm (raw z q) ζ κ ρ s q.orderExcess)
        simpa only [raw, dite_eq_left hz] using (block z hz).summable q
      simpa only [T, F, raw, dite_eq_left hz] using (block z hz).mass_le
    · have hzero (q : Q z) (y : X ⟨z, q⟩) : F ⟨⟨z, q⟩, y⟩ = 0 := by
        simp only [F, raw, dite_eq_right hz, sourceRGBilinearOutgoingTerm,
          sourceRGRawNormalize, sourceRGRawSector]
        split <;> simp
      refine ⟨fun q => summable_zero.congr (fun y => (hzero q y).symm), ?_⟩
      simpa only [T, hzero, tsum_zero] using mul_nonneg hBC (hP z)
  have hnormT (z : I) : ‖(T z : ℂ)‖ = T z := by simp [Real.norm_eq_abs, abs_of_nonneg (hT₀ z)]
  have htotal := sourceFlowBranchingSeries_of_counted_bound ha hτ hlam.le hBC hres
    (V.oneStepInputDegreeMass_nonneg κ ρ s) hH hV.oneStepInputDegreeMass_summable hHs
    (by rwa [hNsum]) (fun r i f => (T ⟨r, i, f⟩ : ℂ))
    (fun r i f => (hnormT ⟨r, i, f⟩).trans_le (hT ⟨r, i, f⟩).2)
  change Summable (fun z => ‖(T z : ℂ)‖) ∧ (∑' z, ‖(T z : ℂ)‖) ≤ _ at htotal
  simp only [hnormT, hHsum] at htotal
  rw [hV.tsum_oneStepInputDegreeMass] at htotal
  let Y (z : I) := Σ q : Q z, X ⟨z, q⟩
  let G (u : Σ z, Y z) := F ⟨⟨u.1, u.2.1⟩, u.2.2⟩
  have hblockSum (z : I) : Summable (fun y : Y z => G ⟨z, y⟩) := by
    apply (summable_sigma_of_nonneg (fun y : Y z => hF₀ ⟨⟨z, y.1⟩, y.2⟩)).mpr
    exact ⟨(hT z).1, Summable.of_finite⟩
  have hblockEq (z : I) : (∑' y : Y z, G ⟨z, y⟩) = T z :=
    Summable.tsum_sigma' (f := fun y : Y z => G ⟨z, y⟩) (hT z).1 (hblockSum z)
  have hG : Summable G := (summable_sigma_of_nonneg
    (fun u : Σ z, Y z => hF₀ ⟨⟨u.1, u.2.1⟩, u.2.2⟩)).mpr
      ⟨hblockSum, htotal.1.congr fun z => (hblockEq z).symm⟩
  let E : (Σ z, Y z) ≃ (Σ q, X q) := (Equiv.sigmaAssoc _).symm
  have hF : Summable F := E.summable_iff.mp hG
  refine ⟨hF, ?_⟩
  calc
    _ = ∑' u, G u := (E.tsum_eq F).symm
    _ = ∑' z, T z :=
      (Summable.tsum_sigma' hblockSum hG).trans (tsum_congr hblockEq)
    _ ≤ _ := htotal.2.trans_eq (by dsimp only [BC, B, A₂]; rw [mul_pow, Real.sq_sqrt hs.le]; ring)

end TiltedIsing.Impl.RG
