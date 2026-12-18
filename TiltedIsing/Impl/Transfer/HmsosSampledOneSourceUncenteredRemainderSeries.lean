-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRemainderCount
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceBranchingSum
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearOutgoingCompleteBlock
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalContact
import Mathlib.Tactic

/-! # Signed outgoing columns whose marked mass needs no subtraction -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- The actual normalized outgoing coefficient of an uncentered marked
branch, with both the connected factorial and the outgoing weight. -/
@[expose] noncomputable def hmsosSampledSourceUncenteredBranchTerm
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (κ ρ s : ℝ) (V U : SourceRGRawKernel)
    {r : ℕ} (f : Fin (r + 1) → ℕ) (root : Fin (r + 1))
    (q : SourceRGBilinearOutgoingSector f) (i : SourceRGRawSourceIndex) : ℂ :=
  ((r + 1).factorial : ℂ)⁻¹ *
    ((sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) i : ℂ) *
      sourceRGRawNormalize ζ
        (sourceRGRawColorContraction g (r + 1) q.datum (Function.update (fun _ => V) root U))
        (2 * i.1 + 2) i.2.1 i.2.2)

set_option backward.isDefEq.respectTransparency false in
/-- For the uncentered marked branch, normalization and the outgoing
projector retain the factor of scale that pays for the marked child.
The bound counts every positive even outgoing degree and the full color
and occurrence fibers of the actual normalized coefficient
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceUncenteredBranchBlock_of_degreeMass {κ : ℝ} (hκ : 0 < κ) :
    ∃ B > 0,
    ∀ {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {s c₁ cΓ ρ : ℝ}
      (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
      (ζ : ℂ) (V : JetKernel p) (U : SourceRGRawKernel), V.FiniteAt κ ρ s →
    let mass (n : ℕ) := sourceRGChildMassTerm True (0 : Fin (n + 2)) κ s 0 U
    let P (n : ℕ) := if 2 ≤ n then
      s * (((ρ * Real.sqrt s) ^ (n - 2 + 2) / ((n - 2 + 2).factorial : ℝ)) *
        ∑' y, mass (n - 2) y) else 0
    (∀ n, Summable (mass n)) →
    ∀ {r : ℕ} (f : Fin (r + 1) → ℕ) (root : Fin (r + 1)),
    (∀ i, 2 ≤ f i ∧ Even (f i)) →
    let a := (ρ / ρ) * Real.sqrt (‖ζ⁻¹‖ / 2)
    let N := V.oneStepInputDegreeMass κ ρ s
    let T (u : SourceRGBilinearOutgoingSector f × SourceRGRawSourceIndex) :=
      hmsosSampledSourceUncenteredBranchTerm g ζ κ ρ s V.value U f root u.1 u.2
    Summable (fun u => ‖T u‖) ∧
      (∑' u, ‖T u‖) ≤ B * (jetKernelOneStepCountedBranching f a
        (Real.sqrt cΓ / ρ) (c₁ / cΓ) *
          ∏ l, Function.update (fun _ : Fin (r + 1) => N) root P l (f l)) := by
  obtain ⟨C, hC, hStep⟩ := sourceRGRawBranchingRemainderBlock_le_of_completeDegreeMass hκ
  refine ⟨C / 2, half_pos hC, ?_⟩
  intro p g s c₁ cΓ ρ G hρ ζ V U hV mass P hmass r f root hf a N T
  let d i := f i - 2
  have hd i : d i + 2 = f i := Nat.sub_add_cancel (hf i).1
  let W := Function.update (fun _ : Fin (r + 1) => V.value) root U
  let pivot (i : Fin (r + 1)) : Fin (d i + 2) := 0
  let m i := sourceRGChildMassTerm (i = root) (pivot i) κ s 0 (W i)
  let P₀ (n : ℕ) := if 2 ≤ n then
    ((ρ * Real.sqrt s) ^ (n - 2 + 2) / ((n - 2 + 2).factorial : ℝ)) *
      ∑' y, mass (n - 2) y else 0
  have ht (i : Fin (r + 1)) (hi : i ≠ root) :
      ∀ α x t, ‖W i (d i + 2) α (fun l => x l + t)‖ = ‖W i (d i + 2) α x‖ := by
    intro α x t
    rw [show W i = V.value from Function.update_of_ne hi ..]
    exact V.norm_translate _ α x t
  have hm₁ i : Summable (m i) := by
    by_cases hi : i = root
    · subst i
      simpa only [m, W, Function.update_self, eq_self, pivot] using hmass (d root)
    · simpa only [m, W, hi, Function.update_of_ne hi] using
        (sourceRGChildMassTerm_ordinary_of_finiteAt hV hρ G.scale_pos 0 (d i) (pivot i)).1
  have hm₂ i : ((ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ)) *
      (∑' y, m i y) = Function.update (fun _ : Fin (r + 1) => N) root P₀ i (f i) := by
    by_cases hi : i = root
    · subst i
      simp only [m, W, Function.update_self, eq_self, pivot, P₀, (hf root).1, ite_true, d, mass]
    · have h := sourceRGChildMassTerm_ordinary_weighted_of_finiteAt hV hρ G.scale_pos 0 (d i)
        ((hd i).symm ▸ (hf i).2) (pivot i)
      conv at h => rhs; rw [hd i]
      simpa only [m, W, hi, Function.update_of_ne hi, mul_pow, N] using h
  let E := sourceRGBilinearOutgoingRetained d
  let k (e : Fin (r + 1) → ℕ) := (∑ i, e i) / 2 - 1
  let q (e : Fin (r + 1) → ℕ) := ((∑ i, (d i + 2)) - ∑ i, e i) / 2
  have hE (e) (he : e ∈ E) := sourceRGBilinearOutgoingRetained_spec
    (fun i => (hd i).symm ▸ (hf i).2) he
  obtain ⟨hSum, hBound⟩ := hStep G hρ d root pivot W ht ζ E k q hE hm₁
  have hRow (z : SourceRGBilinearOutgoingSector f) : Summable (fun i => ‖T (z, i)‖) :=
    hSum z.1 z.2.1 z.2.2
  have hSummable : Summable (fun u => ‖T u‖) :=
    (summable_prod_of_nonneg (fun u => norm_nonneg (T u))).mpr
      ⟨hRow, Summable.of_finite⟩
  refine ⟨hSummable, ?_⟩
  rw [hSummable.tsum_prod]
  have hFiber (e : E) :
      (∑' z : Σ S : JetKernelOneStepSelections (fun i => d i + 2) e.val,
        JetKernelOneStepColorFiber d e.val S, ∑' i, ‖T (⟨e, z⟩, i)‖) =
      ∑ S : JetKernelOneStepSelections (fun i => d i + 2) e.val,
        ∑ c : JetKernelOneStepColorFiber d e.val S, ∑' i, ‖T (⟨e, ⟨S, c⟩⟩, i)‖ := by
    rw [Summable.tsum_sigma (Summable.of_finite), tsum_fintype]
    exact Finset.sum_congr rfl fun S _ => tsum_fintype _
  dsimp only [SourceRGBilinearOutgoingSector]
  rw [Summable.tsum_sigma (Summable.of_finite), tsum_fintype]
  refine (le_of_eq (Finset.sum_congr rfl (fun e _ => hFiber e))).trans (hBound.trans_eq ?_)
  change (s * C / 2) * jetKernelOneStepCountedBranching (fun i => d i + 2)
    (Real.sqrt (‖ζ⁻¹‖ / 2)) (Real.sqrt cΓ / ρ) (c₁ / cΓ) *
    (∏ i, ((ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ)) * ∑' y, m i y) = _
  simp_rw [hm₂]
  have hcount := congrArg (fun degrees => jetKernelOneStepCountedBranching degrees
    (Real.sqrt (‖ζ⁻¹‖ / 2)) (Real.sqrt cΓ / ρ) (c₁ / cΓ))
    (show (fun i => d i + 2) = f from funext hd)
  rw [hcount]
  have hprod (R : ℕ → ℝ) :
      (∏ i, Function.update (fun _ : Fin (r + 1) => N) root R i (f i)) =
        R (f root) * ∏ i ∈ Finset.univ.erase root, N (f i) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i => Function.update (fun _ : Fin (r + 1) => N) root R i (f i))
      (Finset.mem_univ root), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hprod P₀, hprod P]
  simp only [P, P₀, (hf root).1, ite_true, a, div_self hρ.ne', one_mul]
  ring

/-- Arity, marked slot and vector of complete input degrees. -/
abbrev HmsosSampledSourceBranchIndex :=
  Σ r : ℕ, Σ _ : Fin (r + 2), Fin (r + 2) → ℕ

/-- Retained occurrence and color sector with an outgoing source coordinate. -/
abbrev HmsosSampledSourceOutgoingFiber (z : HmsosSampledSourceBranchIndex) :=
  SourceRGBilinearOutgoingSector (r := z.1 + 1) z.2.2 × SourceRGRawSourceIndex

/-- The signed uncentered outgoing series on complete even degrees. -/
@[expose] noncomputable def hmsosSampledSourceUncenteredBranchSeriesTerm
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (κ ρ s : ℝ) (V U : SourceRGRawKernel)
    (z : Σ z : HmsosSampledSourceBranchIndex, HmsosSampledSourceOutgoingFiber z) : ℂ :=
  if ∀ l, 2 ≤ z.1.2.2 l ∧ Even (z.1.2.2 l) then
    hmsosSampledSourceUncenteredBranchTerm g ζ κ ρ s V U z.1.2.2 z.1.2.1 z.2.1 z.2.2
  else 0

set_option backward.isDefEq.respectTransparency false in
/-- The degree budget for the single marked input and the actual 
ordinary endpoint bound give a summable outgoing series. The prefactor
precedes the member, the shell and the marked input
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceUncenteredBranchSeries_of_degreeMass {κ : ℝ} (hκ : 0 < κ) :
    ∃ B > 0,
    ∀ {D : AdaptedInfraredCutoffData} {κFlow ρFlow K ρ c₁ cΓ A : ℝ}
      (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow),
    O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ 1 / 32 →
    0 < ρ → 16 * Real.sqrt cΓ ≤ ρ → (c₁ / cΓ) * (A * O.dBeta) ≤ 1 / 2 →
    ∀ (j : ℕ) (U : SourceRGRawKernel),
    let s := infraredScale D.shell j
    let g := sourceRGPairing D O.normalizedShells j
    let ζ := O.prescribedHistory.normalization j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    let mass (n : ℕ) := sourceRGChildMassTerm True (0 : Fin (n + 2)) κ s 0 U
    let P (n : ℕ) := if 2 ≤ n then
      s * (((ρ * Real.sqrt s) ^ (n - 2 + 2) / ((n - 2 + 2).factorial : ℝ)) *
        ∑' y, mass (n - 2) y) else 0
    JetKernelTreeShellControl g κ s c₁ cΓ → V.FiniteAt κ ρ s →
    (V.normAt κ ρ s).toReal ≤ A * O.dBeta → (∀ n, Summable (mass n)) → Summable P →
    let T := hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V.value U
    Summable (fun z => ‖T z‖) ∧ (∑' z, ‖T z‖) ≤
      (2 * B * (c₁ / cΓ) * A) * O.dBeta * ∑' n, P n := by
  obtain ⟨B, hB, hblock⟩ := hmsosSampledSourceUncenteredBranchBlock_of_degreeMass hκ
  refine ⟨B, hB, ?_⟩
  intro D κFlow ρFlow K ρ c₁ cΓ A O hCausal hNorm hNormSmall hρ hDegree hSmall j U
    s g ζ V mass P G hV hVbound hm hP T
  have hlam := div_nonneg G.line_pos.le G.gram_pos.le
  have hP₀ n : 0 ≤ P n := by
    unfold P
    split
    · have hmass : 0 ≤ ∑' y, mass (n - 2) y := tsum_nonneg fun y => by
        unfold mass sourceRGChildMassTerm jetPositionWeight
        simp only [ite_true]
        positivity
      positivity [G.scale_pos]
    · exact le_rfl
  refine hmsosSampledOneSourceBranchingSum_of_countedFiberMass O hCausal hNorm hNormSmall hρ hDegree
    hlam hB.le hSmall j P hP₀ hP hV hVbound HmsosSampledSourceOutgoingFiber
    (fun z u => T ⟨z, u⟩) ?_
  intro z
  by_cases hz : ∀ l, 2 ≤ z.2.2 l ∧ Even (z.2.2 l)
  · have he (u : HmsosSampledSourceOutgoingFiber z) :
        T ⟨z, u⟩ = hmsosSampledSourceUncenteredBranchTerm g ζ κ ρ s V.value U
          z.2.2 z.2.1 u.1 u.2 := if_pos hz
    simp_rw [he]
    exact hblock G hρ ζ V U hV hm z.2.2 z.2.1 hz
  · have hn : 0 ≤ jetKernelOneStepCountedBranching z.2.2
        (ρ / ρ * Real.sqrt (‖ζ⁻¹‖ / 2)) (Real.sqrt cΓ / ρ) (c₁ / cΓ) := by
      unfold jetKernelOneStepCountedBranching
      positivity
    have hf (l : Fin (z.1 + 2)) :
        0 ≤ Function.update (fun _ : Fin (z.1 + 2) => V.oneStepInputDegreeMass κ ρ s)
          z.2.1 P l (z.2.2 l) := by
      by_cases hl : l = z.2.1
      · subst l
        rw [Function.update_self]
        exact hP₀ _
      · rw [Function.update_of_ne hl]
        exact V.oneStepInputDegreeMass_nonneg κ ρ s _
    simp only [T, hmsosSampledSourceUncenteredBranchSeriesTerm, ite_eq_right hz,
      norm_zero, summable_zero, tsum_zero, true_and]
    exact mul_nonneg hB.le (mul_nonneg hn (Finset.prod_nonneg fun l _ => hf l))

/-- A unit local bilinear contact has outgoing mass of order dBeta at
the actual causal shell. Its degree budget is supported at degree two
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceContactRemainder_of_budget {κ : ℝ} (hκ : 0 < κ) :
    ∃ B > 0,
    ∀ {D : AdaptedInfraredCutoffData} {κFlow ρFlow K ρ c₁ cΓ A : ℝ}
      (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow),
    O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ 1 / 32 →
    0 < ρ → 16 * Real.sqrt cΓ ≤ ρ → (c₁ / cΓ) * (A * O.dBeta) ≤ 1 / 2 →
    ∀ (j : ℕ) (α : Fin 2 → JetLeg), jetWordOrder α = 0 →
    let s := infraredScale D.shell j
    let g := sourceRGPairing D O.normalizedShells j
    let ζ := O.prescribedHistory.normalization j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    JetKernelTreeShellControl g κ s c₁ cΓ → V.FiniteAt κ ρ s →
    (V.normAt κ ρ s).toReal ≤ A * O.dBeta →
    let T := hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V.value
      (sourceRGRawContactColumn α)
    Summable (fun z => ‖T z‖) ∧ (∑' z, ‖T z‖) ≤
      (B * (c₁ / cΓ) * A * ρ ^ 2) * O.dBeta := by
  obtain ⟨B, hB, hseries⟩ := hmsosSampledSourceUncenteredBranchSeries_of_degreeMass hκ
  refine ⟨B, hB, ?_⟩
  intro D κFlow ρFlow K ρ c₁ cΓ A O hCausal hNorm hNormSmall hρ hDegree hSmall j α hα
    s g ζ V G hV hVbound T
  let U := sourceRGRawContactColumn α
  let mass (n : ℕ) := sourceRGChildMassTerm True (0 : Fin (n + 2)) κ s 0 U
  let P (n : ℕ) := if 2 ≤ n then
    s * (((ρ * Real.sqrt s) ^ (n - 2 + 2) / ((n - 2 + 2).factorial : ℝ)) *
      ∑' y, mass (n - 2) y) else 0
  have hm n : Summable (mass n) :=
    (sourceRGRawContactColumn_degreeMass (κ := κ) (ρ := ρ) G.scale_pos α hα n).1
  have hP (n : ℕ) : P n = if n = 2 then ρ ^ 2 / 2 else 0 := by
    by_cases hn : 2 ≤ n
    · have he : n - 2 = 0 ↔ n = 2 := by omega
      simpa only [P, ite_eq_left hn, he] using
        (sourceRGRawContactColumn_degreeMass (κ := κ) (ρ := ρ) G.scale_pos α hα (n - 2)).2
    · have hne : n ≠ 2 := by omega
      simp [P, hn, hne]
  have hPs : Summable P := summable_of_ne_finset_zero (s := {2}) fun n hn => by
    rw [hP, ite_eq_right (fun h => hn (Finset.mem_singleton.mpr h))]
  obtain ⟨hs, hb⟩ := hseries O hCausal hNorm hNormSmall hρ hDegree hSmall j U G hV hVbound hm hPs
  change (∑' z, ‖T z‖) ≤ _ * ∑' n, P n at hb
  refine ⟨hs, hb.trans_eq ?_⟩
  rw [tsum_congr hP, tsum_ite_eq]
  ring

/-- A nonmarginal unit coordinate has outgoing mass of order dBeta
at the actual causal shell. Its full anchored marked degree mass is
paid for by the incoming coordinate weight
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceNonmarginalRemainder_of_budget {κ : ℝ} (hκ : 0 < κ) :
    ∃ B > 0,
    ∀ {D : AdaptedInfraredCutoffData} {κFlow ρFlow K ρ c₁ cΓ A : ℝ}
      (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow),
    O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ 1 / 32 →
    0 < ρ → 16 * Real.sqrt cΓ ≤ ρ → (c₁ / cΓ) * (A * O.dBeta) ≤ 1 / 2 →
    ∀ (j : ℕ) (i : SourceRGRawSourceIndex), i.1 + jetWordOrder i.2.1 ≠ 0 →
    let s := infraredScale D.shell j
    let g := sourceRGPairing D O.normalizedShells j
    let ζ := O.prescribedHistory.normalization j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    JetKernelTreeShellControl g κ s c₁ cΓ → V.FiniteAt κ ρ s →
    (V.normAt κ ρ s).toReal ≤ A * O.dBeta →
    let T := hmsosSampledSourceUncenteredBranchSeriesTerm g ζ κ ρ s V.value
      (sourceRGRawWeightedCoordinateKernel κ ρ s i)
    Summable (fun z => ‖T z‖) ∧ (∑' z, ‖T z‖) ≤
      (2 * B * (c₁ / cΓ) * A) * O.dBeta := by
  obtain ⟨B, hB, hseries⟩ := hmsosSampledSourceUncenteredBranchSeries_of_degreeMass hκ
  refine ⟨B, hB, ?_⟩
  intro D κFlow ρFlow K ρ c₁ cΓ A O hCausal hNorm hNormSmall hρ hDegree hSmall j i hi
    s g ζ V G hV hVbound T
  let U := sourceRGRawWeightedCoordinateKernel κ ρ s i
  let mass (n : ℕ) := sourceRGChildMassTerm True (0 : Fin (n + 2)) κ s 0 U
  let P (n : ℕ) := if 2 ≤ n then
    s * (((ρ * Real.sqrt s) ^ (n - 2 + 2) / ((n - 2 + 2).factorial : ℝ)) *
      ∑' y, mass (n - 2) y) else 0
  let Q (n : ℕ) : ℝ := if n = 2 * i.1 + 2 then 1 else 0
  have hm n := sourceRGRawWeightedCoordinateKernel_localDegreeMass
    (κ := κ) hρ G.scale_pos i n
  have hP (n : ℕ) : 0 ≤ P n := by
    unfold P
    split
    · have hm₀ : 0 ≤ ∑' y, mass (n - 2) y := tsum_nonneg fun y => by
        unfold mass sourceRGChildMassTerm jetPositionWeight
        simp only [ite_true]
        positivity
      positivity [G.scale_pos]
    · exact le_rfl
  have hPQ (n : ℕ) : P n ≤ Q n := by
    by_cases hn : 2 ≤ n
    · have he : n - 2 = 2 * i.1 ↔ n = 2 * i.1 + 2 := by omega
      simpa only [P, Q, ite_eq_left hn, ite_eq_right hi, one_mul, he, mul_assoc]
        using (hm (n - 2)).2
    · exact (le_of_eq (ite_eq_right hn)).trans (by unfold Q; split <;> norm_num)
  have hQ : Summable Q := summable_of_ne_finset_zero (s := {2 * i.1 + 2}) fun n hn =>
    ite_eq_right (fun h => hn (Finset.mem_singleton.mpr h))
  have hPs := hQ.of_nonneg_of_le hP hPQ
  have hPsum : ∑' n, P n ≤ 1 :=
    (hPs.tsum_le_tsum hPQ hQ).trans_eq (tsum_ite_eq _ _)
  obtain ⟨hs, hb⟩ := hseries O hCausal hNorm hNormSmall hρ hDegree hSmall j U G hV hVbound
    (fun n => (hm n).1) hPs
  have hA : 0 ≤ A * O.dBeta := (ENNReal.toReal_nonneg).trans hVbound
  have hfactor : 0 ≤ (2 * B * (c₁ / cΓ) * A) * O.dBeta := by
    rw [mul_assoc]
    exact mul_nonneg (by positivity [G.line_pos, G.gram_pos]) hA
  exact ⟨hs, hb.trans (mul_le_of_le_one_right hfactor hPsum)⟩

end TiltedIsing.Impl.RG
