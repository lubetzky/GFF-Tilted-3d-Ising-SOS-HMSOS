-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalComplete
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalDegreeMass
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceBranchingSum
import Mathlib.Tactic

/-! # Summed local branching with the sampled ordinary input -/

public section

namespace TiltedIsing.Impl.RG

open scoped Classical

/-- A local readout from one signed retained selection, color and
position tuple, on the complete input degrees recorded by `d`. -/
abbrev SourceRGRawLocalFiber {r : ℕ} (d : Fin (r + 1) → ℕ) :=
  (Σ e : {e // e ∈ sourceRGRawLocalRetained d},
    Σ S : JetKernelOneStepSelections (fun i => d i + 2) e.val,
      JetKernelOneStepColorFiber d e.val S) × (Fin 2 → ℤ × ℤ)

/-- The exact local term with one marked child and all other children
from the same ordinary kernel. The field normalization and connected
arity factorial are part of the summand. -/
@[expose] noncomputable def sourceRGRawLocalFiberTerm
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (V U : SourceRGRawKernel) {r : ℕ} (d : Fin (r + 1) → ℕ)
    (root : Fin (r + 1)) (w w' : Fin 2) (v : SourceRGRawLocalFiber d) : ℂ :=
  ((r + 1).factorial : ℂ)⁻¹ * (ζ⁻¹ * sourceRGRawColorContraction g (r + 1)
    (jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d v.1.1.val v.1.2.1 v.1.2.2)
    (Function.update (fun _ => V) root U) 2
    ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)] v.2)

/-- The disjoint sum of all local branching fibers. The retained
selection, color, and output positions within a fiber are unchanged. -/
abbrev SourceRGRawLocalSeriesIndex :=
  Σ z : (Σ r : ℕ, Σ _ : Fin (r + 2), Fin (r + 2) → ℕ),
    SourceRGRawLocalFiber (fun i => z.2.2 i - 2)

/-- Local summand on the full set of degrees. Invalid complete
degrees have an empty physical contribution. -/
@[expose] noncomputable def sourceRGRawLocalSeriesTerm
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (ζ : ℂ)
    (V U : SourceRGRawKernel) (w w' : Fin 2) (v : SourceRGRawLocalSeriesIndex) : ℂ :=
  if ∀ i, 2 ≤ v.1.2.2 i ∧ Even (v.1.2.2 i) then
    sourceRGRawLocalFiberTerm g ζ V U (fun i => v.1.2.2 i - 2) v.1.2.1 w w' v.2
  else 0

/-- At one sampled shell the absolute local series over complete degrees,
marked slots, colors, positions and arities pays a single ordinary 
endpoint. The shell scale in the local count stays available to pay
the engineering factor in the marked column (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceLocalSeries_of_markedDegreeMass
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow K κ ρ c₁ cΓ M : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hcausal : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32) (j : ℕ)
    (hρ : 0 < ρ) (hdegree : 16 * Real.sqrt cΓ ≤ ρ)
    (hsmall : (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2) :
    let s := infraredScale D.shell j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    JetKernelTreeShellControl g κ s c₁ cΓ →
    V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
    ∀ (U : SourceRGRawKernel) (w w' : Fin 2),
      let mass (n : ℕ) := sourceRGChildMassTerm True (0 : Fin (n + 2)) κ s 0 U
      (∀ n, Summable (mass n)) →
      let P (n : ℕ) := if 2 ≤ n then
        ((ρ * Real.sqrt s) ^ (n - 2 + 2) / ((n - 2 + 2).factorial : ℝ)) * ∑' y, mass (n - 2) y
        else 0
      Summable P →
      let T := sourceRGRawLocalSeriesTerm g ζ V.value U w w'
      Summable (fun v => ‖T v‖) ∧
        (∑' v, ‖T v‖) ≤ (2 * (c₁ / cΓ) * M / ρ ^ 2) * O.dBeta * (s * ∑' n, P n) := by
  intro s ζ g V G hV hVbound U w w' mass hm P hP T
  let I := Σ r : ℕ, Σ _ : Fin (r + 2), Fin (r + 2) → ℕ
  let X (z : I) := SourceRGRawLocalFiber (fun i => z.2.2 i - 2)
  have hP₀ n : 0 ≤ P n := by
    dsimp only [P]
    split_ifs
    · apply mul_nonneg (by positivity)
      apply tsum_nonneg
      intro y
      simp only [mass, sourceRGChildMassTerm, ite_true, jetPositionWeight]
      positivity
    · exact le_rfl
  have hs : 0 ≤ s := G.scale_pos.le
  have hlam : 0 ≤ c₁ / cΓ := div_nonneg G.line_pos.le G.gram_pos.le
  have hresult := hmsosSampledOneSourceBranchingSum_of_countedFiberMass
    O hcausal hnorm hnormSmall hρ hdegree hlam (div_nonneg G.scale_pos.le (sq_nonneg ρ))
    hsmall j P hP₀ hP hV hVbound X (fun z v => T ⟨z, v⟩)
  refine (fun ⟨hsum, hbound⟩ => ⟨hsum, hbound.trans_eq (by ring)⟩) (hresult ?_)
  intro z
  by_cases hz : ∀ i, 2 ≤ z.2.2 i ∧ Even (z.2.2 i)
  · let d (i : Fin (z.1 + 2)) := z.2.2 i - 2
    have hd i : d i + 2 = z.2.2 i := Nat.sub_add_cancel (hz i).1
    have he i : Even (d i + 2) := (hd i).symm ▸ (hz i).2
    have hblock := sourceRGRawBranchingLocalComplete_le_of_finiteAt
      G hρ V hV U d z.2.1 he ζ w w' (hm (d z.2.1))
    refine ⟨by simpa only [T, sourceRGRawLocalSeriesTerm, ite_eq_left hz, sourceRGRawLocalFiberTerm, X] using hblock.1, ?_⟩
    have hprod (i : Fin (z.1 + 2)) :
        (if i = z.2.1 then ((ρ * Real.sqrt s) ^ (d z.2.1 + 2) /
          ((d z.2.1 + 2).factorial : ℝ)) * ∑' y, mass (d z.2.1) y
         else V.oneStepInputDegreeMass κ ρ s (d i + 2)) =
        Function.update (fun _ => V.oneStepInputDegreeMass κ ρ s) z.2.1 P i (z.2.2 i) := by
      by_cases hi : i = z.2.1
      · subst i
        simp only [eq_self, ite_true, Function.update_self, P, ite_eq_left (hz _).1, d]
      · rw [ite_eq_right hi, Function.update_of_ne hi, hd]
    have hb := hblock.2
    change _ ≤ (s / ρ ^ 2) * _ * ∏ i,
      (if i = z.2.1 then ((ρ * Real.sqrt s) ^ (d z.2.1 + 2) /
        ((d z.2.1 + 2).factorial : ℝ)) * ∑' y, mass (d z.2.1) y
       else V.oneStepInputDegreeMass κ ρ s (d i + 2)) at hb
    rw [Finset.prod_congr rfl (fun i _ => hprod i)] at hb
    simp only [hd] at hb
    simpa only [T, sourceRGRawLocalSeriesTerm, ite_eq_left hz, sourceRGRawLocalFiberTerm, div_self hρ.ne', one_mul, mul_assoc] using hb
  · simp only [T, sourceRGRawLocalSeriesTerm, ite_eq_right hz, norm_zero, summable_zero, tsum_zero, true_and]
    apply mul_nonneg (by positivity)
    apply mul_nonneg
    · unfold jetKernelOneStepCountedBranching
      positivity
    · apply Finset.prod_nonneg
      intro i _
      by_cases hi : i = z.2.1
      · subst i
        rw [Function.update_self]
        exact hP₀ _
      · rw [Function.update_of_ne hi]
        exact V.oneStepInputDegreeMass_nonneg κ ρ s _

/-- A unit non-marginal coordinate supplies the local branching
column with an absolute signed series of order `dBeta`. This estimate
includes positive-order quadratic jets. A zero-jet quadratic
remainder uses the separate centered subtraction
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceLocalNonmarginalColumn_of_budget
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow K κ ρ c₁ cΓ M : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hcausal : O.FlowIsCausal) (hnorm : O.HasCausalNormalization K)
    (hnormSmall : K * O.dBeta ^ 2 ≤ 1 / 32) (j : ℕ)
    (hρ : 0 < ρ) (hdegree : 16 * Real.sqrt cΓ ≤ ρ)
    (hsmall : (c₁ / cΓ) * (M * O.dBeta) ≤ 1 / 2) :
    let s := infraredScale D.shell j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    let V := sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j
    JetKernelTreeShellControl g κ s c₁ cΓ →
    V.FiniteAt κ ρ s → (V.normAt κ ρ s).toReal ≤ M * O.dBeta →
    ∀ (i : SourceRGRawSourceIndex), i.1 + jetWordOrder i.2.1 ≠ 0 →
    ∀ w w' : Fin 2,
      let U := sourceRGRawWeightedCoordinateKernel κ ρ s i
      let T := sourceRGRawLocalSeriesTerm g ζ V.value U w w'
      Summable (fun v => ‖T v‖) ∧
        (∑' v, ‖T v‖) ≤ (2 * (c₁ / cΓ) * M / ρ ^ 2) * O.dBeta := by
  intro s ζ g V G hV hVbound i hi w w' U T
  let mass (n : ℕ) := sourceRGChildMassTerm True (0 : Fin (n + 2)) κ s 0 U
  let P (n : ℕ) := if 2 ≤ n then
    ((ρ * Real.sqrt s) ^ (n - 2 + 2) / ((n - 2 + 2).factorial : ℝ)) * ∑' y, mass (n - 2) y
    else 0
  have hM (n : ℕ) : Summable (mass n) :=
    (sourceRGRawWeightedCoordinateKernel_localDegreeMass hρ G.scale_pos i n).1
  have hP (n : ℕ) : s * P n ≤ if n = 2 * i.1 + 2 then 1 else 0 := by
    by_cases hn : 2 ≤ n
    · have he : (n - 2 = 2 * i.1) ↔ n = 2 * i.1 + 2 := by omega
      simpa only [P, ite_eq_left hn, ite_eq_right hi, one_mul, he, mul_assoc] using
        (sourceRGRawWeightedCoordinateKernel_localDegreeMass (κ := κ) hρ G.scale_pos i (n - 2)).2
    · have hne : n ≠ 2 * i.1 + 2 := by omega
      simp [P, hn, hne]
  have hP₀ (n : ℕ) : 0 ≤ P n := by
    dsimp only [P]
    split_ifs
    · apply mul_nonneg (by positivity)
      apply tsum_nonneg
      intro y
      simp only [mass, sourceRGChildMassTerm, ite_true, jetPositionWeight]
      positivity
    · exact le_rfl
  have hpoint (n : ℕ) (hne : n ≠ 2 * i.1 + 2) : P n = 0 := by
    have h := hP n
    rw [ite_eq_right hne] at h
    exact le_antisymm (nonpos_of_mul_nonpos_right h G.scale_pos) (hP₀ n)
  have hPs : Summable P :=
    summable_of_ne_finset_zero (s := {2 * i.1 + 2}) fun n hn => hpoint n (by simpa using hn)
  have hPsum : s * (∑' n, P n) ≤ 1 := by
    rw [← tsum_mul_left]
    refine (hPs.mul_left s).tsum_le_tsum hP ?_ |>.trans_eq ?_
    · exact summable_of_ne_finset_zero (s := {2 * i.1 + 2}) (fun n hn => ite_eq_right (by simpa using hn))
    · exact tsum_ite_eq _ _
  obtain ⟨hT, hmass⟩ := hmsosSampledOneSourceLocalSeries_of_markedDegreeMass
    O hcausal hnorm hnormSmall j hρ hdegree hsmall G hV hVbound U w w' hM hPs
  have hcoef : 0 ≤ (2 * (c₁ / cΓ) * M / ρ ^ 2) * O.dBeta := by
    rw [show (2 * (c₁ / cΓ) * M / ρ ^ 2) * O.dBeta =
      (2 * (c₁ / cΓ) / ρ ^ 2) * (M * O.dBeta) by ring]
    exact mul_nonneg (by positivity [G.line_pos, G.gram_pos])
      ((by positivity : 0 ≤ (V.normAt κ ρ s).toReal).trans hVbound)
  exact ⟨hT, hmass.trans (mul_le_of_le_one_right hcoef hPsum)⟩

end TiltedIsing.Impl.RG
