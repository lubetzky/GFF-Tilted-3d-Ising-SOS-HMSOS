-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarWord
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkAllScales
import Mathlib.Tactic

/-! # Planar full-degree reserve on the closed comparison disc -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped NNReal ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Use the same colour-dependent leg phases as the signed sampled
source endpoint. The colour convention treats the black leg with the
inverse phase (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledFiniteMixed_liftPhase
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (z : Σ f : {n : ℕ // 2 ≤ n}, Fin f.val → JetLeg × (ℤ × ℤ)) : ℂ :=
  ∏ v, (if (z.2 v).1.1.val % 2 = 0 then (τ (infraredLabelFlavor (z.2 v).1.1))⁻¹
    else τ (infraredLabelFlavor (z.2 v).1.1)) (z.2 v).2

theorem hmsosSampledFiniteMixed_liftPhase_norm
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ a x, ‖τ a x‖ = 1)
    (z : Σ f : {n : ℕ // 2 ≤ n}, Fin f.val → JetLeg × (ℤ × ℤ)) :
    ‖hmsosSampledFiniteMixed_liftPhase τ z‖ = 1 := by
  rw [hmsosSampledFiniteMixed_liftPhase, norm_prod]
  apply Finset.prod_eq_one
  intro v _
  split_ifs <;> simp [hτ]

/-- The omitted planar degree mass pays a winding factor before the
next contraction. The exponent is the actual first omitted total
degree, even when some of those legs would be contracted away
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledFiniteMixed_degreeReserve_le_winding
    {η N s : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 4 / 5) {d : ℕ}
    (hN : 1 ≤ N) (hd : N ≤ d) (hs' : s ≤ 1) :
    η ^ (2 * d + 1) ≤ Real.exp (-(Real.log (5 / 4 : ℝ)) * Real.sqrt (N * s)) := by
  have hsN : N * s ≤ N := by nlinarith only [mul_nonneg (show 0 ≤ N by linarith) (sub_nonneg.mpr hs')]
  have hroot : Real.sqrt (N * s) ≤ N := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by linarith, hsN.trans ?_⟩
    nlinarith only [mul_nonneg (show 0 ≤ N by linarith) (sub_nonneg.mpr hN)]
  calc
    _ ≤ (4 / 5 : ℝ) ^ (2 * d + 1) := pow_le_pow_left₀ hη hη' _
    _ = Real.exp (-(Real.log (5 / 4 : ℝ)) * (2 * d + 1 : ℕ)) := by
      rw [mul_comm (-(Real.log (5 / 4 : ℝ))), Real.exp_nat_mul, Real.exp_neg,
        Real.exp_log (by norm_num : (0 : ℝ) < 5 / 4)]
      norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (hroot.trans (hd.trans (by push_cast; linarith))) (neg_nonpos.mpr (Real.log_nonneg (by norm_num))))

set_option backward.isDefEq.respectTransparency false in
/-- Consume the analytic and fixed-order word outputs of
`sourceRGSourceFieldDifference_allScales_of_markedNorm_and_countedBudgets`
at the wider degree weight. This bounds the actual signed planar
reference in the finite chart, and the all-degree omitted inputs
separately in the receiving norm. The closed comparison disc is
contained in the open planar disc by the strict radius guard
(the proof of Theorem 5.34 [`thm:bulk-source-functional`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledFiniteMixed_planarReserves_of_fixedMarkGrowth
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    {ρ κ : ℝ} (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ)
    {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 4 / 5)
    {growth B R dmax : ℝ} (hg : 0 ≤ growth) (hg' : growth ≤ (2 : ℝ) ^ (1 / 4 : ℝ))
    (hB : 0 ≤ B) (hR : 0 < R) (hdmax : D.shell.dStar.val ≤ dmax)
    (r : Finset CoefficientRgEdge → NNReal) (hr : ∀ E, 0 < r E)
    (hpack : ∀ E, (E.card : ℝ) * (r E : ℝ) ≤ R / 2)
    (hAnalytic : ∀ j (E : Finset CoefficientRgEdge) n a x, ∃ p,
      HasFPowerSeriesOnBall (𝕜 := ℂ) (fun z : CoefficientRgFiniteSource E =>
        sourceRGSourceFieldDifference D shells H V₀
          (coefficientRgFirstStepSourceField kernel D.shell.p) j z n a x) p 0 (r E))
    (hGrowth : ∀ j {m : ℕ}, m ≠ 0 → ∀ (E : Finset CoefficientRgEdge) (e : Fin m → E),
      let f := sourceRGFixedMarkWordRow D shells H V₀ kernel j κ ρ e
      Summable f ∧ (∑' z, f z) * R ^ m ≤ growth ^ j * B)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ a x, ‖τ a x‖ = 1)
    (j d : ℕ) (N : ℝ) (hN : 1 ≤ N) (hd : N ≤ d) (hs₁ : infraredScale D.shell j ≤ 1)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (rClosed : ℝ) (hClosed : ‖A‖ ≤ rClosed) (hrClosed : rClosed < r E) :
    let s := infraredScale D.shell j
    let Y := Σ f : {n : ℕ // 2 ≤ n}, Fin f.val → JetLeg × Q[Γ]
    let χ := hmsosSampledFiniteMixed_liftPhase τ
    let F (r' : ℝ) (q : Y) :=
      ∑' z : hmsosSampledShell_projectRunningWord Γ ⁻¹' {q}, χ z.val *
        hmsosSampledShell_runningChild D shells H V₀ kernel j z.val.1.val r' A z.val.2
    let W (q : Y) := finiteVolumeJetBBFPositionWeight Γ κ s (fun i => (q.2 i).2)
    let tail (q : Y) := if 2 * d < q.1.val then W q * ‖F (η * ρ) q‖ else 0
    let P (q : HmsosSampledShellAbsoluteWord Γ d) :=
      hmsosSampledFiniteMixed_planarWord D shells H V₀ kernel j A Γ χ
        (hmsosSampledFiniteMixed_toQuotientWord Γ q)
    let planarBound := 2 * (dmax * B) * dyadicWeight (3 / 4) j
    (∑ q, hmsosSampledFiniteMixed_spatialWeight Γ κ (η * ρ) s q * ‖P q‖) ≤ planarBound ∧
    Summable tail ∧ (∑' q, tail q) ≤
      planarBound * Real.exp (-(Real.log (5 / 4 : ℝ)) * Real.sqrt (N * s)) := by
  intro s Y χ F W tail P planarBound
  have hη₁ : η ≤ 1 := hη'.trans (by norm_num)
  have ha := hmsosSampledShell_periodizedRunningMass_of_fixedMarkGrowth D shells H V₀ kernel
    hρ hκ hg hg' hB hR (fun E => r E) (fun E => by exact_mod_cast hr E) hpack
  obtain ⟨_, _, hF, hMass⟩ := ha
    (fun k Q z => by
      obtain ⟨p, hp⟩ := hAnalytic k Q z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)
      refine ⟨p, ?_⟩
      simpa only [ENNReal.ofReal_coe_nnreal] using hp)
    (fun k m hm e => by
      let T := coefficientRgSourceTupleSupport e
      let eT (i : Fin m) : T := ⟨e i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      obtain ⟨hSum, hBound⟩ := hGrowth k hm.ne' T eT
      refine ⟨?_, ?_⟩
      · change Summable (fun z => sourceRGFixedMarkWordRow D shells H V₀ kernel k κ ρ eT z)
        exact hSum
      · simpa only [sourceRGFixedMarkWordRow, sourceRGFixedMarkWordWeight,
          sourceRGFixedMarkOutgoingWeight, eT, coefficientRgSourceTupleReadout, Function.comp_apply]
          using hBound)
    j E A (hClosed.trans_lt hrClosed) Γ χ (hmsosSampledFiniteMixed_liftPhase_norm τ hτ)
  have hmass : (∑' q, W q * ‖F ρ q‖) ≤ planarBound := by
    apply hMass.trans
    dsimp only [planarBound]
    have hj : 0 ≤ dyadicWeight (3 / 4) j := Real.exp_nonneg _
    gcongr
  refine ⟨(hmsosSampledFiniteMixed_planarMass_le D shells H V₀ kernel j A Γ κ ρ
    hρ hη hη₁ χ hF).trans hmass, ?_⟩
  obtain ⟨htail, htailMass⟩ := hmsosSampledShell_periodizedRunning_degreeTail_le
    D shells H V₀ kernel j A Γ ρ κ hη hη₁ χ d hF
  refine ⟨htail, htailMass.trans ?_⟩
  rw [mul_comm planarBound]
  exact mul_le_mul (hmsosSampledFiniteMixed_degreeReserve_le_winding hη hη' hN hd hs₁) hmass
    (tsum_nonneg (fun q => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))) (Real.exp_pos _).le

end TiltedIsing.Impl.Transfer

end
