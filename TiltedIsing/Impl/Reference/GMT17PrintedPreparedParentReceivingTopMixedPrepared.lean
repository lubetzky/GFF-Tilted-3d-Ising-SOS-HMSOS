-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopMixedFibre
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChargePackets
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBound
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePreparedHigh
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSignedFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredWords
import Mathlib.Tactic

/-! # Receiving the first mixed branching fibre in higher degrees -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem prepared_mixedHigh_lowForm (D : InfraredShellData)
    (l : ℕ) (K : JetKernel chartCellFermi) (z : ℝ) (d : ℕ) (hd : 2 ≤ d)
    (φ : JetLowFamily (chartCellSamplingRadius D l) (2 * (d + 1))) :
    (printedPreparedReceivingRepresentative D l (K.normalize (1 + (z : ℂ)))).lowForm (2 * d) φ =
      rescaleEven z d * K.lowForm (2 * d) φ := by
  have hv : (printedPreparedReceivingRepresentative D l (K.normalize (1 + (z : ℂ)))).value
      (2 * d + 2) = (K.smul (rescaleEven z d)).value (2 * d + 2) := by
    funext α x
    rw [receivingPlaquette_value_eq_of_four_lt D l _ _ (by omega)]
    have hh : (2 * d + 2) / 2 = d + 1 := by omega
    simp only [JetKernel.normalize, JetKernel.smul, hh, rescaleEven, inv_pow,
      Complex.ofReal_add, Complex.ofReal_one]
  have hform : (printedPreparedReceivingRepresentative D l (K.normalize (1 + (z : ℂ)))).lowForm
      (2 * d) φ = (K.smul (rescaleEven z d)).lowForm (2 * d) φ := by
    simp only [JetKernel.lowForm, hv]
  exact hform.trans (JetKernel.lowForm_smul _ _ _ _)

/-- The actual chart addresses over a first positive-shell mixed branch
sum to the recursively prepared sampled child in every degree of at
least six. Both preparations act there by the outgoing field divisor.
The activities and the outgoing ratio are independently prescribed. -/
theorem printedPreparedShellOne_mixedBranch_prepared_hasSum_high (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z w' z' : ℝ), |a| < r → |w| < r → |z| ≤ 1 / 96 →
      ∀ {k : ℕ} (trees : Fin (k + 2) → Unit ⊕ ShellTree 0) (d : ℕ)
        (hd : 2 ≤ d) (q : Probe 2 (2 * (d + 1))),
      let R := printedPreparedShellOneSeed D a z
      let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
      let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
      let O := (R.insert (preparedParentPrintedQuarticKernel D 1 (w : ℂ))).contract g
      let τ : ShellTree 1 := .inr ⟨k, trees⟩
      HasSum (fun v : {v : O.Ix // printedPreparedOutputTree (printedPreparedShellOneTree D a z) v =
          .inr τ} => (printedPreparedReceivingRepresentative D 2
            ((O.term v.val).normalize (1 + (z' : ℂ)))).lowForm (2 * d) (preparedParentCellProbe D q))
        ((printedPreparedSampledChildKernel D a 1 s w' z' (.inr τ)).lowForm (2 * d)
          (preparedParentCellProbe D q)) := by
  obtain ⟨r, hr, H⟩ := printedPreparedShellOne_mixedBranch_hasSum_printed D
  refine ⟨r, hr, ?_⟩
  intro a w z w' z' ha hw hz k trees d hd q R s g O τ
  have hguard (i : Fin 2) : ‖((s i).2 : ℂ)‖ ≤ 1 / 2 := by
    fin_cases i
    · norm_num [s]
    · simp only [s, Complex.norm_real, Real.norm_eq_abs]
      exact hz.trans (by norm_num)
  have hZ (i : Fin 2) : 1 + (s i).2 ≠ 0 := by
    have h := hguard i
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    intro he
    have hh : (s i).2 = -1 := by linarith only [he]
    norm_num [hh] at h
  have hD (i : Fin 2) : dressingDefined i.val (s i).2 := by
    intro p _ he
    have h := chartDressing_norm_lower (hguard i) i.val p
    have hc : 1 + ((s i).2 : ℂ) * (cutoffLift i.val p : ℂ) = 0 := by exact_mod_cast he
    rw [hc, norm_zero] at h
    norm_num at h
  have hg (i : Fin 2) : ‖((s i).2 : ℂ)‖ < 1 := (hguard i).trans_lt (by norm_num)
  have hlast : ‖((s (Fin.last 1)).2 : ℂ)‖ < 1 := hg _
  have h := (H a w z ha hw hz trees d q).mul_left (rescaleEven z' d)
  have hrow (p : τ.Positions 1) (γ : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
      TreeWords.symbol ((τ.words a 1 s 0 p).flatMap (prepareWord z')) d γ k =
        rescaleEven z' d * τ.sampledForestSymbol D a 0 s p d γ k := by
    rw [barePrepared_highSymbol z' _ hd]
    apply congrArg (rescaleEven z' d * ·)
    exact ((τ.sampledForestSymbol_eq D a 0 s hlast p d γ k).trans
      ((τ.signedForestSymbol_eq_folded a 1 s hlast p d γ k).trans
        (τ.foldedParentSymbol_eq_words a 1 s hlast p d γ k))).symm
  have hL := printedPreparedSampledMixedBranch_lowForm_eq_printedFibre D a s hZ hD trees
    (fun i => by cases trees i <;> trivial) rfl hg w' z' d q (Or.inl (by omega))
  change (printedPreparedSampledChildKernel D a 1 s w' z' (.inr τ)).lowForm (2 * d)
      (preparedParentCellProbe D q) =
    printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
    ∑' p : τ.Positions 1, torusPairing (preparedParentChargeProbe q γ)
      (TreeWords.symbol ((τ.words a 1 s 0 p).flatMap (prepareWord z')) d γ) at hL
  have hV : (printedPreparedSampledChildKernel D a 1 s w' z' (.inr τ)).lowForm (2 * d)
      (preparedParentCellProbe D q) =
      rescaleEven z' d * (printedPreparedFibreFactor (2 * (d + 1)) *
        preparedParentSampledForestFibre D a 0 s d q (.inr τ)) := by
    have hPair (p : τ.Positions 1) (γ : Fin (2 * (d + 1)) → Fin 4) :
        torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol ((τ.words a 1 s 0 p).flatMap (prepareWord z')) d γ) =
        rescaleEven z' d * torusPairing (preparedParentChargeProbe q γ)
          (τ.sampledForestSymbol D a 0 s p d γ) := by
      rw [funext (hrow p γ)]
      exact torusPairing_const_mul (n := 2 * d + 1) (preparedParentChargeProbe q γ)
        (rescaleEven z' d) _
    rw [hL]
    simp only [hPair, tsum_mul_left, ← Finset.mul_sum, preparedParentSampledForestFibre]
    rw [mul_left_comm]
  rw [hV]
  exact h.congr_fun fun v => (prepared_mixedHigh_lowForm D 2 (O.term v.val) z' d hd
    (preparedParentCellProbe D q))

end TiltedIsing.Impl.Reference.GMT17Printed
