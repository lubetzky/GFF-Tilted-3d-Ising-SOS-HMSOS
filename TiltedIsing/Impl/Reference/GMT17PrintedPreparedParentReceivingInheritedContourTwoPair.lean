-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairAddress
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairPrinted
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourCap
import TiltedIsing.Impl.Reference.GMT17PrintedDressingDomain
import Mathlib.Tactic

/-! # Reassembly of the complete inherited two-pair contour fibre -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The chart-to-printed comparison still needed for the mixed path.
It matches the actual prepared input at each chart address with the
printed top pair followed by a positive-shell pair on the same fields. -/
@[expose] def PrintedPreparedContourMixedTwoPairComparison (D : InfraredShellData)
    (a w z : ℝ) (e : BareEndpoint) (d : ℕ) (q : Probe 2 (2 * (d + 1))) : Prop :=
  let R := printedPreparedShellOneSeed D a z
  let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
  let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
  let P := contractFastChildren 0 0 (fun _ : Fin 1 => e.words a 0)
  let M := contractFastChildren 1 z
    (fun _ : Fin 1 => (P.filter (fun N => N.1 == d + 1)).flatMap (prepareWord z))
  (∑ j : PrintedPreparedBareUnarySector e (d + 1),
    ∑ i : PrintedPreparedContourReceivingOnePair d,
      (JetKernel.oneStepCanonicalSelf g i.val (R.term (.inr (.inl (j.val, e))))).lowForm
        (2 * d) (preparedParentCellProbe D q)) =
    printedPreparedFibreFactor (2 * (d + 1)) *
      ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        torusPairing (preparedParentChargeProbe q γ) (M.symbol d γ)

/-- With the mixed path identified on the common test, the two positive-shell
pairs and the all-slow carry assemble into the complete printed fibre. -/
theorem printedPreparedShellOneContour_output_hasSum_twoPair_of_mixed (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z : ℝ), |a| < r → |z| ≤ 1 / 96 →
      ∀ (e : BareEndpoint) (d : ℕ), d + 2 = e.degree → ∀ q : Probe 2 (2 * (d + 1)),
        PrintedPreparedContourMixedTwoPairComparison D a w z e d q →
        let R := printedPreparedShellOneSeed D a z
        let τ : ShellTree 0 := ⟨0, fun _ => e⟩
        let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
        let K := preparedParentPrintedQuarticKernel D 1 (w : ℂ)
        let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
        let O := (R.insert K).contract g
        HasSum (fun i :
          {i : O.Ix // printedPreparedOutputTree (printedPreparedShellOneTree D a z) i = .inr (.inl τ)} =>
            (O.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
          (printedPreparedFibreFactor (2 * (d + 1)) * preparedParentSampledForestFibre D a 0 s d q (.inr (.inl τ))) := by
  obtain ⟨r, hr, H⟩ := printedPreparedShellOneBareFibre_hasSum D
  refine ⟨r, hr, ?_⟩
  intro a w z ha hz e d hd q hMixed R τ s K g O
  have hZpos (i : Fin 2) : 0 < 1 + (s i).2 := by
    fin_cases i
    · change (0 : ℝ) < 1 + 0
      norm_num
    · change 0 < 1 + z
      linarith [(abs_le.mp hz).1]
  have hz₁ : ‖((s (Fin.last 1)).2 : ℂ)‖ < 1 := by
    change ‖(z : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hz.trans_lt (by norm_num)
  have hLast : (s (Fin.last 1)).2 = z := rfl
  have hHist : s ∘ Fin.castSucc = fun _ : Fin 1 => (bareCoordinate a, 0) := by
    funext i
    rw [Fin.eq_zero i]
    rfl
  have hcarry := printedPreparedOutputTree_inheritedCarry_hasSum_of_childFibre D a 0 s R
    (printedPreparedShellOneTree D a z) τ d q
    (by simpa only [hHist, hLast] using H a z ha hz e d q.atPreviousPositive)
  have hp := preparedInheritedUnary_sampledForestFibre_eq_add D a s
    (fun i => (hZpos i).ne') (fun i k _ => (dressedDenominator_pos_of_positive_divisor (hZpos i) k).ne')
    hz₁ τ d q
  let child := printedPreparedShellOneTree D a z
  let I := {i : R.Ix // child i = τ}
  let E := inheritedUnaryAddressEquiv child τ
  let F (i : {i : O.Ix // printedPreparedOutputTree child i = .inr (.inl τ)}) :=
    (O.term i.val).lowForm (2 * d) (preparedParentCellProbe D q)
  let p₀ : τ.Positions 0 := ((), fun i => Fin.elim0 i)
  have hp₀ (p : τ.Positions 0) : p = p₀ := by
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · funext i
      exact Fin.elim0 i
  let N := 2 * (d + 1)
  let M : WeightedWord :=
    ⟨e.degree, ⟨rescaleEven z e.degree * e.activity a, fun i => bareFieldAt (e.sites i)⟩⟩
  let P := contractFastChildren 0 0 (fun _ : Fin 1 => e.words a 0)
  let Fast := contractFastWords 1 z (fun _ : Fin 1 => M)
  let Mixed := contractFastChildren 1 z
    (fun _ : Fin 1 => (P.filter (fun N => N.1 == d + 1)).flatMap (prepareWord z))
  let test (V : TreeWords) (γ : Fin N → Fin 4) :=
    torusPairing (preparedParentChargeProbe q γ) (V.symbol d γ)
  have hPrinted : (∑ γ : Fin N → Fin 4, ∑' p : τ.Positions 0,
      test (preparedInheritedUnaryFastWords a s τ p) γ) =
      ((∑ γ : Fin N → Fin 4, test Fast γ) + ∑ γ : Fin N → Fin 4, test Mixed γ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro γ _
    rw [tsum_eq_single p₀ (fun p hp => (hp (hp₀ p)).elim)]
    have h : (preparedInheritedUnaryFastWords a s τ p₀).symbol d γ =
        fun k => Fast.symbol d γ k + Mixed.symbol d γ k :=
      funext (preparedInheritedContour_fastSymbol_twoPair_split a w z e d hd p₀ γ)
    change torusPairing (preparedParentChargeProbe q γ)
      ((preparedInheritedUnaryFastWords a s τ p₀).symbol d γ) = _
    rw [h]
    exact torusPairing_add_continuous (preparedParentChargeProbe q γ) _ _
      (Fast.continuous_symbol d γ) (Mixed.continuous_symbol d γ)
  have hfast := printedPreparedShellOneContour_inheritedFast_hasSum_twoPair D a z e d hd g q
  have hRaw := printedPreparedContour_sum_rawSector_printedFast D a w z
    (hz.trans (by norm_num : (1 / 96 : ℝ) ≤ 1 / 2)) e d (by omega) q
  have hFastValue := congrArg₂ (· + ·) hRaw hMixed
  rw [← mul_add, ← hPrinted] at hFastValue
  let row (v : JetKernelOneStepCanonicalSelfIndex × I) :=
    (O.term (.inr (.inl (v.1, .inr v.2.val)))).lowForm (2 * d) (preparedParentCellProbe D q)
  have hfast' := Eq.mp (congrArg (HasSum row) hFastValue) hfast
  have hsum := HasSum.sum (f := F ∘ E) hcarry hfast'
  change HasSum F _
  rw [hp, mul_add]
  exact (E.hasSum_iff (f := F)).mp hsum

end TiltedIsing.Impl.Reference.GMT17Printed
