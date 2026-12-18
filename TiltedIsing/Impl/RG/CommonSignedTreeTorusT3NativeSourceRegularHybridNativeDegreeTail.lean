-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeWeightedArity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeCoefficientLift
import TiltedIsing.Impl.RG.CoefficientRgSourcePackedVacuumMajorant
import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumPhysicalTail
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkWordMajorants
import Mathlib.Tactic

/-! # Omitted complete degrees of the native vacuum scalar

Port of `HmsosFiniteSourceCertificate.planarVacuumDegreeTail_uniform` to one native trajectory `T`, one
shell `j` and one support `E`. The canonical proof reads its constants from the certificate
(the wide calculus, the reserve and the frame); here they are the premises of the native
`(5/4)^degree`-weighted arity bound `runningVacuumTaylorRows_weighted_le_of_fixedMarkBudgets`,
and the source disc on which the native field difference is analytic. The evaluation step is the
canonical `certifiedVacuum_eval_omitted` (generic in the base rows; a local private copy,
`nativeVacuum_eval_omitted`, with its helper `nativeVacuum_degree_loss`), the vanishing of the empty
readout is `runningVacuumTerm_zero`, and the analyticity of each vacuum term is copied from the
canonical proof.

The certificate-level uniformity (the threshold `βTail`, the constant `Ctail` and the dyadic
damping `dyadicWeight (3/4) j`) is the canonical bookkeeping of `Cmark`; here the bound is
stated with `Cmark` itself.
-/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Classical Lozenge Transfer
open scoped ENNReal NNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- Local copy of the private canonical `certifiedVacuum_degree_loss`. -/
private theorem nativeVacuum_degree_loss {r d : ℕ} (f : Fin (r + 1) → ℕ)
    (hf : ∃ i, 2 * d < f i + 2) :
    1 ≤ (4 / 5 : ℝ) ^ (2 * d + 1) * ∏ i, (5 / 4 : ℝ) ^ (f i + 2) := by
  obtain ⟨i, hi⟩ := hf
  have hn := (Nat.succ_le_of_lt hi).trans
    (Finset.single_le_sum (fun k _ => Nat.zero_le (f k + 2)) (Finset.mem_univ i))
  rw [Finset.prod_pow_eq_pow_sum]
  calc
    1 = (4 / 5 : ℝ) ^ (2 * d + 1) * (5 / 4 : ℝ) ^ (2 * d + 1) := by
      rw [← mul_pow, show (4 / 5 : ℝ) * (5 / 4) = 1 by norm_num, one_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hn) (by positivity)

/-- Local copy of the private canonical `certifiedVacuum_eval_omitted`. -/
private theorem nativeVacuum_eval_omitted
    {E : Finset CoefficientRgEdge} (d : ℕ)
    (base : SourceRGRunningVacuumIndex → CoefficientRgFiniteSource E → ℂ)
    (W : (m : ℕ) → (Fin (m + 1) → E) → ℝ) (hW : ∀ m e, 1 ≤ W m e)
    {L R b : ℝ} (hL : 0 ≤ L) (hR : 0 < R) (hb : 0 ≤ b)
    (hPacked : L * (E.card : ℝ) * R < 1)
    (hAnalytic : ∀ u, AnalyticOnNhd ℂ (base u) (Metric.ball 0 R))
    (hZero : ∀ (e : Fin 0 → E) u, coefficientRgSourceTaylorReadout (base u) e = 0)
    (hWeighted : ∀ m (e : Fin (m + 1) → E),
      let major (u : SourceRGRunningVacuumIndex) :=
        (∏ i, (5 / 4 : ℝ) ^ (u.2.1.degree i + 2)) *
          (W m e * ‖coefficientRgSourceTaylorReadout (base u) e‖)
      Summable major ∧ (∑' u, major u) ≤ b * L ^ (m + 1))
    (a : CoefficientRgFiniteSource E) (ha : ‖a‖ < R) :
    let F (u : SourceRGRunningVacuumIndex) (t : CoefficientRgFiniteSource E) :=
      if ∃ i, 2 * d < u.2.1.degree i + 2 then base u t else 0
    (Summable fun u => ‖F u a‖) ∧
      (∑' u, ‖F u a‖) ≤ ((4 / 5 : ℝ) ^ (2 * d + 1) * b) / (1 - L * (E.card : ℝ) * R) := by
  intro F
  let ε : ℝ := (4 / 5) ^ (2 * d + 1)
  have hε : 0 ≤ ε := by unfold ε; positivity
  apply vacuumRows_norm_le_of_packedBasisMajorant F hR hL hPacked ?_ ?_ a ha
  · intro u
    by_cases hu : ∃ i, 2 * d < u.2.1.degree i + 2
    · simpa only [F, ite_eq_left hu] using hAnalytic u
    · simpa only [F, ite_eq_right hu] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : CoefficientRgFiniteSource E => (0 : ℂ)) _)
  · intro m e row
    cases m with
    | zero =>
      have he (u : SourceRGRunningVacuumIndex) : row u = 0 := by
        by_cases hu : ∃ i, 2 * d < u.2.1.degree i + 2
        · simp only [row, F, ite_eq_left hu, hZero e u, norm_zero]
        · simp only [row, F, ite_eq_right hu, coefficientRgSourceTaylorReadout_zero_order, norm_zero]
      change (Summable row) ∧ (∑' u, row u) ≤ (ε * b) * L ^ 0
      have hRowEq : row = (fun _ => 0) := funext he
      rw [hRowEq, tsum_zero]
      exact ⟨summable_zero, mul_nonneg (mul_nonneg hε hb) (pow_nonneg hL _)⟩
    | succ m =>
      let major (u : SourceRGRunningVacuumIndex) :=
        (∏ i, (5 / 4 : ℝ) ^ (u.2.1.degree i + 2)) *
          (W m e * ‖coefficientRgSourceTaylorReadout (base u) e‖)
      have hm : Summable major := (hWeighted m e).1
      have hLe (u : SourceRGRunningVacuumIndex) : row u ≤ ε * major u := by
        by_cases hu : ∃ i, 2 * d < u.2.1.degree i + 2
        · have hDegLoss := nativeVacuum_degree_loss u.2.1.degree hu
          simp only [row, F, ite_eq_left hu, major, ← mul_assoc]
          exact le_mul_of_one_le_left (norm_nonneg _)
            (one_le_mul_of_one_le_of_one_le hDegLoss (hW m e))
        · simp only [row, F, ite_eq_right hu]
          have hz : coefficientRgSourceTaylorReadout
              (fun _ : CoefficientRgFiniteSource E => (0 : ℂ)) e = 0 := by
            simp [coefficientRgSourceTaylorReadout, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
          rw [hz, norm_zero]
          exact mul_nonneg hε (mul_nonneg (Finset.prod_nonneg fun i _ => by positivity)
            (mul_nonneg (zero_le_one.trans (hW m e)) (norm_nonneg _)))
      have hSum := (hm.mul_left ε).of_nonneg_of_le (fun u => norm_nonneg _) hLe
      refine ⟨hSum, (hSum.tsum_le_tsum hLe (hm.mul_left ε)).trans ?_⟩
      rw [tsum_mul_left, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hWeighted m e).2 hε

/-- **Native degree tail.** On one native trajectory and shell, the vacuum terms with an input
degree above the cutoff `2 n` have an absolute tail `(4/5)^(2n+1) · 4 Cmark / gap`, where
`gap = 1 - 2R · |E| · Rad` is the packing gap of the source disc `Rad`. The premises are those of
`runningVacuumTaylorRows_weighted_le_of_fixedMarkBudgets` at the weight `a = 5/4`, plus the
analyticity of the native field difference on the disc. -/
theorem nativeVacuumDegreeTail_le (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    (σ : NNReal) (hσ : 0 < σ)
    (hMarkedNorm : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hU : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt κ ρ
      (infraredScale T.native.shell j))
    (B : ℕ → ℕ → ℝ) (hB : ∀ f m, 0 ≤ B f m)
    (Bfix : (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
    (hOrdinary : (4 * (5 / 4 : ℝ)) * Real.sqrt Cgram ≤ ρ)
    {Cmark R : ℝ} (hCmark : 0 ≤ Cmark) (hR : 0 ≤ R)
    (hOrdSmall : (Cint / Cgram) *
      ((sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).normAt κ ρ
        (infraredScale T.native.shell j)).toReal ≤ 1 / 4)
    (hMarkSmall : 2 * (Cpoint / Cgram) * Cmark ≤ 1 / 4)
    (hDegree : ∀ l : ℕ, l ≠ 0 →
      let a (n : ℕ) := ((8 * (5 / 4 : ℝ)) * Real.sqrt (Cgram * infraredScale T.native.shell j)) ^
        (n + 2) * B (n + 2) l
      Summable a ∧ ∑' n, a n ≤ Cmark * R ^ l)
    (hCap : ∀ (f l : ℕ) (e : Fin l → CoefficientRgEdge), 2 ≤ f → Bfix f l e ≤ B f l)
    (hInput : ∀ E n α x, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α x) 0)
    (hFix : T.RunningVacuumFixedMarkBudget j κ Bfix)
    (E : Finset CoefficientRgEdge) {Rad : ℝ} (hRad : 0 < Rad)
    (hPacked : (2 * R) * (E.card : ℝ) * Rad < 1)
    (hDisc : ∀ n α x, AnalyticOnNhd ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField
        j A n α x) (Metric.ball 0 Rad))
    (n : ℕ) (a : CoefficientRgFiniteSource E) (ha : ‖a‖ < Rad) :
    let f (u : SourceRGRunningVacuumIndex) :=
      if ∃ i, 2 * n < u.2.1.degree i + 2 then
        sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated T.sourceField
          j a u
      else 0
    let order (r : ℕ) := ∑' u, f ⟨r, u⟩
    let tail := ((4 / 5 : ℝ) ^ (2 * n + 1) * (4 * Cmark)) / (1 - (2 * R) * (E.card : ℝ) * Rad)
    (Summable fun u => ‖f u‖) ∧ (∑' u, ‖f u‖) ≤ tail ∧
      ∀ Rmax : ℕ, (∑ r ∈ Finset.range Rmax, ‖order r‖) ≤ tail := by
  intro f order tail
  let s := infraredScale T.native.shell j
  let L := 2 * R
  let base (u : SourceRGRunningVacuumIndex) (t : CoefficientRgFiniteSource E) :=
    sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated T.sourceField j t u
  have hAnalyticBase (u : SourceRGRunningVacuumIndex) :
      AnalyticOnNhd ℂ (base u) (Metric.ball 0 Rad) := by
    intro t ht'
    rcases u with ⟨r, e, pins, z⟩
    simp only [base, sourceRGRunningVacuumTerm, sourceRGVacuumForestRow,
      jetKernelOneStepInputProduct]
    refine analyticAt_const.fun_mul (analyticAt_const.fun_mul
      (AnalyticAt.fun_mul ?_ analyticAt_const))
    apply Finset.analyticAt_fun_prod
    intro i _
    simp only [sourceRGRawMaskedInput]
    split_ifs
    · exact hDisc _ _ _ t ht'
    · exact analyticAt_const
    · exact analyticAt_const
  have hZero (e : Fin 0 → E) (u : SourceRGRunningVacuumIndex) :
      coefficientRgSourceTaylorReadout (base u) e = 0 := by
    rw [coefficientRgSourceTaylorReadout_zero_order]
    exact T.runningVacuumTerm_zero E j u
  let weight (m : ℕ) (e : Fin (m + 1) → E) :=
    sourceRGFixedMarkOutgoingWeight κ s (Fin.elim0 : Fin 0 → ℤ × ℤ) (Subtype.val ∘ e)
  have hWeight (m : ℕ) (e : Fin (m + 1) → E) : 1 ≤ weight m e := by
    unfold weight sourceRGFixedMarkOutgoingWeight
    exact Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
  have hWeighted (m : ℕ) (e : Fin (m + 1) → E) :
      let major (u : SourceRGRunningVacuumIndex) :=
        (∏ i, (5 / 4 : ℝ) ^ (u.2.1.degree i + 2)) *
          (weight m e * ‖coefficientRgSourceTaylorReadout (base u) e‖)
      Summable major ∧ (∑' u, major u) ≤ (4 * Cmark) * L ^ (m + 1) :=
    T.runningVacuumTaylorRows_weighted_le_of_fixedMarkBudgets j σ hσ hMarkedNorm hρ hCpoint G
      hpoint hU B hB Bfix (by norm_num) hOrdinary hCmark hR hOrdSmall hMarkSmall
      ⟨0, Nat.succ_pos m⟩ e hDegree (fun f l i hf => hCap f l _ hf) hInput hFix
  have hEval := nativeVacuum_eval_omitted n base weight hWeight
    (show 0 ≤ L from mul_nonneg zero_le_two hR) hRad
    (mul_nonneg (by norm_num) hCmark) hPacked hAnalyticBase hZero hWeighted a ha
  have hEval' : (Summable fun u => ‖f u‖) ∧ (∑' u, ‖f u‖) ≤ tail := by
    simpa only [f, base, tail, L] using hEval
  refine ⟨hEval'.1, hEval'.2, fun Rmax => ?_⟩
  have hPart := (summable_sigma_of_nonneg (fun u => norm_nonneg (f u))).mp hEval'.1
  have hOrder r : ‖order r‖ ≤ ∑' u, ‖f ⟨r, u⟩‖ := norm_tsum_le_tsum_norm (hPart.1 r)
  calc
    _ ≤ ∑ r ∈ Finset.range Rmax, ∑' u, ‖f ⟨r, u⟩‖ :=
      Finset.sum_le_sum fun r _ => hOrder r
    _ ≤ ∑' r, ∑' u, ‖f ⟨r, u⟩‖ :=
      hPart.2.sum_le_tsum _ (fun r _ => tsum_nonneg fun _ => norm_nonneg _)
    _ = (∑' u, ‖f u‖) := hEval'.1.tsum_sigma.symm
    _ ≤ _ := hEval'.2

/-- **Native degree winding.** The omitted complete degrees above the grid cutoff `2 · dim`
contribute, for every connected-order prefix, at most `(5/4) · 4 Cmark / gap` times the
finite-size factor `exp(-c √(S.scale · s_j))`. The constant `c` is the one of
`witnessLastMode_physicalVacuumDegreeTail_le_winding Hs 4 5 s₀`: it depends only on the shape
bound `Hs` and the scale ceiling `s₀`, and is chosen before the trajectory, the shell and the
torus. Port of `HmsosFiniteSourceCertificate.planarVacuumDegreeWinding_uniform`. -/
theorem nativeVacuumDegreeWinding_le {Hs s₀ : ℝ} (hHs : 0 < Hs) (hs₀ : 0 < s₀) :
    ∃ c : ℝ, 0 < c ∧
    ∀ {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
      {w : LiquidHoneycombWeights} {d : ℝ} (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
      (σ : NNReal) (_hσ : 0 < σ)
      (_hMarkedNorm : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
      {κ ρ Cint Cgram Cpoint : ℝ} (_hκ : 0 ≤ κ) (_hρ : 0 < ρ) (_hCpoint : 0 ≤ Cpoint)
      (_G : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
        (infraredScale T.native.shell j) Cint Cgram)
      (_hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
        ‖(sourceRGPairing T.native T.shells j).value l b‖ *
          jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
          Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
      (_hU : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt κ ρ
        (infraredScale T.native.shell j))
      (B : ℕ → ℕ → ℝ) (_hB : ∀ f m, 0 ≤ B f m)
      (Bfix : (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
      (_hOrdinary : (4 * (5 / 4 : ℝ)) * Real.sqrt Cgram ≤ ρ)
      {Cmark R : ℝ} (_hCmark : 0 ≤ Cmark) (_hR : 0 ≤ R)
      (_hOrdSmall : (Cint / Cgram) *
        ((sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).normAt κ ρ
          (infraredScale T.native.shell j)).toReal ≤ 1 / 4)
      (_hMarkSmall : 2 * (Cpoint / Cgram) * Cmark ≤ 1 / 4)
      (_hDegree : ∀ l : ℕ, l ≠ 0 →
        let a (n : ℕ) := ((8 * (5 / 4 : ℝ)) * Real.sqrt (Cgram * infraredScale T.native.shell j)) ^
          (n + 2) * B (n + 2) l
        Summable a ∧ ∑' n, a n ≤ Cmark * R ^ l)
      (_hCap : ∀ (f l : ℕ) (e : Fin l → CoefficientRgEdge), 2 ≤ f → Bfix f l e ≤ B f l)
      (_hInput : ∀ E n α x, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α x) 0)
      (_hFix : T.RunningVacuumFixedMarkBudget j κ Bfix)
      (E : Finset CoefficientRgEdge) {Rad : ℝ} (_hRad : 0 < Rad)
      (_hPacked : (2 * R) * (E.card : ℝ) * Rad < 1)
      (_hDisc : ∀ n α x, AnalyticOnNhd ℂ (fun A : CoefficientRgFiniteSource E =>
        sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField
          j A n α x) (Metric.ball 0 Rad))
      (S : RGTorusShape), rgTorusShapeNorm S ≤ Hs →
      ∀ {nd : ℕ} (_grid : Fin nd ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice S)),
      infraredScale T.native.shell j ≤ s₀ →
      ∀ (a : CoefficientRgFiniteSource E), ‖a‖ < Rad →
      let term := sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated
        T.sourceField j a
      let full (r : ℕ) := ∑' u, term ⟨r, u⟩
      let retained (r : ℕ) := ∑' u,
        if ∃ i, 2 * nd < (⟨r, u⟩ : SourceRGRunningVacuumIndex).2.1.degree i + 2 then
          0 else term ⟨r, u⟩
      ∀ Rmax : ℕ, (∑ r ∈ Finset.range Rmax, ‖full r - retained r‖) ≤
        (5 / 4 : ℝ) * ((4 * Cmark) / (1 - (2 * R) * (E.card : ℝ) * Rad)) *
          Real.exp (-c * Real.sqrt ((S.scale : ℝ) * infraredScale T.native.shell j)) := by
  obtain ⟨c, hc, hWinding⟩ := witnessLastMode_physicalVacuumDegreeTail_le_winding
    Hs 4 5 s₀ hHs (by norm_num) (by norm_num) hs₀
  refine ⟨c, hc, ?_⟩
  intro β x y hb hx w d T j σ hσ hMarkedNorm κ ρ Cint Cgram Cpoint hκ hρ hCpoint G hpoint hU B
    hB Bfix hOrdinary Cmark R hCmark hR hOrdSmall hMarkSmall hDegree hCap hInput hFix E Rad hRad hPacked
    hDisc S hS nd grid hsMax a ha term full retained Rmax
  have hTail := T.nativeVacuumDegreeTail_le j σ hσ hMarkedNorm hκ hρ hCpoint G hpoint hU B hB
    Bfix hOrdinary hCmark hR hOrdSmall hMarkSmall hDegree hCap hInput hFix E hRad hPacked hDisc
  have hAll := hTail 0 a ha
  have hF := hTail nd a ha
  have hPlanar : Summable (fun u => ‖term u‖) := by
    have h := hAll.1
    refine h.congr fun u => ?_
    have hu : ∃ i, 2 * 0 < u.2.1.degree i + 2 := ⟨0, by omega⟩
    simp only [hu, ite_true]
    rfl
  let omitted (r : ℕ) :=
    ∑' u, if ∃ i, 2 * nd < (⟨r, u⟩ : SourceRGRunningVacuumIndex).2.1.degree i + 2 then
      term ⟨r, u⟩ else 0
  have hSplit (r : ℕ) : full r - retained r = omitted r := by
    let kept (u : _) :=
      if ∃ i, 2 * nd < (⟨r, u⟩ : SourceRGRunningVacuumIndex).2.1.degree i + 2 then
        0 else term ⟨r, u⟩
    have hArity := ((summable_sigma_of_nonneg fun u => norm_nonneg (term u)).mp hPlanar).1 r
    have hKept := hArity.of_nonneg_of_le (fun u => norm_nonneg (kept u)) (fun u => by
      unfold kept
      split_ifs
      · exact (norm_zero (E := ℂ)).trans_le (norm_nonneg _)
      · exact le_rfl)
    change (∑' u, term ⟨r, u⟩) - (∑' u, kept u) = _
    rw [← hArity.of_norm.tsum_sub hKept.of_norm]
    apply tsum_congr
    intro u
    by_cases hu : ∃ i, 2 * nd < (⟨r, u⟩ : SourceRGRunningVacuumIndex).2.1.degree i + 2
    · simp only [kept, ite_eq_left hu, sub_zero]
    · simp only [kept, ite_eq_right hu, sub_self]
  let s := infraredScale T.native.shell j
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  have hPow := hWinding S hS grid s hs.le hsMax
  have hFactor : (4 / 5 : ℝ) ^ (2 * nd + 1) =
      (5 / 4 : ℝ) * (4 / 5 : ℝ) ^ (2 * nd + 2) := by
    rw [show 2 * nd + 2 = (2 * nd + 1) + 1 by omega, pow_succ]
    ring
  have hgap : 0 < 1 - (2 * R) * (E.card : ℝ) * Rad := sub_pos.mpr hPacked
  have hK : 0 ≤ (4 * Cmark) / (1 - (2 * R) * (E.card : ℝ) * Rad) :=
    div_nonneg (by positivity) hgap.le
  simp_rw [hSplit]
  calc
    _ ≤ ((4 / 5 : ℝ) ^ (2 * nd + 1) * (4 * Cmark)) / (1 - (2 * R) * (E.card : ℝ) * Rad) :=
      hF.2.2 Rmax
    _ = (5 / 4 : ℝ) * ((4 * Cmark) / (1 - (2 * R) * (E.card : ℝ) * Rad)) *
        (4 / 5 : ℝ) ^ (2 * nd + 2) := by
      rw [hFactor]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hPow (mul_nonneg (by norm_num) hK)

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

