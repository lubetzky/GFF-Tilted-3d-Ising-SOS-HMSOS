-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeDegreeTail
import TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumAnalytic
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsAnalyticSeries
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledOmittedWickSupport
import Mathlib.Tactic

/-! # Analyticity of the native two-slot increment on the source ball

Item (b) of the sourced one-shell defect at a regular shell `j ≥ 1`, without envelopes of the
prepared orders. On the source ball the increment `H j X − H (j+1) X` equals
`∑' u g u X + Read principal X + Read long X − ∑' u term u X`
(`twoSlotDiag_eq_retained_add_winding_of_calculusConstants`,
`sourceRGRunningVacuum_hasSum_of_summable`), where `term u` are the running vacuum terms, `g u`
the retained ones, and `Read part` the double series of the winding readouts. Each of the three
series has a summable envelope uniform on the ball:

* the vacuum terms: the packed Taylor majorant (`packedBasisMajorant_envelope`, the envelope form
  of `vacuumRows_norm_le_of_packedBasisMajorant`) with the `(5/4)`-weighted arity rows
  (`runningVacuumTaylorRows_weighted_le_of_fixedMarkBudgets`);
* the winding readouts: the counted allocation majorant
  (`sampledOmitted_wickSupport_le_of_allocation`, as in
  `hmsosSampledShell_windingPrefix_le_of_commonLift_and_countedTaylor`).

So the increment is analytic on the ball (`analyticAt_tsum_of_ball_envelope`).
-/

public section

namespace TiltedIsing.Impl.RG

open Metric
open scoped ENNReal NNReal

/-- A series of functions analytic on a ball, with a summable envelope uniform on the ball, is
analytic on the ball. -/
theorem analyticOnNhd_tsum_of_ballEnvelope {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {I : Type*} (f : I → Z → ℂ) {R : ℝ} (env : I → ℝ) (henv : Summable env)
    (hf : ∀ u, AnalyticOnNhd ℂ (f u) (ball 0 R))
    (hle : ∀ u a, ‖a‖ < R → ‖f u a‖ ≤ env u) :
    AnalyticOnNhd ℂ (fun a => ∑' u, f u a) (ball 0 R) := by
  intro X hX
  have hXR : ‖X‖ < R := by simpa using hX
  have hsub : ball X (R - ‖X‖) ⊆ ball (0 : Z) R := by
    intro Y hY
    rw [mem_ball, dist_zero_right]
    rw [mem_ball, dist_eq_norm] at hY
    calc
      ‖Y‖ = ‖(Y - X) + X‖ := by rw [sub_add_cancel]
      _ ≤ ‖Y - X‖ + ‖X‖ := norm_add_le _ _
      _ < R := by linarith
  exact Packet3.analyticAt_tsum_of_ball_envelope (sub_pos.mpr hXR) henv
    (fun u => (hf u).mono hsub)
    (fun u Y hY => hle u Y (by simpa using hsub hY))

/-- **Envelope form of the packed Taylor majorant.** Under the hypotheses of
`vacuumRows_norm_le_of_packedBasisMajorant`, the rows have a summable envelope uniform on the
ball. -/
theorem packedBasisMajorant_envelope
    {I : Type*} {E : Finset CoefficientRgEdge}
    (f : I → CoefficientRgFiniteSource E → ℂ)
    {L R b : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    (hPacked : L * (E.card : ℝ) * R < 1)
    (hAnalytic : ∀ u, AnalyticOnNhd ℂ (f u) (Metric.ball 0 R))
    (hCoeff : ∀ (n : ℕ) (e : Fin n → E),
      let row u := ‖coefficientRgSourceTaylorReadout (f u) e‖
      Summable row ∧ ∑' u, row u ≤ b * L ^ n) :
    ∃ env : I → ℝ, Summable env ∧ ∀ u a, ‖a‖ < R → ‖f u a‖ ≤ env u := by
  classical
  let p (u : I) : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ :=
    fun n => ((n.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ n (f u) 0
  let x := L * (E.card : ℝ)
  have hx : 0 ≤ x := mul_nonneg hL (Nat.cast_nonneg _)
  have hxR : x * R < 1 := hPacked
  have hs (n : ℕ) : (Summable fun u => ‖p u n‖) ∧ (∑' u, ‖p u n‖) ≤ b * x ^ n := by
    let major (u : I) := ∑ e : Fin n → E, ‖coefficientRgSourceTaylorReadout (f u) e‖
    have hsum : Summable major := summable_sum fun e _ => (hCoeff n e).1
    have hdom (u : I) : ‖p u n‖ ≤ major u := coefficientRgSourceTaylor_operatorNorm_le (f u) n
    have hp := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
    refine ⟨hp, (hp.tsum_le_tsum hdom hsum).trans ?_⟩
    dsimp only [major]
    rw [Summable.tsum_finsetSum (fun e _ => (hCoeff n e).1)]
    refine (Finset.sum_le_sum fun e _ => (hCoeff n e).2).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, x, mul_pow]
    ring
  let cost (z : ℕ × I) := ‖p z.2 z.1‖ * R ^ z.1
  have hnon (z : ℕ × I) : 0 ≤ cost z := mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _)
  have hcost (n : ℕ) : Summable (fun u => cost (n, u)) ∧
      (∑' u, cost (n, u)) ≤ b * (x * R) ^ n := by
    refine ⟨(hs n).1.mul_right (R ^ n), ?_⟩
    change (∑' u, ‖p u n‖ * R ^ n) ≤ _
    rw [tsum_mul_right]
    simpa only [mul_pow, ← mul_assoc] using
      mul_le_mul_of_nonneg_right (hs n).2 (pow_nonneg hR.le _)
  have hgeom : Summable (fun n : ℕ => b * (x * R) ^ n) :=
    (summable_geometric_of_lt_one (mul_nonneg hx hR.le) hxR).mul_left b
  have hcostMajor := hgeom.of_nonneg_of_le (fun n => tsum_nonneg fun u => hnon (n, u))
    (fun n => (hcost n).2)
  have hc : Summable cost :=
    (summable_prod_of_nonneg hnon).mpr ⟨fun n => (hcost n).1, hcostMajor⟩
  have hc' : Summable (fun z : I × ℕ => cost (z.2, z.1)) := hc.prod_symm
  have hParts := (summable_prod_of_nonneg (fun z : I × ℕ => hnon (z.2, z.1))).mp hc'
  refine ⟨fun u => ∑' n, cost (n, u), hParts.2, fun u a ha => ?_⟩
  have hu : Summable (fun n => cost (n, u)) := hParts.1 u
  have hball : a ∈ Metric.eball (0 : CoefficientRgFiniteSource E) (ENNReal.ofReal R) := by
    rwa [Metric.mem_eball, edist_lt_ofReal, dist_zero_right]
  have hp := coefficientRgSource_hasPowerSeries_of_analyticOnNhd_and_taylorMajorant
    (f u) hR (hAnalytic u) hu
  have hterm : HasSum (fun n => p u n (fun _ => a)) (f u a) := by
    simpa only [zero_add] using hp.hasSum hball
  have hdom (n : ℕ) : ‖p u n (fun _ => a)‖ ≤ cost (n, u) := by
    refine ((p u n).le_opNorm _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, cost]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha.le _) (norm_nonneg _)
  have hq : Summable fun n => ‖p u n (fun _ => a)‖ :=
    hu.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  rw [← hterm.tsum_eq]
  exact (norm_tsum_le_tsum_norm hq).trans (hq.tsum_le_tsum hdom hu)

/-- **The winding readout as an analytic double series.** Under the counted allocation majorant
of `nativeWindingRead_prefix_le` and the packing `card E · radius ≤ RW / 2`, at every `X` of the
open ball of radius `radius` the readout rows are summable in the order `r`, and the summed
readout is analytic on that ball. -/
theorem windingRead_summable_and_analyticOnNhd {E : Finset CoefficientRgEdge}
    (coef : (m : ℕ) → (Fin (m + 1) → CoefficientRgEdge) → ℕ → ℂ)
    {u θ Λ BW RW radius ε : ℝ} (hu : 0 ≤ u) (hθ : 0 < θ) (hΛ : 0 ≤ Λ) (hBW : 0 ≤ BW)
    (hRW : 0 < RW) (hr : 0 < radius) (hPack : (E.card : ℝ) * radius ≤ RW / 2)
    (hε : 0 ≤ ε) (hSmall : Λ * (u + θ * BW) ≤ 1 / 2)
    (hCoef : ∀ r m (e : Fin (m + 1) → E), ‖coef m (Subtype.val ∘ e) r‖ ≤
      ε * (Transfer.sampledOmitted_countedArityFactor (r + 1) Λ *
        sourceRGFixedMarkAllocationRow θ u (fun k => BW / RW ^ k) (r + 1) (m + 1))) :
    (∀ X : CoefficientRgFiniteSource E, ‖X‖ < radius →
      HasSum
        (fun r => ∑' m : ℕ, ∑ e : Fin (m + 1) → E, (∏ i, X (e i)) * coef m (Subtype.val ∘ e) r)
        (∑' r, ∑' m : ℕ, ∑ e : Fin (m + 1) → E, (∏ i, X (e i)) * coef m (Subtype.val ∘ e) r)) ∧
      AnalyticOnNhd ℂ (fun X : CoefficientRgFiniteSource E =>
        ∑' r, ∑' m : ℕ, ∑ e : Fin (m + 1) → E, (∏ i, X (e i)) * coef m (Subtype.val ∘ e) r)
        (ball 0 radius) := by
  classical
  let read (X : CoefficientRgFiniteSource E) (r : ℕ) :=
    ∑' m : ℕ, ∑ e : Fin (m + 1) → E, (∏ i, X (e i)) * coef m (Subtype.val ∘ e) r
  have hPack' : (Fintype.card E : ℝ) * radius ≤ RW / 2 := by
    simpa only [Fintype.card_coe] using hPack
  let mass (m : ℕ) (e : Fin m → E) (p : Σ _ : ℕ, Unit) : ℝ := match m with
    | 0 => 0
    | k + 1 => ‖coef k (Subtype.val ∘ e) p.1‖
  obtain ⟨hS, -⟩ := Transfer.sampledOmitted_wickSupport_le_of_allocation (I := fun _ => Unit)
    hu hθ hΛ hBW hRW hr.le hPack' hε hSmall mass
    (fun m e p => by cases m <;> simp only [mass, le_refl, norm_nonneg]) (by
      intro r m e
      refine ⟨(hasSum_fintype _).summable, ?_⟩
      rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
      exact hCoef r m e)
  let env (p : (Σ _ : ℕ, Unit) × ℕ) :=
    (∑ e : Fin (p.2 + 1) → E, mass (p.2 + 1) e p.1) * radius ^ (p.2 + 1)
  have henv : Summable env := hS
  let t (p : (Σ _ : ℕ, Unit) × ℕ) (X : CoefficientRgFiniteSource E) :=
    ∑ e : Fin (p.2 + 1) → E, (∏ i, X (e i)) * coef p.2 (Subtype.val ∘ e) p.1.1
  have hle (p : (Σ _ : ℕ, Unit) × ℕ) (X : CoefficientRgFiniteSource E) (hX : ‖X‖ ≤ radius) :
      ‖t p X‖ ≤ env p := by
    have hProd (e : Fin (p.2 + 1) → E) : ‖∏ i, X (e i)‖ ≤ radius ^ (p.2 + 1) := by
      rw [norm_prod]
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm_nonneg (X (e i)))
          (fun i _ => (norm_le_pi_norm X (e i)).trans hX)
    calc
      ‖t p X‖ ≤ ∑ e : Fin (p.2 + 1) → E, ‖(∏ i, X (e i)) * coef p.2 (Subtype.val ∘ e) p.1.1‖ :=
        norm_sum_le _ _
      _ ≤ ∑ e : Fin (p.2 + 1) → E, mass (p.2 + 1) e p.1 * radius ^ (p.2 + 1) := by
        apply Finset.sum_le_sum
        intro e _
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (hProd e) (norm_nonneg _)
      _ = env p := (Finset.sum_mul ..).symm
  have hAn (p : (Σ _ : ℕ, Unit) × ℕ) : AnalyticOnNhd ℂ (t p) (ball 0 radius) := by
    intro X _
    apply Finset.analyticAt_fun_sum
    intro e _
    refine AnalyticAt.fun_mul ?_ analyticAt_const
    apply Finset.analyticAt_fun_prod
    intro i _
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : E => ℂ) (e i)).analyticAt X
  have hHas (X : CoefficientRgFiniteSource E) (hX : ‖X‖ < radius) :
      HasSum (read X) (∑' p, t p X) := by
    have hsum : Summable (fun p => t p X) :=
      Summable.of_norm (henv.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun p => hle p X hX.le))
    have h1 := hsum.hasSum.prod_fiberwise (fun s => (hsum.prod_factor s).hasSum)
    have h2 := h1.sigma (fun r => hasSum_fintype _)
    convert h2 using 1
    funext r
    rw [Finset.univ_unique, Finset.sum_singleton]
  refine ⟨fun X hX => (hHas X hX).summable.hasSum, ?_⟩
  have hA := analyticOnNhd_tsum_of_ballEnvelope t env henv hAn (fun p X hX => hle p X hX.le)
  intro X hX
  have hXR : ‖X‖ < radius := by simpa using hX
  refine (hA X hX).congr ?_
  filter_upwards [isOpen_ball.mem_nhds hX] with Y hY
  have hYR : ‖Y‖ < radius := by simpa using hY
  exact ((hHas Y hYR).tsum_eq).symm

end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Classical Lozenge Transfer Metric
open scoped ENNReal NNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- **Uniform envelope of the native running vacuum terms on the source disc.** Under the
premises of `nativeVacuumDegreeTail_le`, every running vacuum term is analytic on the disc of
radius `Rad`, and the terms have a summable envelope uniform on that disc (the packed Taylor
majorant of the `(5/4)`-weighted arity rows). -/
theorem nativeVacuumTerm_envelope (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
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
        j A n α x) (Metric.ball 0 Rad)) :
    (∀ u, AnalyticOnNhd ℂ (fun t : CoefficientRgFiniteSource E =>
      sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated T.sourceField
        j t u) (Metric.ball 0 Rad)) ∧
    ∃ env : SourceRGRunningVacuumIndex → ℝ, Summable env ∧
      ∀ u (a : CoefficientRgFiniteSource E), ‖a‖ < Rad →
        ‖sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated T.sourceField
          j a u‖ ≤ env u := by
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
  have hWeighted (m : ℕ) (e : Fin (m + 1) → E) :=
    T.runningVacuumTaylorRows_weighted_le_of_fixedMarkBudgets j σ hσ hMarkedNorm hρ hCpoint G
      hpoint hU B hB Bfix (by norm_num) hOrdinary hCmark hR hOrdSmall hMarkSmall
      ⟨0, Nat.succ_pos m⟩ e hDegree (fun f l i hf => hCap f l _ hf) hInput hFix
  have hCoeff : ∀ (n : ℕ) (e : Fin n → E),
      let row u := ‖coefficientRgSourceTaylorReadout (base u) e‖
      Summable row ∧ ∑' u, row u ≤ (4 * Cmark) * L ^ n := by
    intro n e row
    cases n with
    | zero =>
      have hRowEq : row = (fun _ => 0) := funext fun u => by simp only [row, hZero e u, norm_zero]
      rw [hRowEq, tsum_zero]
      exact ⟨summable_zero, mul_nonneg (mul_nonneg (by norm_num) hCmark)
        (pow_nonneg (mul_nonneg zero_le_two hR) _)⟩
    | succ m =>
      obtain ⟨hm, hmSum⟩ := hWeighted m e
      let major (u : SourceRGRunningVacuumIndex) :=
        (∏ i, (5 / 4 : ℝ) ^ (u.2.1.degree i + 2)) *
          (sourceRGFixedMarkOutgoingWeight κ s (Fin.elim0 : Fin 0 → ℤ × ℤ) (Subtype.val ∘ e) *
            ‖coefficientRgSourceTaylorReadout (base u) e‖)
      have hLe (u : SourceRGRunningVacuumIndex) : row u ≤ major u := by
        have hW : 1 ≤ sourceRGFixedMarkOutgoingWeight κ s (Fin.elim0 : Fin 0 → ℤ × ℤ)
            (Subtype.val ∘ e) := by
          unfold sourceRGFixedMarkOutgoingWeight
          exact Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
        have hP : (1 : ℝ) ≤ ∏ i, (5 / 4 : ℝ) ^ (u.2.1.degree i + 2) := by
          calc (1 : ℝ) = ∏ _i, (1 : ℝ) := Finset.prod_const_one.symm
            _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
              (fun i _ => one_le_pow₀ (by norm_num))
        have h1 : row u ≤ sourceRGFixedMarkOutgoingWeight κ s (Fin.elim0 : Fin 0 → ℤ × ℤ)
            (Subtype.val ∘ e) * ‖coefficientRgSourceTaylorReadout (base u) e‖ :=
          le_mul_of_one_le_left (norm_nonneg _) hW
        exact h1.trans (le_mul_of_one_le_left
          (mul_nonneg (zero_le_one.trans hW) (norm_nonneg _)) hP)
      have hS : Summable row := hm.of_nonneg_of_le (fun u => norm_nonneg _) hLe
      refine ⟨hS, (hS.tsum_le_tsum hLe hm).trans ?_⟩
      simpa only [L] using hmSum
  exact ⟨hAnalyticBase, packedBasisMajorant_envelope base hRad
    (mul_nonneg zero_le_two hR) hPacked hAnalyticBase hCoeff⟩

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

