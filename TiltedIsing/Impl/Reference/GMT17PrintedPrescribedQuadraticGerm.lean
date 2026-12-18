-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioPrintedScalar
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioChargeInverse
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareQuadraticAllPackets
import TiltedIsing.Impl.RG.CoefficientRgReferenceDirectionalSlope
import Mathlib.Tactic

/-! # The horizontal conserving germ of a prescribed printed successor -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG MeasureTheory Filter Set
open scoped Topology

/-- Undo the white-site offset in the diagonal Majorana probe before
using the ordered quadratic chart germ. -/
private theorem printedQuadratic_inverseOffset {j : ℕ} (q : Probe j 2)
    (hq : q.color = fun _ => 0) :
    printedQuadraticOffsetProbe (printedInverseChargeProbe q (jetQuadraticLabels 0)) 0 = q := by
  cases q with
  | mk color packet =>
    change color = _ at hq
    subst color
    let Q : Probe j 2 := ⟨fun _ => 0, packet⟩
    let P := printedQuadraticOffsetProbe (printedInverseChargeProbe Q (jetQuadraticLabels 0)) 0
    have packetExt (A B : Packet j) (h : A.density = B.density) : A = B := by
      cases A
      cases B
      cases h
      rfl
    have hp : P.packet = packet := by
      funext i
      apply packetExt
      change (fun p : Momentum =>
        positionCharacter p (chartCellSite (jetQuadraticLabels 0 i) 0) *
          (positionCharacter (-p) (chartCellSite (jetQuadraticLabels 0 i) 0) *
            (packet i).density p)) = (packet i).density
      funext p
      rw [← mul_assoc, ← preparedParent_positionCharacter_add_momentum, add_neg_cancel]
      simp [positionCharacter]
    change (⟨fun _ => 0, P.packet⟩ : Probe j 2) = _
    rw [hp]

/-- The prescribed successor has a diagonal two-leg germ, and the
horizontal derivative of half its ordered coefficient is half the
sum of the two cell slopes. -/
theorem printedQuadratic_germ_of_chargeForm (D : InfraredShellData)
    {a : ℝ} {j : ℕ} {s : ShellHistory (j + 1)} {V : Action (j + 2)}
    (hV : Functional.Step a (j + 1) s V) (K : JetKernel chartCellFermi)
    {κ b t : ℝ} (hκ : 0 < κ) (hb : 0 < b) (ht : 0 < t) (hK : K.FiniteAt κ b t)
    (hform : ∀ q : Probe (j + 2) 2, K.lowForm 0 (preparedParentCellProbe D q) =
      printedPreparedFibreFactor 2 * ∑ γ : Fin 2 → Fin 4, V 0 (preparedParentChargeProbe q γ)) :
    ∃ G : FreeMomenta 1 → ℂ, HasConservingGerm (V 0) (fun _ => 0) G ∧
      HasDerivAt (fun x => (2 : ℂ)⁻¹ * G (horizontal x))
        (((K.localReadout t).slope 0 0 + (K.localReadout t).slope 0 1) / 2) 0 := by
  let phase (p : FreeMomenta 1) := positionCharacter (-(p 0)) e₁
  let S (p : FreeMomenta 1) := K.symbol 1 (jetQuadraticLabels 0)
    (fun _ => ((p 0).1 + (p 0).2, (p 0).1 - (p 0).2))
  let G (p : FreeMomenta 1) := phase p * S p
  have hChart := preparedParent_quadraticJet_hasConservingGerm D (j + 1) K 0
    (fun m => hK.pinned_summable hκ.le hb ht 0 (fun i => (jetQuadraticLabels 0 i, m i)))
  obtain ⟨r, hr, hc, htest⟩ := hChart
  have hPhase : Continuous phase := (continuous_positionCharacter_site _).comp
    (continuous_apply 0).neg
  have hS : ContinuousOn S (Metric.ball 0 r) := by
    convert hc.const_mul (4 : ℂ) using 1
    funext p
    change S p = 4 * ((printedPreparedFibreFactor 2 / 2) * S p)
    rw [printedPreparedFibreFactor_two]
    ring
  have hG : HasConservingGerm (V 0) (fun _ => 0) G := by
    refine ⟨r, hr, hPhase.continuousOn.mul hS, ?_⟩
    intro q hq hsupport
    let Q := printedInverseChargeProbe q (jetQuadraticLabels 0)
    have hsupport' (i : Fin 2) : tsupport (Q.packet i).density ⊆ Metric.ball 0 r := by
      apply (closure_mono (s := Function.support (Q.packet i).density)
        (t := Function.support (q.packet i).density) ?_).trans (hsupport i)
      exact fun p hp => right_ne_zero_of_mul hp
    have h := htest Q rfl hsupport'
    change K.lowForm 0 (preparedParentCellProbe D Q) = _ at h
    rw [printedQuadratic_eq_cellChargeForm_of_step D hV K hform Q rfl,
      printedQuadratic_inverseOffset q hq] at h
    have hw (p : FreeMomenta 1) : conservingWeight Q p = phase p * conservingWeight q p := by
      rw [conservingWeight, conservingWeight, quadratic_conserving_tuple, Fin.prod_univ_two,
        Fin.prod_univ_two]
      simp only [Q, printedInverseChargeProbe, Matrix.cons_val_zero, Matrix.cons_val_one]
      simp [jetQuadraticLabels, jetBlackLabel, jetWhiteLabel, chartCellSite, phase,
        positionCharacter, e₁, chartCellDisplacement]
      ring
    have hm (p : FreeMomenta 1) :
        (printedPreparedFibreFactor 2 / 2) * S p * conservingWeight Q p =
          (1 / 4 : ℂ) * (G p * conservingWeight q p) := by
      rw [hw, printedPreparedFibreFactor_two]
      unfold G
      ring
    unfold conservingPairing at h ⊢
    change V 0 q / 4 = _ * (∫ p, (printedPreparedFibreFactor 2 / 2) * S p * conservingWeight Q p) at h
    simp_rw [hm, integral_const_mul] at h
    linear_combination 4 * h
  have hG0 : G 0 = 0 := by
    have h := (printedDiagonal_germ_odd_of_step hV hG).eq_of_nhds
    simp only [neg_zero] at h
    linear_combination (1 / 2 : ℂ) * h
  have hS0 : S 0 = 0 := by
    simpa [G, phase, positionCharacter] using hG0
  let u : Momentum := (1, 1)
  have hLine : (fun x : ℝ => S (horizontal x)) =
      (fun x : ℝ => K.symbol 1 (jetQuadraticLabels 0) (fun _ => x • u)) := by
    funext x
    simp [S, horizontal, u, Prod.smul_def]
  have hRaw := K.symbolLine_hasDerivAt_zero 1 (jetQuadraticLabels 0) (fun _ => u)
    (fun m => hK.pinned_summable hκ.le hb ht 0 (fun i => (jetQuadraticLabels 0 i, m i)))
    (fun m => hK.fourier_moment_summable hκ hb ht 0
      (fun i => (jetQuadraticLabels 0 i, m i)) (fun _ => u))
  have hSlope := hK.quadratic_symbolLine_deriv_eq_slope hκ hb ht 0 u
  rw [hRaw.deriv] at hSlope
  rw [hSlope, ← hLine] at hRaw
  have hExp : HasDerivAt (fun x : ℝ => Complex.exp (-(x : ℂ) * Complex.I)) (-Complex.I) 0 := by
    simpa only [id_eq, Pi.neg_apply, Complex.ofReal_zero, Complex.ofReal_one, neg_zero, zero_mul,
      Complex.exp_zero, one_mul, neg_mul] using
      ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).neg).mul_const Complex.I).cexp
  refine ⟨G, hG, ?_⟩
  have hPhaseLine : (fun x : ℝ => phase (horizontal x)) =
      (fun x : ℝ => Complex.exp (-(x : ℂ) * Complex.I)) := by
    funext x
    simp [phase, horizontal, positionCharacter, e₁]
  rw [← hPhaseLine] at hExp
  have hprod := (hExp.mul hRaw).const_mul ((2 : ℂ)⁻¹)
  convert hprod using 1
  simp [show horizontal (0 : ℝ) = 0 from rfl, hS0, phase, positionCharacter, u]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
