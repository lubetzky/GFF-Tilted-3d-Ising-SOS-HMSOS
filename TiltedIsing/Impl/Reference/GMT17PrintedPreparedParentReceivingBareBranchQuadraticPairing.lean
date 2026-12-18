-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchQuadraticStencil
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareQuadraticPairing
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticSymbol
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticFold
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticChargePairing
import Mathlib.Tactic

/-! # The shell-one two-leg branch on ordered black-white packets -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG MeasureTheory

/-- The actual chart stencil of the complete two-leg branch equals
the printed subtraction on the ordered black-white receiving packet. -/
theorem printedPreparedBare_branchQuadratic_stencil_pairing (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ), |a| < r → ∀ (k : ℕ) (children : Fin (k + 2) → BareEndpoint)
      (w : Fin 2) (q : Probe 1 2),
      q.color = jetQuadraticLabels w →
      let K := printedPreparedBareBranchRawQuadratic D a k children
      let t := infraredScale D 1
      let v := K.localReadout t
      let J := preparedParentPrintedQuadraticStencil D 1 (fun b => (t : ℂ) * v.nu b) v.slope
      let τ : ShellTree 0 := ⟨k + 1, children⟩
      let P := printedPreparedTopPreparedQuadraticSymbol a 0 τ
      let F := printedPreparedTopPlacementSymbol a τ 0
      J.lowForm 0 (preparedParentCellProbe D q) = printedPreparedFibreFactor 2 *
        ((∑ γ : Fin 2 → Fin 4, torusPairing (preparedParentChargeProbe q γ) (F γ)) -
          ∑ γ : Fin 2 → Fin 4, torusPairing (preparedParentChargeProbe q γ) (P γ)) := by
  obtain ⟨r, hr, hSym⟩ := printedPreparedBare_branchQuadratic_stencil_symbol D
  obtain ⟨cap, hcap, hFinite⟩ := preparedParentPrintedQuadraticStencil_finiteAt
  refine ⟨r, hr, ?_⟩
  intro a ha k children w q hc K t v J τ P F
  let κ := cap
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hJ : J.FiniteAt κ 1 t := hFinite D 1 κ 1 hcap.le le_rfl _ _
  have hjet (m : Fin 2 → JetMultiIndex) (hm : m ≠ (fun _ => JetMultiIndex.zero)) (x : Fin 2 → Position) :
      J.value 2 (fun i => (jetQuadraticLabels w i, m i)) x = 0 := by
    dsimp only [J, preparedParentPrintedQuadraticStencil]
    rw [preparedParentQuadraticRow_value, ite_eq_right hm]
  let T : Probe 1 2 := ⟨fun _ => 0, q.packet⟩
  have hT := preparedParent_quadratic_lowForm_eq_torusPairing D le_rfl J w hjet
    (hJ.pinned_summable hcap.le zero_lt_one ht 0 (jetQuadraticWord w JetMultiIndex.zero)) q hc
  change _ = torusPairing T _ at hT
  rw [hT, preparedParent_diagonal_torusPairing_eq_conservingPairing T 0 rfl,
    preparedParent_chargeQuadratic_conservingPairing q F (continuous_printedPreparedTopPlacementSymbol a τ 0),
    preparedParent_chargeQuadratic_conservingPairing q P (continuous_printedPreparedTopPreparedQuadraticSymbol a 0 τ)]
  let A : FreeMomenta 1 → ℂ := preparedParentQuadraticDensity J w ∘ conservingMomenta
  let B : FreeMomenta 1 → ℂ := preparedParentChargeDensity q.color F ∘ conservingMomenta
  let C : FreeMomenta 1 → ℂ := preparedParentChargeDensity q.color P ∘ conservingMomenta
  let β := printedPreparedFibreFactor 2
  have hV (G : (Fin 2 → Fin 4) → (Fin 2 → Momentum) → ℂ) (hG : ∀ γ, Continuous (G γ)) :
      Continuous (preparedParentChargeDensity q.color G ∘ conservingMomenta : FreeMomenta 1 → ℂ) := by
    apply Continuous.comp _ continuous_conservingTuple
    unfold preparedParentChargeDensity
    apply continuous_finsetSum
    intro γ _
    split_ifs
    · apply (hG γ).mul
      apply continuous_finsetProd
      intro i _
      unfold positionCharacter
      fun_prop
    · exact continuous_const
  have hB := integrable_quadraticConservingTest q B (hV _ (continuous_printedPreparedTopPlacementSymbol a τ 0))
  have hC := integrable_quadraticConservingTest q C (hV _ (continuous_printedPreparedTopPreparedQuadraticSymbol a 0 τ))
  have hcon : conservingPairing T A = conservingPairing q A := rfl
  rw [show conservingPairing T (preparedParentQuadraticDensity J w ∘ conservingMomenta) = _ from hcon]
  change conservingPairing q A = β * (conservingPairing q B - conservingPairing q C)
  have hPoint (p : FreeMomenta 1) (hp : p 0 ∈ allowedModes 1) : A p = β * (B p - C p) := by
    let p' : Momentum := ((p 0).1 + (p 0).2, (p 0).1 - (p 0).2)
    have htuple : conservingMomenta p = ![-chartCellMomentum p', chartCellMomentum p'] := by
      rw [cellMomentum_unfold]
      funext i
      fin_cases i <;> simp [conservingMomenta]
    have hp' : momentumNorm p' ≤ chartCellSamplingRadius D 1 := shellOne_packet_cellMomentum_mem D hp
    have h := hSym a ha k children w p' hp'
    have hsite : chartCellSite (jetQuadraticLabels w 1) 0 - chartCellSite (jetQuadraticLabels w 0) 0 = e₁ := by
      fin_cases w <;> rfl
    let g (p : Momentum) := 2 * ∑ c : Fin 4,
      (chartMajoranaInverseEntry c (jetBlackLabel w) * chartMajoranaInverseEntry c (jetWhiteLabel w)) *
        F (fun _ => c) ![-p,p]
    let f (c : Fin 4) (p : Momentum) := F (fun _ => c) ![-p,p]
    let d (c : Fin 4) := chartMajoranaInverseEntry c (jetBlackLabel w) * chartMajoranaInverseEntry c (jetWhiteLabel w)
    have hd (c : Fin 4) := (printedPreparedTopPlacementSymbol_quadratic_sineJet a τ c).1
    have hs : printedQuadraticSineJet g (chartCellMomentum p') =
        2 * ∑ c, d c * printedQuadraticSineJet (f c) (chartCellMomentum p') := by
      have hx : Differentiable ℝ (fun y : ℝ => (y, (0 : ℝ))) := by fun_prop
      have hy : Differentiable ℝ (fun y : ℝ => ((0 : ℝ), y)) := by fun_prop
      have hdf (c : Fin 4) : DifferentiableAt ℝ (fun y : ℝ => f c (y, 0)) 0 ∧
          DifferentiableAt ℝ (fun y : ℝ => f c (0, y)) 0 :=
        ⟨((hd c).comp hx).differentiableAt, ((hd c).comp hy).differentiableAt⟩
      have hsum : Differentiable ℝ (fun p => ∑ c, d c * f c p) :=
        Differentiable.fun_sum (fun c _ => (hd c).const_mul (d c))
      change printedQuadraticSineJet (fun p => 2 * ∑ c, d c * f c p) (chartCellMomentum p') = _
      rw [quadraticSineJet_mul _ _ ⟨(hsum.comp hx).differentiableAt, (hsum.comp hy).differentiableAt⟩,
        quadraticSineJet_sum Finset.univ _ (fun c _ => ⟨(hdf c).1.const_mul _, (hdf c).2.const_mul _⟩)]
      exact congrArg ((2 : ℂ) * ·) (Finset.sum_congr rfl fun c _ => quadraticSineJet_mul _ _ (hdf c) _)
    change J.symbol 1 (jetQuadraticLabels w) (fun _ => p') =
      Complex.exp (((chartCellMomentum p').1 : ℂ) * Complex.I) * printedQuadraticSineJet g (chartCellMomentum p') at h
    change preparedParentQuadraticDensity J w (conservingMomenta p) = β *
      (preparedParentChargeDensity q.color F (conservingMomenta p) -
        preparedParentChargeDensity q.color P (conservingMomenta p))
    rw [htuple, hc, preparedParentQuadraticDensity_conserving J w p' hjet, h, hs,
      preparedParentChargeDensity_quadratic_conserving, preparedParentChargeDensity_quadratic_conserving, hsite]
    have hprep (c : Fin 4) : P (fun _ => c) ![-chartCellMomentum p', chartCellMomentum p'] =
        f c (chartCellMomentum p') - printedQuadraticSineJet (f c) (chartCellMomentum p') := by
      simpa only [P, f, F, printedPreparedTopPreparedQuadraticSymbol, rescaleEven, add_zero, Complex.ofReal_one, inv_one, one_pow, one_mul] using printedPreparedTopPlacementSymbol_prepared_quadratic a 0 τ c
        (chartCellMomentum p')
    simp_rw [hprep]
    simp only [jetQuadraticLabels, Matrix.cons_val_zero, Matrix.cons_val_one, positionCharacter, e₁,
      Int.cast_one, Int.cast_zero, mul_zero, mul_one, add_zero, mul_sub, Finset.sum_sub_distrib]
    change β / 2 * (_ * (2 * ∑ c, d c * printedQuadraticSineJet (f c) (chartCellMomentum p'))) = _
    ring
  have he : conservingPairing q A = conservingPairing q (fun p => β * (B p - C p)) := by
    unfold conservingPairing
    congr 1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro p
    change A p * conservingWeight q p = β * (B p - C p) * conservingWeight q p
    by_cases hp : p 0 ∈ allowedModes 1
    · rw [hPoint p hp]
    · have hz : (q.packet 1).density (p 0) = 0 := by
        by_contra hh
        exact hp ((q.packet 1).supported hh)
      simp [conservingWeight, Fin.prod_univ_two, show conservingMomenta p 1 = p 0 by rfl, hz]
  rw [he]
  unfold conservingPairing
  have hlinear (p : FreeMomenta 1) : β * (B p - C p) * conservingWeight q p =
      β * (B p * conservingWeight q p - C p * conservingWeight q p) := by ring
  simp_rw [hlinear, integral_const_mul]
  rw [integral_sub hB hC]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
