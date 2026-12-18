-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticChargePairing
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticChargePairing
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareQuadraticStencil
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticSymbol
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentPacketSupport
import all TiltedIsing.Impl.Reference.GMT17PrintedMomentum
import all TiltedIsing.Impl.Reference.GMT17NativeChartSampler
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticMass
import TiltedIsing.Impl.Reference.GMT17PrintedTopPlacedGerms
import Mathlib.Tactic

/-! # The shell-one quadratic subtraction on ordered common packets -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG MeasureTheory

private theorem cellMomentum_unfold (p : Momentum) :
    chartCellMomentum (p.1 + p.2, p.1 - p.2) = p := by
  apply Prod.ext <;> dsimp [chartCellMomentum] <;> ring

private theorem shellOne_packet_cellMomentum_mem (D : InfraredShellData) {p : Momentum}
    (hp : p ∈ allowedModes 1) :
    momentumNorm (p.1 + p.2, p.1 - p.2) ≤ chartCellSamplingRadius D 1 := by
  have hn := active_packet_norm (j := 1) le_rfl hp
  have hneg : momentumNorm (-p) = momentumNorm p := by simp [momentumNorm]
  rw [chartCellMomentum_norm, cellMomentum_unfold, hneg]
  refine (mul_le_mul_of_nonneg_left hn.le (Real.sqrt_nonneg 2)).trans ?_
  calc
    Real.sqrt 2 * ((2 * Real.pi / 3) / (2 : ℝ) ^ 1) =
        Real.sqrt 2 * (2 * Real.pi / 3) / (2 : ℝ) ^ 1 := (mul_div_assoc _ _ _).symm
    _ ≤ chartCellSamplingRadius D 1 := by
      rw [chartCellSamplingRadius, max_self]
      exact le_max_right _ _

/-- On an ordered same-flavour black-white test, the aggregate chart
stencil subtracts exactly the printed shell-one unary quadratic term
before field rescaling. The two physical starts and `1/2!` are included. -/
theorem printedPreparedBare_unaryQuadratic_stencil_pairing (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w₀ : ℝ), |a| < r → ∀ (e : BareEndpoint), 0 < e.degree →
      ∀ (s : ShellTree.Positions 0 ⟨0, fun _ => e⟩) (w : Fin 2) (q : Probe 1 2),
      q.color = jetQuadraticLabels w →
      let K := printedPreparedBareRawQuadratic D a e
      let t := infraredScale D 1
      let v := K.localReadout t
      let J := preparedParentPrintedQuadraticStencil D 1 (fun b => (t : ℂ) * v.nu b) v.slope
      let P : TreeWords := (ShellTree.words a 0 (fun _ => (w₀, 0)) ⟨0, fun _ => e⟩ 0 s).flatMap (prepareWord 0)
      let F := topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) 0
      J.lowForm 0 (preparedParentCellProbe D q) = printedPreparedFibreFactor 2 *
        ((∑ γ : Fin 2 → Fin 4, torusPairing (preparedParentChargeProbe q γ) (F γ)) -
          ∑ γ : Fin 2 → Fin 4, torusPairing (preparedParentChargeProbe q γ) (P.symbol 0 γ)) := by
  obtain ⟨r, hr, hSym⟩ := printedPreparedBare_unaryQuadratic_stencil_symbol D
  obtain ⟨cap, hcap, hFinite⟩ := preparedParentPrintedQuadraticStencil_finiteAt
  refine ⟨r, hr, ?_⟩
  intro a w₀ ha e he s w q hc K t v J P F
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
    preparedParent_chargeQuadratic_conservingPairing q F (continuous_topPlacementFastSymbol a _ _ 0),
    preparedParent_chargeQuadratic_conservingPairing q (P.symbol 0) (P.continuous_symbol 0)]
  let A : FreeMomenta 1 → ℂ := preparedParentQuadraticDensity J w ∘ conservingMomenta
  let B : FreeMomenta 1 → ℂ := preparedParentChargeDensity q.color F ∘ conservingMomenta
  let C : FreeMomenta 1 → ℂ := preparedParentChargeDensity q.color (P.symbol 0) ∘ conservingMomenta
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
  have hB := integrable_quadraticConservingTest q B (hV _ (continuous_topPlacementFastSymbol a _ _ 0))
  have hC := integrable_quadraticConservingTest q C (hV _ (P.continuous_symbol 0))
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
    have h := hSym a ha e he w p' hp'
    have hsite : chartCellSite (jetQuadraticLabels w 1) 0 - chartCellSite (jetQuadraticLabels w 0) 0 = e₁ := by
      fin_cases w <;> rfl
    let g (p : Momentum) := 2 * ∑ c : Fin 4,
      (chartMajoranaInverseEntry c (jetBlackLabel w) * chartMajoranaInverseEntry c (jetWhiteLabel w)) *
        F (fun _ => c) ![-p,p]
    let f (c : Fin 4) (p : Momentum) := F (fun _ => c) ![-p,p]
    let d (c : Fin 4) := chartMajoranaInverseEntry c (jetBlackLabel w) * chartMajoranaInverseEntry c (jetWhiteLabel w)
    have hd (c : Fin 4) := bareQuadratic_symbol_differentiable a e c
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
        preparedParentChargeDensity q.color (P.symbol 0) (conservingMomenta p))
    rw [htuple, hc, preparedParentQuadraticDensity_conserving J w p' hjet, h, hs,
      preparedParentChargeDensity_quadratic_conserving, preparedParentChargeDensity_quadratic_conserving, hsite]
    have hprep (c : Fin 4) : P.symbol 0 (fun _ => c) ![-chartCellMomentum p', chartCellMomentum p'] =
        f c (chartCellMomentum p') - printedQuadraticSineJet (f c) (chartCellMomentum p') := by
      simpa [P, f, F, rescaleEven] using printedPreparedBare_unaryPreparedQuadratic_symbol a w₀ 0 e he s c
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
