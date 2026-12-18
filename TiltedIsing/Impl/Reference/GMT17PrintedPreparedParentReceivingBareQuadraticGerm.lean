-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticGerm
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareRawTransport
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareQuarticCollapse
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteTransport
import TiltedIsing.Impl.Reference.GMT17PrintedTopPlacedGerms
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim
import Mathlib.Tactic

/-! # The raw two-leg germ of a fast unary contour -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Filter
open scoped ENNReal Topology

/-- The raw shell-one contour bilinear, summed over its original
canonical unary occurrences in the two-leg sector. -/
@[expose] noncomputable def printedPreparedBareRawQuadratic (D : InfraredShellData)
    (a : ℝ) (e : BareEndpoint) : JetKernel chartCellFermi :=
  JetKernel.finSum fun i : PrintedPreparedBareUnarySector e 0 =>
    (printedPreparedTopOutput D a).term (.inr (.inl (i.val, e)))

private theorem topUnary_quadratic_value_eq_zero_of_derivative (D : InfraredShellData)
    (a : ℝ) (e : BareEndpoint) (i : PrintedPreparedBareUnarySector e 0) (he : 0 < e.degree)
    (α : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex) (hm : m ≠ (fun _ => JetMultiIndex.zero))
    (x : Fin 2 → Position) :
    ((printedPreparedTopOutput D a).term (.inr (.inl (i.val, e)))).value 2 (fun j => (α j, m j)) x = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hm
  have hex : i.val.datum.external = 2 := (i.degrees he).1
  let b (k : Fin i.val.datum.external) := (α (Fin.cast hex k), m (Fin.cast hex k))
  have ht := printedPreparedTopUnary_normalized_value D a 0 e i.val b (fun k => x (Fin.cast hex k))
  dsimp only at ht
  have hz (π : Equiv.Perm (Fin i.val.datum.external))
      (f : Fin (i.val.datum.pairs + i.val.datum.pairs) → JetLeg × Position) :
      let v := jetKernelOneStepOccurrences f (b ∘ π) ((x ∘ Fin.cast hex) ∘ π)
      (printedPreparedBareTerm a e).value _ (fun k => (v k).1) (fun k => (v k).2) = 0 := by
    intro v
    let u := Fin.natAdd (i.val.datum.pairs + i.val.datum.pairs) (π.symm (Fin.cast hex.symm j))
    apply bareTerm_value_eq_zero_of_derivative a e _ _ u
    simpa [u, v, jetKernelOneStepOccurrences, b] using hj
  have hR : (((printedPreparedTopOutput D a).term (.inr (.inl (i.val, e)))).normalize
      (1 + ((0 : ℝ) : ℂ))).value i.val.datum.external b (fun k => x (Fin.cast hex k)) = 0 := by
    rw [ht]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro π _
    apply mul_eq_zero_of_right
    calc
      _ = ∑' _ : Fin (i.val.datum.pairs + i.val.datum.pairs) → JetLeg × Position, (0 : ℂ) := by
        apply tsum_congr
        intro f
        have hf := hz π f
        dsimp only at hf ⊢
        split_ifs
        · exact mul_eq_zero_of_left hf _
        · rfl
      _ = 0 := tsum_zero
  let U := (printedPreparedTopOutput D a).term (.inr (.inl (i.val, e)))
  have hCast (N : ℕ) (hN : N = 2) :
      U.value N (fun k => (α (Fin.cast hN k), m (Fin.cast hN k))) (fun k => x (Fin.cast hN k)) =
        U.value 2 (fun j => (α j, m j)) x := by subst N; rfl
  have h := hCast _ hex
  change (U.normalize (1 + ((0 : ℝ) : ℂ))).value _ _ _ = 0 at hR
  simp only [Complex.ofReal_zero, add_zero, JetKernel.normalize, inv_one, one_pow, one_mul] at hR
  exact h.symm.trans hR

/-- The ordered cell bilinear and the printed raw contour have the
same conserving germ after the inverse colour rotation. The factor
two accounts for the physical anchor density of the cell row. -/
theorem printedPreparedBare_unaryQuadratic_germ (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ), |a| < r → ∀ (e : BareEndpoint), 0 < e.degree → ∀ w : Fin 2,
      let K := printedPreparedBareRawQuadratic D a e
      let F := topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) 0
      (fun p : Momentum => K.symbol 1 (jetQuadraticLabels w) (fun _ => p)) =ᶠ[𝓝 0]
        fun p => 2 * preparedParentChargeDensity (jetQuadraticLabels w) F
          ![-chartCellMomentum p, chartCellMomentum p] := by
  obtain ⟨r₀, hr₀, hRaw⟩ := printedPreparedBare_sum_lowerSector_printedFast D
  obtain ⟨κ, b, hκ, hb, hseed⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨A, r₁, _, hr₁, hseed⟩ := hseed κ b hκ le_rfl le_rfl
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
  intro a ha e he w K F
  let O := printedPreparedTopOutput D a
  let t := infraredScale D 1
  let s := infraredScale D 0
  let U (i : PrintedPreparedBareUnarySector e 0) := O.term (.inr (.inl (i.val, e)))
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hb' := zero_lt_one.trans_le hb
  have hU (i : PrintedPreparedBareUnarySector e 0) : (U i).FiniteAt κ b t := by
    have h := (hseed a 0 (ha.trans_le (min_le_right _ _)) (by norm_num)).1 (.inr (.inl (i.val, e)))
    have hnorm : (U i).normalize (1 + ((0 : ℝ) : ℂ)) = U i := by
      apply JetKernel.ext_value
      funext n q x
      simp [JetKernel.normalize]
    change (wickJoinedReweight ((U i).normalize (1 + ((0 : ℝ) : ℂ))) κ s).pretrimNorm κ b s < ⊤ at h
    rw [hnorm] at h
    have hUn : wickJoinedNormAt (U i) κ b t ≤ (wickJoinedReweight (U i) κ s).pretrimNorm κ b s := by
      rw [show t = s / 2 from infraredScale_succ D 0]
      exact wickJoinedNormAt_half_le_reweight_pretrim (U i) κ b s hκ.le hs
    exact (wickNormAt_le_joinedNormAt (U i) κ b t hκ.le ht.le).trans_lt (hUn.trans_lt h)
  have hK : K.FiniteAt κ b t := (JetKernel.finSum_normAt_le U κ b t ht.le).trans_lt
    (ENNReal.sum_lt_top.mpr (fun i _ => hU i))
  have hjet (m : Fin 2 → JetMultiIndex) (hm : m ≠ (fun _ => JetMultiIndex.zero)) (x : Fin 2 → Position) :
      K.value 2 (fun i => (jetQuadraticLabels w i, m i)) x = 0 :=
    Finset.sum_eq_zero fun i _ => topUnary_quadratic_value_eq_zero_of_derivative D a e i he _ m hm x
  have hform (q : Probe 1 2) : K.lowForm 0 (preparedParentCellProbe D q) =
      printedPreparedFibreFactor 2 * ∑ γ : Fin 2 → Fin 4, torusPairing (preparedParentChargeProbe q γ) (F γ) := by
    change (JetKernel.finSum U).lowForm 0 (preparedParentCellProbe D q) = _
    rw [finSum_lowForm_of_finiteAt U hκ.le hb' ht hU _ (preparedParentCellProbe_summableFirst D le_rfl q)]
    exact hRaw a (ha.trans_le (min_le_left _ _)) e 0 he q
  have hChart := preparedParent_quadratic_hasConservingGerm D 0 K w hjet
    (hK.pinned_summable hκ.le hb' ht 0 (jetQuadraticWord w JetMultiIndex.zero))
  have hNative := preparedParent_charge_hasConservingGerm (j := 1) (n := 1) (jetQuadraticLabels w) F
    (continuous_topPlacementFastSymbol a _ _ 0)
  have hNative' : HasConservingGerm (fun q : Probe 1 2 => K.lowForm 0 (preparedParentCellProbe D q))
      (jetQuadraticLabels w) (fun p => printedPreparedFibreFactor 2 *
        preparedParentChargeDensity (jetQuadraticLabels w) F (conservingMomenta p)) := by
    obtain ⟨δ, hδ, hcont, hpair⟩ := hNative
    refine ⟨δ, hδ, hcont.const_mul _, fun q hq hqs => ?_⟩
    change K.lowForm 0 (preparedParentCellProbe D q) = _
    have h := hpair q hq hqs
    dsimp only at h
    rw [hform q, h]
    unfold conservingPairing
    simp_rw [Function.comp_apply, mul_assoc, MeasureTheory.integral_const_mul]
    ring
  let p (q : Momentum) : FreeMomenta 1 := fun _ => chartCellMomentum q
  have hp : Continuous p := by unfold p chartCellMomentum; fun_prop
  have hp₀ : p 0 = 0 := by funext i; simp [p, chartCellMomentum]
  have htp : Tendsto p (𝓝 0) (𝓝 0) := by rw [← hp₀]; exact hp.continuousAt
  filter_upwards [(hChart.eventuallyEq hNative').comp_tendsto htp] with q hq
  have htuple : conservingMomenta (p q) = ![-chartCellMomentum q, chartCellMomentum q] := by
    funext i
    fin_cases i <;> simp [p, conservingMomenta]
  change preparedParentQuadraticDensity K w (conservingMomenta (p q)) =
    printedPreparedFibreFactor 2 * preparedParentChargeDensity (jetQuadraticLabels w) F
      (conservingMomenta (p q)) at hq
  rw [htuple, preparedParentQuadraticDensity_conserving K w q hjet, printedPreparedFibreFactor_two] at hq
  linear_combination 4 * hq

end TiltedIsing.Impl.Reference.GMT17Printed
