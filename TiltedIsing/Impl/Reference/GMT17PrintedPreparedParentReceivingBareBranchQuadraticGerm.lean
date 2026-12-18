-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchQuarticCollapse
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticGerm
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchQuartic
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchSector
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteTransport
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim
import Mathlib.Tactic

/-! # The raw two-leg branch on the common shell-one tests -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Filter
open scoped ENNReal Topology

/-- The raw shell-one branch bilinear, summed over its original
canonical occurrences in the two-leg sector. -/
@[expose] noncomputable def printedPreparedBareBranchRawQuadratic (D : InfraredShellData)
    (a : ℝ) (k : ℕ) (children : Fin (k + 2) → BareEndpoint) : JetKernel chartCellFermi :=
  letI := printedPreparedBareBranchSectorFintype (by omega : 0 < k + 2) children 0
  JetKernel.finSum fun i : PrintedPreparedBareBranchSector children 0 =>
    (printedPreparedTopOutput D a).term (.inr (.inr ⟨k, i.val, children⟩))

/-- Every retained derivative label vanishes on the raw two-leg
output of the original shell-zero branch. -/
theorem printedPreparedBareBranch_quadratic_value_zero_of_jet
    (D : InfraredShellData) (a : ℝ) (k : ℕ) (children : Fin (k + 2) → BareEndpoint)
    (S : PrintedPreparedBareBranchSector children 0)
    (α : Fin 2 → Fin 4)
    (m : Fin 2 → JetMultiIndex) (hm : m ≠ fun _ => JetMultiIndex.zero) (x : Fin 2 → Position) :
    ((printedPreparedTopOutput D a).term (.inr (.inr ⟨k, S.val, children⟩))).value 2
      (fun j => (α j, m j)) x = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hm
  let A := S.val
  let g := (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
  let K := JetKernel.oneStepColorContraction g (k + 2) A
    (fun i => printedPreparedBareTerm a (children i))
  let h : A.external = 2 := S.property.2
  have hcast : ∀ (n : ℕ) (e : n = 2),
      K.value n (fun l => (α (Fin.cast e l), m (Fin.cast e l))) (fun l => x (Fin.cast e l)) =
        K.value 2 (fun l => (α l, m l)) x := by
    intro n e
    subst n
    rfl
  change ((K.smul ((k + 2).factorial : ℂ)⁻¹).value 2 (fun l => (α l, m l)) x) = 0
  change ((k + 2).factorial : ℂ)⁻¹ * K.value 2 (fun l => (α l, m l)) x = 0
  refine mul_eq_zero_of_right _ ?_
  rw [← hcast _ h]
  have hzero : m (Fin.cast h (Fin.cast h.symm j)) ≠ JetMultiIndex.zero := by
    simpa only [Fin.cast_cast, Fin.cast_eq_self] using hj
  exact branchColor_value_zero_of_jet D a children A _ _ (Fin.cast h.symm j) hzero

/-- The ordered cell bilinear and the printed raw branch have the
same conserving germ after the inverse colour rotation. The factor
two accounts for the physical anchor density of the cell row. -/
theorem printedPreparedBare_branchQuadratic_germ (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ), |a| < r → ∀ (k : ℕ) (children : Fin (k + 2) → BareEndpoint) (w : Fin 2),
      let K := printedPreparedBareBranchRawQuadratic D a k children
      let τ : ShellTree 0 := ⟨k + 1, children⟩
      let F := printedPreparedTopPlacementSymbol a τ 0
      (fun p : Momentum => K.symbol 1 (jetQuadraticLabels w) (fun _ => p)) =ᶠ[𝓝 0]
        fun p => 2 * preparedParentChargeDensity (jetQuadraticLabels w) F
          ![-chartCellMomentum p, chartCellMomentum p] := by
  obtain ⟨r₀, hr₀, hRaw⟩ := printedPreparedTopBranchFibre_hasSum_physical D
  obtain ⟨κ, b, hκ, hb, hseed⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨A, r₁, _, hr₁, hseed⟩ := hseed κ b hκ le_rfl le_rfl
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
  intro a ha k children w K τ F
  let branchSectorFintype := printedPreparedBareBranchSectorFintype (by omega : 0 < k + 2) children 0
  let O := printedPreparedTopOutput D a
  let t := infraredScale D 1
  let s := infraredScale D 0
  let U (i : PrintedPreparedBareBranchSector children 0) := O.term (.inr (.inr ⟨k, i.val, children⟩))
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hb' := zero_lt_one.trans_le hb
  have hU (i : PrintedPreparedBareBranchSector children 0) : (U i).FiniteAt κ b t := by
    have h := (hseed a 0 (ha.trans_le (min_le_right _ _)) (by norm_num)).1 (.inr (.inr ⟨k, i.val, children⟩))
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
    Finset.sum_eq_zero fun i _ => printedPreparedBareBranch_quadratic_value_zero_of_jet D a k children i _ m hm x
  have hform (q : Probe 1 2) : K.lowForm 0 (preparedParentCellProbe D q) =
      printedPreparedFibreFactor 2 * ∑ γ : Fin 2 → Fin 4, torusPairing (preparedParentChargeProbe q γ) (F γ) := by
    change (JetKernel.finSum U).lowForm 0 (preparedParentCellProbe D q) = _
    rw [finSum_lowForm_of_finiteAt U hκ.le hb' ht hU _ (preparedParentCellProbe_summableFirst D le_rfl q)]
    have h₀ := (printedPreparedTopBranchFibre_hasSum_sector D a k children 0 q).unique
      (hRaw a (ha.trans_le (min_le_left _ _)) k children 0 q)
    refine h₀.trans (congrArg (printedPreparedFibreFactor 2 * ·) (Finset.sum_congr rfl fun γ _ => ?_))
    let qγ := preparedParentChargeProbe q γ
    have hγ : qγ.color = γ := rfl
    have h := printedPreparedTopPlacementSymbol_pairing a τ 0 qγ
    rw [hγ] at h
    exact h
  have hChart := preparedParent_quadratic_hasConservingGerm D 0 K w hjet
    (hK.pinned_summable hκ.le hb' ht 0 (jetQuadraticWord w JetMultiIndex.zero))
  have hNative := preparedParent_charge_hasConservingGerm (j := 1) (n := 1) (jetQuadraticLabels w) F
    (continuous_printedPreparedTopPlacementSymbol a τ 0)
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
