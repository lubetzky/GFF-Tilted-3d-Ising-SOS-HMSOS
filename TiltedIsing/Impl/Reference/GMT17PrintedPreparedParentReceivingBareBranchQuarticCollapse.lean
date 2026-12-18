-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchQuartic
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareQuarticCollapse
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchSector
import all TiltedIsing.Impl.Reference.GMT17PrintedTreeValue
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementD4
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeGerm
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutLinearity
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim
import Mathlib.Tactic

/-! # Zero-mode transport for the signed shell-zero branch -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 MeasureTheory Filter
open scoped ENNReal Topology

private theorem treeWords_quartic_zero_permute (P : TreeWords) (σ : Equiv.Perm (Fin 4)) :
    P.symbol 1 σ 0 = (Equiv.Perm.sign σ : ℂ) * P.symbol 1 id 0 := by
  induction P with
  | nil => simp [TreeWords.symbol]
  | cons M P ih =>
    change TreeWords.symbol ([M] ++ P) 1 σ 0 = _ * TreeWords.symbol ([M] ++ P) 1 id 0
    rw [TreeWords.symbol_append_eq [M] P 1 σ 0, TreeWords.symbol_append_eq [M] P 1 id 0, ih]
    simp only [mul_add]
    apply congrArg (· + (Equiv.Perm.sign σ : ℂ) * TreeWords.symbol P 1 id 0)
    rcases M with ⟨d, w, f⟩
    by_cases hd : d = 1
    · subst d
      simp only [TreeWords.symbol, List.map_singleton, List.sum_singleton, dite_true,
        bareWord_quartic_zero_permute]
      ring
    · simp [TreeWords.symbol, hd]

private theorem treeWords_quartic_zero_of_repeat (P : TreeWords) (γ : Fin 4 → Fin 4)
    (hγ : ¬ Function.Injective γ) : P.symbol 1 γ 0 = 0 := by
  unfold TreeWords.symbol
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨⟨d, w, f⟩, _, rfl⟩ := List.mem_map.mp hz
  by_cases hd : d = 1
  · subst d
    change w * wordSymbol f γ 0 = 0
    rw [bareWord_quartic_zero_of_repeat f γ hγ, mul_zero]
  · exact dite_eq_right hd

/-- The physical placement symbol of a shell-zero tree, summed over its relative positions. -/
@[expose] noncomputable def printedPreparedTopPlacementSymbol
    (a : ℝ) (τ : ShellTree 0) (d : ℕ) (γ : Fin (2 * (d + 1)) → Fin 4)
    (x : Fin (2 * (d + 1)) → Momentum) : ℂ :=
  ∑' p : τ.Positions 0, (τ.words a 0 (fun _ => (bareCoordinate a, 0)) 0 p).symbol d γ x

private theorem topPlacement_symbolMass_summable (a : ℝ) (τ : ShellTree 0) (d : ℕ) :
    Summable (fun p : τ.Positions 0 =>
      (τ.words a 0 (fun _ => (bareCoordinate a, 0)) 0 p).symbolMass d) := by
  let countPositions : Countable (τ.Positions 0) := τ.countable_positions 0
  let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
  obtain ⟨C, _, hM⟩ := τ.symbolMass_placement_bound a 0 past (fun _ => by norm_num [past])
    (fun i => dressingDefined_zero i.val) d
  exact τ.summable_symbolMass_of_placement_bound a 0 past 0 d (hM 0)

/-- Absolute symbol mass gives continuity of the shell-zero placement sum. -/
theorem continuous_printedPreparedTopPlacementSymbol (a : ℝ) (τ : ShellTree 0) (d : ℕ)
    (γ : Fin (2 * (d + 1)) → Fin 4) :
    Continuous (printedPreparedTopPlacementSymbol a τ d γ) := by
  exact continuous_tsum (fun p => (τ.words a 0 _ 0 p).continuous_symbol d γ)
    (topPlacement_symbolMass_summable a τ d)
    (fun p x => norm_treeWords_symbol_le (τ.words a 0 _ 0 p) d γ x)

/-- The symbol mass interchanges the shell-zero placement sum and the torus test. -/
theorem printedPreparedTopPlacementSymbol_pairing (a : ℝ) (τ : ShellTree 0) (d : ℕ)
    (q : Probe 1 (2 * (d + 1))) :
    (∑' p : τ.Positions 0, torusPairing q
      ((τ.words a 0 (fun _ => (bareCoordinate a, 0)) 0 p).symbol d q.color)) =
      torusPairing q (printedPreparedTopPlacementSymbol a τ d q.color) := by
  let countPositions : Countable (τ.Positions 0) := τ.countable_positions 0
  exact (treeWords_hasSum_torusPairing_of_symbolMass
    (τ.words a 0 (fun _ => (bareCoordinate a, 0)) 0) q
    (topPlacement_symbolMass_summable a τ d)).tsum_eq

private theorem topPlacement_quartic_density_zero (a : ℝ) (τ : ShellTree 0) :
    let F := printedPreparedTopPlacementSymbol a τ 1
    preparedParentChargeDensity id F 0 = F id 0 / 4 := by
  intro F
  let P := τ.words a 0 (fun _ => (bareCoordinate a, 0)) 0
  apply chargeQuarticDensity_zero F
  · intro σ
    change (∑' p : τ.Positions 0, (P p).symbol 1 σ 0) =
      (Equiv.Perm.sign σ : ℂ) * ∑' p : τ.Positions 0, (P p).symbol 1 id 0
    rw [← tsum_mul_left]
    exact tsum_congr fun p => treeWords_quartic_zero_permute (P p) σ
  · intro γ hγ
    change (∑' p : τ.Positions 0, (P p).symbol 1 γ 0) = 0
    exact (tsum_congr fun p => treeWords_quartic_zero_of_repeat (P p) γ hγ).trans tsum_zero

private theorem topPlacement_quartic_zeroMode (D : InfraredShellData) (U : JetKernel chartCellFermi)
    (a : ℝ) (τ : ShellTree 0)
    (hjet : ∀ (m : Fin 4 → JetMultiIndex), m ≠ (fun _ => JetMultiIndex.zero) →
      ∀ x : Fin 4 → Position, U.value 4 (fun i => (i, m i)) x = 0)
    (hU : Summable (fun x : RGAnchoredPositionTuple 3 => ‖U.value 4 jetQuarticWord x.val‖))
    (hform : ∀ q : Probe 1 4, U.lowForm 2 (preparedParentCellProbe D q) =
      printedPreparedFibreFactor 4 * ∑ γ : Fin 4 → Fin 4,
        torusPairing (preparedParentChargeProbe q γ) (printedPreparedTopPlacementSymbol a τ 1 γ)) :
    2 * (U.localReadout (infraredScale D 1)).quartic =
      printedPreparedTopPlacementSymbol a τ 1 id 0 := by
  let F := printedPreparedTopPlacementSymbol a τ 1
  have hChart := preparedParent_quartic_hasConservingGerm D (j := 1) le_rfl U hjet hU
  have hNative := preparedParent_charge_hasConservingGerm (j := 1) (n := 3) id F
    (continuous_printedPreparedTopPlacementSymbol a τ 1)
  have hg : HasConservingGerm (fun q : Probe 1 4 => U.lowForm 2 (preparedParentCellProbe D q))
      id (fun p => printedPreparedFibreFactor 4 * preparedParentChargeDensity id F (conservingMomenta p)) := by
    obtain ⟨δ, hδ, hcont, hpair⟩ := hNative
    refine ⟨δ, hδ, hcont.const_mul _, fun q hq hqs => ?_⟩
    change U.lowForm 2 (preparedParentCellProbe D q) = _
    have h := hpair q hq hqs
    dsimp only at h
    rw [hform q, h]
    unfold conservingPairing
    simp_rw [Function.comp_apply, mul_assoc, MeasureTheory.integral_const_mul]
    ring
  have h₀ := Filter.EventuallyEq.eq_of_nhds (hChart.eventuallyEq hg)
  simp only [Function.comp_apply, conservingMomenta_zero,
    preparedParentQuarticDensity_zero U (infraredScale D 1)] at h₀
  have hd : preparedParentChargeDensity id F 0 = F id 0 / 4 :=
    topPlacement_quartic_density_zero a τ
  rw [hd, printedPreparedFibreFactor_four] at h₀
  linear_combination 96 * h₀

/-- The raw branch transports its total quartic zero mode to twice the
per-cell readout on one bare interval before the contours and outgoing ratio. -/
theorem printedPreparedBare_branchQuartic_collapse (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, |a| < r →
      ∀ (k : ℕ) (children : Fin (k + 2) → BareEndpoint) (z : ℝ),
        let O := printedPreparedTopOutput D a
        let τ : ShellTree 0 := ⟨k + 1, children⟩
        let p₀ : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
        letI branchSectorFintype := printedPreparedBareBranchSectorFintype (by omega : 0 < k + 2) children 1
        2 * (∑ S : PrintedPreparedBareBranchSector children 1,
          (((O.term (.inr (.inr ⟨k, S.val, children⟩))).normalize (1 + (z : ℂ))).localReadout
            (infraredScale D 1)).quartic) =
          rescaleEven z 1 * ∑' p : τ.Positions 0, (τ.words a 0 p₀ 0 p).symbol 1 id 0 := by
  classical
  obtain ⟨r₀, hr₀, hRaw⟩ := printedPreparedTopBranchFibre_hasSum_physical D
  obtain ⟨κ, b, hκ, hb, hseed⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨A, r₁, _, hr₁, hseed⟩ := hseed κ b hκ le_rfl le_rfl
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
  intro a ha k children z O τ p₀
  let branchSectorFintype := printedPreparedBareBranchSectorFintype (by omega : 0 < k + 2) children 1
  let t := infraredScale D 1
  let s := infraredScale D 0
  let K (i : PrintedPreparedBareBranchSector children 1) := O.term (.inr (.inr ⟨k, i.val, children⟩))
  let U := JetKernel.finSum K
  let F := printedPreparedTopPlacementSymbol a τ 1
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hK (i : PrintedPreparedBareBranchSector children 1) : (K i).FiniteAt κ b t := by
    have h := (hseed a 0 (ha.trans_le (min_le_right _ _)) (by norm_num)).1
      (.inr (.inr ⟨k, i.val, children⟩))
    have hnorm : (K i).normalize (1 + ((0 : ℝ) : ℂ)) = K i := by
      apply JetKernel.ext_value
      funext n q x
      simp [JetKernel.normalize]
    change (wickJoinedReweight ((K i).normalize (1 + ((0 : ℝ) : ℂ))) κ s).pretrimNorm κ b s < ⊤ at h
    rw [hnorm] at h
    have hKn : wickJoinedNormAt (K i) κ b t ≤ (wickJoinedReweight (K i) κ s).pretrimNorm κ b s := by
      rw [show t = s / 2 from infraredScale_succ D 0]
      exact wickJoinedNormAt_half_le_reweight_pretrim (K i) κ b s hκ.le hs
    exact (wickNormAt_le_joinedNormAt (K i) κ b t hκ.le ht.le).trans_lt (hKn.trans_lt h)
  have hU : U.FiniteAt κ b t := (JetKernel.finSum_normAt_le K κ b t ht.le).trans_lt
    (ENNReal.sum_lt_top.mpr (fun i _ => hK i))
  have hjet (m : Fin 4 → JetMultiIndex) (hm : m ≠ (fun _ => JetMultiIndex.zero)) (x : Fin 4 → Position) :
      U.value 4 (fun i => (i, m i)) x = 0 :=
    Finset.sum_eq_zero fun i _ => printedPreparedBareBranch_quartic_value_zero_of_jet D a k children i m hm x
  have hform (q : Probe 1 4) : U.lowForm 2 (preparedParentCellProbe D q) =
      printedPreparedFibreFactor 4 * ∑ γ : Fin 4 → Fin 4, torusPairing (preparedParentChargeProbe q γ) (F γ) := by
    rw [quartic_finSum_lowForm K hκ.le hb' ht hK _ (preparedParentCellProbe_summableFirst D le_rfl q)]
    have h₀ := (printedPreparedTopBranchFibre_hasSum_sector D a k children 1 q).unique
      (hRaw a (ha.trans_le (min_le_left _ _)) k children 1 q)
    refine h₀.trans (congrArg (printedPreparedFibreFactor 4 * ·) (Finset.sum_congr rfl fun γ _ => ?_))
    let qγ := preparedParentChargeProbe q γ
    have hγ : qγ.color = γ := rfl
    have h := printedPreparedTopPlacementSymbol_pairing a τ 1 qγ
    rw [hγ] at h
    exact h
  have hcollapse : 2 * (U.localReadout t).quartic = F id 0 :=
    topPlacement_quartic_zeroMode D U a τ hjet
      (hU.pinned_summable hκ.le hb' ht 2 jetQuarticWord) hform
  have hread := jetPropagatorMark_readout_finSum K (fun _ => 1) κ b t t hκ hb' ht hK
  simp only [JetKernel.oneStep_smul_one, one_smul] at hread
  have hread' : (U.localReadout t).quartic = ∑ i, ((K i).localReadout t).quartic := by
    have h := congrArg (fun v => v.2.2) hread
    simpa [U, jetFlowLocalEncode, Prod.snd_sum] using h
  have hnorm (i : PrintedPreparedBareBranchSector children 1) :
      (((K i).normalize (1 + (z : ℂ))).localReadout t).quartic =
        rescaleEven z 1 * ((K i).localReadout t).quartic := by
    change ((K i).normalize (1 + (z : ℂ))).symbol 3 id 0 = _ * (K i).symbol 3 id 0
    rw [JetKernel.symbol_normalize]
    simp [rescaleEven, inv_pow, Complex.ofReal_add]
  change 2 * (∑ i, (((K i).normalize (1 + (z : ℂ))).localReadout t).quartic) = rescaleEven z 1 * F id 0
  simp_rw [hnorm, ← Finset.mul_sum, ← hread']
  rw [mul_left_comm, hcollapse]

end TiltedIsing.Impl.Reference.GMT17Printed
