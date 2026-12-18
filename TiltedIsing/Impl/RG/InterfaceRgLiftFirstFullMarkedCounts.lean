-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstFullMarkedBudget
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliarySmallTorus
import TiltedIsing.Impl.RG.RGMarkedFatSupportCount
import TiltedIsing.Impl.RG.RGMarkedRootSums
import TiltedIsing.Impl.RG.HmsosRgInputThinCount
import TiltedIsing.Impl.RG.MarkedActivityNumerics
import TiltedIsing.Impl.Interface.InterfaceGroupSixClassRootedAnalysis
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Rooted support entropy of the interface marked insertion -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Filter Topology
open scoped Classical ENNReal

noncomputable section

private theorem markedFatPart_rootedCount_of_constituentCounts {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (θ : ℝ → ℝ) (hθ : Tendsto θ atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∃ rate : ℝ → ℝ, Tendsto rate atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ {n Θ₁ Θ₂ : ℕ+},
        historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
        ∀ (T : RGTorusShape)
        (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
        (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s m : ℕ)
        (ct cf : RGTorusPattern T → ℝ),
        (∀ Q, cf Q ≠ 0 → interfaceHistoryBudget β ≤ (rgTorusPatternSize Q : ℝ)) →
        (∀ v k, ((rgTorusRootedPatterns T v k (fun P => cf P ≠ 0)).ncard : ℝ) ≤
          Real.exp (θ β * (k : ℝ))) →
        ((rgTorusRootedPatterns T root m (fun P => rgMarkedFatPart ct cf
          (interfaceRgMarkedFamily U β T hL) root s (historyThinThreshold β) P.1 ≠ 0)).ncard : ℝ) ≤
          Real.exp (rate β * m) := by
  classical
  obtain ⟨C, c, _, hc, hrate, hcount⟩ := interfaceRgMarkedFamily_rootedCount U
  let ε := fun β => |markedWitnessUniformRate C c (interfaceWitnessConstantOf U) β| + |θ β|
  let ζ := markedDamping ε
  let a := fun β => 4 * Real.sqrt (historyBudget β) * Real.exp (-Real.sqrt (historyBudget β) / 2)
  let e := fun β => ζ β + 2 * a β +
    2 * (Real.log (interfaceHistoryBudget β) / interfaceHistoryBudget β) +
    historyThinThreshold β * (Real.log (1458 / historyThinThreshold β) + 2)
  have hε : Tendsto ε atTop (𝓝 0) := by simpa [ε] using hrate.abs.add hθ.abs
  have hζ := markedDamping_tendsto_of_rate hε
  have ha : Tendsto a atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 / 2) (by norm_num)).comp
      (Real.tendsto_sqrt_atTop.comp historyBudget_tendsto_atTop)
    convert h.const_mul (4 : ℝ) using 1 <;>
      simp [a, Function.comp_def, mul_assoc, neg_div, div_eq_mul_inv, mul_comm, mul_left_comm]
  have hB : Tendsto interfaceHistoryBudget atTop atTop := by
    unfold interfaceHistoryBudget
    exact historyBudget_tendsto_atTop.const_mul_atTop (by norm_num)
  have hlog : Tendsto (fun β => Real.log (interfaceHistoryBudget β) / interfaceHistoryBudget β)
      atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hB
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using h
  have hd : Tendsto historyThinThreshold atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)
  have hdlog : Tendsto (fun β => historyThinThreshold β *
      (Real.log (1458 / historyThinThreshold β) + 2)) atTop (𝓝 0) := by
    have hmulLog : Tendsto (fun x : ℝ => x * Real.log x) (𝓝 0) (𝓝 0) := by
      simpa using (Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto
    have h' := (hd.const_mul (Real.log 1458 + 2)).sub (hmulLog.comp hd)
    simp only [mul_zero, zero_mul, sub_zero] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hp
    have hn : historyThinThreshold β ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    rw [Real.log_div (by norm_num : (1458 : ℝ) ≠ 0) hn]
    simp only [Function.comp_def]
    ring
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (((hζ.add (ha.const_mul 2)).add (hlog.const_mul 2)).add hdlog)
  refine ⟨c, hc, e, he, ?_⟩
  filter_upwards [hcount, eventually_ge_atTop (1 : ℝ),
    hζ.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    historyBudget_tendsto_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    hB.eventually (eventually_ge_atTop (Real.exp 1))] with β hcnt hβ₁ hζ₁ hbpos hBexp
  intro n Θ₁ Θ₂ hs T hL root s m ct cf hfsize hfcount
  let marked := interfaceRgMarkedFamily U β T hL
  let δ := historyThinThreshold β
  let B := interfaceHistoryBudget β
  let S := rgTorusRootedPatterns T root m
    (fun P => rgMarkedFatPart ct cf marked root s δ P.1 ≠ 0)
  change (S.ncard : ℝ) ≤ _
  by_cases hS : S.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.ncard_empty, Nat.cast_zero]
    exact Real.exp_nonneg _
  obtain ⟨P, hPm, hPne, _⟩ := hS
  obtain ⟨W, _, _, hW, _, _, hWU, _⟩ := rgMarkedFatPart_ne_zero ct cf marked root s δ P.1 hPne
  have hBm : B ≤ (m : ℝ) := (interfaceRgMarkedFamily_size U β T hL hW).trans (by
    exact_mod_cast (show rgTorusPatternSize W ≤ m from hPm ▸ Finset.card_le_card hWU))
  have hδ : 0 < δ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hβ₁) _
  have hδ₁ : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hβ₁ (by norm_num)
  have hε₀ : 0 ≤ ε β := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hθe : θ β ≤ ε β := le_trans (le_abs_self _) (le_add_of_nonneg_left (abs_nonneg _))
  have hwe : markedWitnessUniformRate C c (interfaceWitnessConstantOf U) β ≤ ε β :=
    le_trans (le_abs_self _) (le_add_of_nonneg_right (abs_nonneg _))
  have hζp : 0 < ζ β := add_pos_of_nonneg_of_pos (by positivity)
    (inv_pos.mpr (Real.sqrt_pos.mpr hbpos))
  have hεζ : 4 * ε β ≤ ζ β :=
    le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hBB : historyBudget β ≤ B := by dsimp [B, interfaceHistoryBudget]; linarith
  have hcnt' (v : QuotientHexVertex (rgPeriodLattice T.basis)) (k : ℕ) :
      ((rgTorusRootedPatterns T v k (fun Q => Q ∈ marked)).ncard : ℝ) ≤ Real.exp (ε β * k) := by
    let F := rgTorusRootedPatterns T v k (fun Q => Q ∈ marked)
    change (F.ncard : ℝ) ≤ _
    by_cases hF : F.Nonempty
    · obtain ⟨Q, hQ⟩ := hF
      have hBk : B ≤ (k : ℝ) := by
        have h := interfaceRgMarkedFamily_size U β T hL hQ.2.1
        rwa [hQ.1] at h
      have hk : 0 < k := by exact_mod_cast hbpos.trans_le (hBB.trans hBk)
      exact (hcnt n Θ₁ Θ₂ T hL v ⟨k, hk⟩ hs hBk).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hwe (Nat.cast_nonneg _)))
    · rw [Set.not_nonempty_iff_eq_empty.mp hF, Set.ncard_empty, Nat.cast_zero]
      exact Real.exp_nonneg _
  have hfatRoot (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
      attachedRootSum rgTorusPatternSupport rgTorusPatternSize (fun Q => cf Q ≠ 0)
        (ζ β - ε β) v ≤ a β := by
    let F := Finset.univ.filter (fun Q => cf Q ≠ 0 ∧ v ∈ rgTorusPatternSupport Q)
    let w := fun Q : RGTorusPattern T => Real.exp ((ε β - ζ β) * rgTorusPatternSize Q)
    have hratio : Real.exp (ε β) * Real.exp (ε β - ζ β) < 1 := by
      rw [← Real.exp_add, Real.exp_lt_one_iff]
      linarith
    have hsum := markedSize_sum_le_of_fiberBounds F rgTorusPatternSize w ⌈B⌉₊
      (Real.exp (ε β)) (Real.exp (ε β - ζ β)) (Real.exp_nonneg _) (Real.exp_nonneg _) hratio
      (fun Q hQ _ => Nat.ceil_le.mpr (hfsize Q (Finset.mem_filter.mp hQ).2.1)) (fun Q _ => by
        rw [← Real.exp_nat_mul]
        exact le_of_eq (congrArg Real.exp (mul_comm _ _))) (fun k => by
        rw [← Real.exp_nat_mul, mul_comm]
        have hsub : (↑((F.filter (fun Q => w Q ≠ 0)).filter
            (fun Q => rgTorusPatternSize Q = k)) : Set _) ⊆
            rgTorusRootedPatterns T v k (fun Q => cf Q ≠ 0) := by
          intro Q hQ
          obtain ⟨hF, hQk⟩ := Finset.mem_filter.mp hQ
          obtain ⟨hcf, hv⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hF).1).2
          exact ⟨hQk, hcf, hv⟩
        have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_coe_finset] at hcard
        exact ((Nat.cast_le.mpr hcard).trans (hfcount v k)).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hθe (Nat.cast_nonneg _))))
    have heq : attachedRootSum rgTorusPatternSupport rgTorusPatternSize
        (fun Q => cf Q ≠ 0) (ζ β - ε β) v = ∑ Q ∈ F, w Q := by
      unfold attachedRootSum
      rw [show -(ζ β - ε β) = ε β - ζ β by ring]
      congr 1
      ext Q
      simp only [F, Finset.mem_filter]
    rw [heq]
    apply hsum.trans
    apply (markedSize_fatRatio B (ε β) (ζ β) (hbpos.le.trans hBB) hε₀ hζp hζ₁ hεζ).trans
    have harg : -ζ β * B / 2 ≤ -ζ β * historyBudget β / 2 := by
      have h := mul_le_mul_of_nonpos_left hBB (neg_nonpos.mpr hζp.le)
      linarith
    have ht := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg)
      (inv_nonneg.mpr hζp.le)).trans (markedDamping_tail_bound_of_nonneg _ _ hbpos hε₀)
    dsimp [a]
    linarith
  have hthinRoot (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
      attachedRootSum rgTorusPatternSupport rgTorusPatternSize (fun Q => ct Q ≠ 0)
        (Real.log (1458 / δ)) v ≤ δ := by
    apply rgThinRootSum_le v _ δ hδ hδ₁
    intro k
    have hsub : (↑(Finset.univ.filter (fun Q : RGTorusPattern T =>
        v ∈ rgTorusPatternSupport Q ∧ rgTorusPatternSize Q = k)) : Set _) ⊆
        rgTorusRootedPatterns T v k (fun _ => True) := by
      intro Q hQ
      obtain ⟨_, hv, hk⟩ := Finset.mem_filter.mp hQ
      exact ⟨hk, trivial, hv⟩
    have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at hcard
    have hncard := hmsosRgRootedPatternCount T n Θ₁ Θ₂ hL v k (fun _ => True)
    have hreal : ((rgTorusRootedPatterns T v k (fun _ => True)).ncard : ℝ) ≤ 729 ^ k := by
      exact_mod_cast hncard
    convert (Nat.cast_le.mpr hcard).trans hreal using 3 <;>
      (ext Q; simp only [Finset.mem_filter])
  have hWcount := rgWitnessCard_le marked root m B (ε β) hε₀ hBexp hBm (by
    intro k
    have hsub : (↑(Finset.univ.filter (fun Q : RGTorusPattern T =>
        root ∈ rgTorusPatternSupport Q ∧ Q ∈ marked ∧ rgTorusPatternSize Q = k)) : Set _) ⊆
        rgTorusRootedPatterns T root k (fun Q => Q ∈ marked) := by
      intro Q hQ
      obtain ⟨_, hv, hQm, hk⟩ := Finset.mem_filter.mp hQ
      exact ⟨hk, hQm, hv⟩
    have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at hcard
    convert (Nat.cast_le.mpr hcard).trans (hcnt' root k) using 3 <;>
      (ext Q; simp only [Finset.mem_filter]))
  have hmain := rgMarkedFatSupports_ncard_le ct cf marked root s δ m (ζ β - ε β)
    (Real.log (1458 / δ)) (a β) δ (Real.exp ((ε β + 2 * (Real.log B / B)) * m))
    (by linarith) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
    (by dsimp [a]; positivity) hδ.le hfatRoot hthinRoot hWcount
  refine hmain.trans (le_of_eq ?_)
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  dsimp [e, δ, B]
  ring

-- Statement (Definition 4.4 [`def:rg-witness`]).
-- Count rooted supports of the actual fat insertion, using the full
-- torus envelope in both branches and the doubled marked witness budget.
theorem interfaceRgLiftFirstFullMarked_rootedCount {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ rate : ℝ → ℝ, Tendsto rate atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ {n a b : ℕ+} (hn : 1000 ≤ (n : ℕ)),
        ((a : ℝ) / n, (b : ℝ) / n) ∈ K →
        ∀ (hL : 2 ≤ ⌈β ^ (1 / 10 : ℝ)⌉₊) (hR : 2 ≤ historyRadius β)
          (T : RGTorusShape) (hshape : T = hmsosRgTorusShape n a b)
          (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
          (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s m : ℕ),
          let ct := fun P => (interfaceRgTorusFullEnvelopeLiftFirst U K hK hn true β β _ hL _ hR T hΛ P).toReal
          let cf := fun P => (interfaceRgTorusFullEnvelopeLiftFirst U K hK hn false β β _ hL _ hR T hΛ P).toReal
          ((rgTorusRootedPatterns T root m (fun P => rgMarkedFatPart ct cf
            (interfaceRgMarkedFamily U β T hΛ) root s (historyThinThreshold β) P.val ≠ 0)).ncard : ℝ) ≤
              Real.exp (rate β * (m : ℝ)) := by
  obtain ⟨θ, hθ, hf⟩ := interfaceRgTorusFullFatEnvelopeLiftFirst_rootedCount U K hK
  obtain ⟨_, _, hg⟩ := interfaceRgTorusFullFatEnvelopeLiftFirst_geometry U K hK
  obtain ⟨c, hc, rate, hrate, hcount⟩ := markedFatPart_rootedCount_of_constituentCounts U θ hθ
  refine ⟨rate, hrate, ?_⟩
  filter_upwards [hf, hg, hcount, auxiliaryLiftFirst_witnessScaleOrSmall K hK c hc] with β hf hg hc hs
  intro n a b hn hk hL hR T hshape hΛ root s m ct cf
  rcases hs n a b hk with hrad | hcapacity
  · obtain ⟨_, _, hg⟩ := hg
    exact hc hrad T hΛ root s m ct cf (fun P hp => (hg hn hL hR T hshape hΛ P hp).1)
      (hf hn hk hL hR T hshape hΛ)
  · have hempty := interfaceRgMarkedFamily_eq_empty_of_smallTorus U β T hΛ hcapacity
    have hzero (P : RGTorusPattern T) :
        rgMarkedFatPart ct cf (interfaceRgMarkedFamily U β T hΛ)
          root s (historyThinThreshold β) P.val = 0 := by
      have hout : rgOuterWitnesses (interfaceRgMarkedFamily U β T hΛ) root s P.val = ∅ := by
        rw [hempty]
        simp [rgOuterWitnesses]
      have hlabels : rgMarkedLabels (interfaceRgMarkedFamily U β T hΛ) root s P.val = ∅ := by
        unfold rgMarkedLabels
        rw [hout]
        simp
      simp [rgMarkedFatPart, hlabels]
    have hE : rgTorusRootedPatterns T root m (fun P => rgMarkedFatPart ct cf
        (interfaceRgMarkedFamily U β T hΛ) root s (historyThinThreshold β) P.val ≠ 0) = ∅ := by
      ext P
      simp [rgTorusRootedPatterns, hzero]
    simp [hE, Real.exp_nonneg]

end
end TiltedIsing.Impl.RG
