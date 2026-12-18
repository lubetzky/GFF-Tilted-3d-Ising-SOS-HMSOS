-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusFullCounts
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliarySmallTorus
import TiltedIsing.Impl.RG.RGMarkedOverlapUnrestrictedBudget
import TiltedIsing.Impl.RG.MarkedActivityBound
import TiltedIsing.Impl.RG.MarkedActivityNumerics
import TiltedIsing.Impl.RG.HmsosRgInputThinCount
import TiltedIsing.Impl.Interface.InterfaceGroupSixClassRootedAnalysis

/-! # Marked collection estimates with the complete lift-first envelopes -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter Topology TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀)

private theorem rootedPatternFilter_card_eq {T : RGTorusShape}
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ) (p : RGTorusPattern T → Prop)
    [DecidablePred p] :
    (Finset.univ.filter fun P => v ∈ rgTorusPatternSupport P ∧ p P ∧
      rgTorusPatternSize P = m).card = (rgTorusRootedPatterns T v m p).ncard := by
  have he : (↑(Finset.univ.filter fun P => v ∈ rgTorusPatternSupport P ∧ p P ∧
      rgTorusPatternSize P = m) : Set _) = rgTorusRootedPatterns T v m p := by
    ext P
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, rgTorusRootedPatterns,
      Set.mem_setOf_eq]
    tauto
  rw [← he, Set.ncard_coe_finset]

/-- The marked collection bound uses independent counts for witnesses and
fat constituents. This allows the planar branch of the actual torus reader. -/
private theorem marked_enhancedBudget_of_rootedFatCount
    (η θ : ℝ → ℝ) (hη : Tendsto η atTop (𝓝 0)) (hθ : Tendsto θ atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ ∃ rate : ℝ → ℝ, Tendsto rate atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ {n a b : ℕ+},
        historyRadius β ≤ c * flatTorusSystole n a b →
        ∀ (T : RGTorusShape) (hperiod : rgPeriodLattice T.basis = diagonalLattice n a b)
          (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ)
          (V : Finset (RGTorusEdgeOrbit T)) (ct cf : RGTorusPattern T → ℝ),
          (∀ P, 0 ≤ ct P ∧ 0 ≤ cf P ∧
            ct P ≤ Real.exp (-(β ^ (2 / 5 : ℝ) / 16) * (rgTorusPatternSize P : ℝ)) ∧
            cf P ≤ Real.exp (η β * (rgTorusPatternSize P : ℝ)) ∧
            (cf P ≠ 0 → interfaceHistoryBudget β ≤ (rgTorusPatternSize P : ℝ))) →
          (∀ v k, ((rgTorusRootedPatterns T v k (fun P => cf P ≠ 0)).ncard : ℝ) ≤
            Real.exp (θ β * (k : ℝ))) →
          (∑ W ∈ rgOuterWitnesses (interfaceRgMarkedFamily U β T hperiod) root m V,
            ∑ C ∈ rgInnerCollections W V, ∏ P ∈ C,
              (ct P * Real.exp ((β ^ (2 / 5 : ℝ) / 16) * (rgTorusPatternSize P : ℝ) / 2)
                + cf P)) ≤ Real.exp (rate β * (V.card : ℝ)) := by
  obtain ⟨Cw, c, _, hc, hrw, hw⟩ := interfaceRgMarkedFamily_rootedCount U
  let rwit := markedWitnessUniformRate Cw c (interfaceWitnessConstantOf U)
  let ε := fun β => |η β| + |rwit β| + |θ β|
  let ζ := markedDamping ε
  let a := fun β : ℝ => 4 * Real.exp (-((1 / 16 : ℝ) * β ^ (2 / 5 : ℝ)) / 3) +
    4 * Real.sqrt (historyBudget β) * Real.exp (-Real.sqrt (historyBudget β) / 2)
  let e := fun β => ζ β + 2 * a β + ε β +
    2 * (Real.log (interfaceHistoryBudget β) / interfaceHistoryBudget β)
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, rwit] using (hη.abs.add hrw.abs).add hθ.abs
  have hζ := markedDamping_tendsto_of_rate hε
  have ha := markedActivityMajorant_tendsto 4 (1 / 16) (by norm_num)
  have hB : Tendsto interfaceHistoryBudget atTop atTop := by
    unfold interfaceHistoryBudget
    exact historyBudget_tendsto_atTop.const_mul_atTop (by norm_num)
  have hlog : Tendsto (fun β => Real.log (interfaceHistoryBudget β) / interfaceHistoryBudget β)
      atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hB
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using h
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (((hζ.add (ha.const_mul 2)).add hε).add (hlog.const_mul 2))
  refine ⟨c, hc, e, he, ?_⟩
  filter_upwards [hw,
    hζ.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    historyBudget_tendsto_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    hB.eventually (eventually_ge_atTop (Real.exp 1)),
    markedThinRatios_eventually 729 (1 / 16) (by norm_num)] with
    β hwβ hζ₁ hbpos hBexp hrat
  intro n a₁ a₂ hs T hperiod root m V ct cf hb hcfCount
  let A := β ^ (2 / 5 : ℝ) / 16
  let marked := interfaceRgMarkedFamily U β T hperiod
  let g : RGTorusPattern T → ℝ := fun P =>
    ct P * Real.exp (A * (rgTorusPatternSize P : ℝ) / 2) + cf P
  change (∑ W ∈ rgOuterWitnesses marked root m V, ∑ C ∈ rgInnerCollections W V,
    ∏ P ∈ C, g P) ≤ Real.exp (e β * (V.card : ℝ))
  by_cases houter : (rgOuterWitnesses marked root m V).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp houter, Finset.sum_empty]
    exact Real.exp_nonneg _
  obtain ⟨W, hW⟩ := houter
  have hBV := (interfaceRgAbsoluteInsertion_support U β T hperiod root m V W hW).2.2.2.2.2
  have hεβ : 0 ≤ ε β := by dsimp [ε]; positivity
  have hbε : η β ≤ ε β := by dsimp [ε]; linarith [le_abs_self (η β), abs_nonneg (rwit β), abs_nonneg (θ β)]
  have hwε : rwit β ≤ ε β := by
    dsimp [ε]
    linarith [le_abs_self (rwit β), abs_nonneg (η β), abs_nonneg (θ β)]
  have htε : θ β ≤ ε β := by
    dsimp [ε]
    linarith [le_abs_self (θ β), abs_nonneg (η β), abs_nonneg (rwit β)]
  have hζpos : 0 < ζ β := by
    unfold ζ markedDamping
    exact add_pos_of_nonneg_of_pos (by positivity) (inv_pos.mpr (Real.sqrt_pos.mpr hbpos))
  have hεζ : 4 * ε β ≤ ζ β := by
    unfold ζ markedDamping
    exact le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hBB := historyBudget_le_interfaceHistoryBudget β
  have hcount (v : QuotientHexVertex (rgPeriodLattice T.basis)) (k : ℕ) :
      ((rgTorusRootedPatterns T v k (fun W => W ∈ marked)).ncard : ℝ) ≤ Real.exp (ε β * k) := by
    let X := rgTorusRootedPatterns T v k (fun W => W ∈ marked)
    change (X.ncard : ℝ) ≤ _
    by_cases hX : X.Nonempty
    · obtain ⟨W', hW'⟩ := hX
      have hBk : interfaceHistoryBudget β ≤ (k : ℝ) := by
        have h := interfaceRgMarkedFamily_size U β T hperiod hW'.2.1
        rwa [hW'.1] at h
      have hk : 0 < k := by exact_mod_cast (hbpos.trans_le (hBB.trans hBk))
      exact (hwβ n a₁ a₂ T hperiod v ⟨k, hk⟩ hs hBk).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hwε (Nat.cast_nonneg _)))
    · rw [Set.not_nonempty_iff_eq_empty.mp hX, Set.ncard_empty, Nat.cast_zero]
      exact Real.exp_nonneg _
  have hroot (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
      unrestrictedTorusRootActivity v ct cf A (ζ β) ≤ a β := by
    have hact := unrestrictedTorusRootActivity_le_of_envelopeBounds v ct cf A
      (interfaceHistoryBudget β) 729 (ε β) (ζ β) (by norm_num) (hbpos.le.trans hBB)
      hεβ hζpos hζ₁ hεζ
      (by simpa [A, div_eq_mul_inv, mul_comm] using hrat.1)
      (by simpa [A, div_eq_mul_inv, mul_comm] using hrat.2)
      (fun P => (hb P).2.2.1) ?_ ?_ ?_ ?_
    · have harg : -ζ β * interfaceHistoryBudget β / 2 ≤ -ζ β * historyBudget β / 2 := by
        have h := mul_le_mul_of_nonpos_left hBB (neg_nonpos.mpr hζpos.le)
        linarith
      have htail := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg)
        (inv_nonneg.mpr hζpos.le)).trans
        (markedDamping_tail_bound_of_nonneg (historyBudget β) (ε β) hbpos hεβ)
      apply hact.trans
      have hthin : Real.exp (-A / 3) = Real.exp (-((1 / 16 : ℝ) * β ^ (2 / 5 : ℝ)) / 3) := by
        congr 1
        dsimp [A]
        ring
      rw [hthin]
      dsimp [a]
      nlinarith [Real.exp_nonneg (-((1 / 16 : ℝ) * β ^ (2 / 5 : ℝ)) / 3)]
    · intro P
      apply (hb P).2.2.2.1.trans
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hbε (Nat.cast_nonneg _))
    · exact fun P hP => (hb P).2.2.2.2 hP
    · intro k
      have hc₀ := hmsosRgRootedPatternCount T n a₁ a₂ hperiod v k
        (fun P => ct P ≠ 0)
      have hr : ((rgTorusRootedPatterns T v k (fun P => ct P ≠ 0)).ncard : ℝ) ≤ 729 ^ k := by
        exact_mod_cast hc₀
      convert hr using 3
      rw [← rootedPatternFilter_card_eq v k (fun P => ct P ≠ 0)]
    · intro k
      have hr := (hcfCount v k).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right htε (Nat.cast_nonneg _)))
      convert hr using 3
      rw [← rootedPatternFilter_card_eq v k (fun P => cf P ≠ 0)]
  have hg (P) : 0 ≤ g P :=
    add_nonneg (mul_nonneg (hb P).1 (Real.exp_nonneg _)) (hb P).2.1
  exact rgMarkedOverlapSum_le_of_unrestrictedRootActivityAndCount g g marked root m V
    (interfaceHistoryBudget β) (ε β) (ζ β) (a β) hζpos.le (by dsimp [a]; positivity)
    hεβ hBexp ((le_max_right _ _).trans hBV) hg hg (fun _ => le_rfl) hroot (by
      intro k
      rw [Finset.filter_congr_decidable, rootedPatternFilter_card_eq]
      exact hcount root k)

-- Statement (Definition 4.4 [`def:rg-witness`]).
-- For the complete coefficient's absolute thin and fat parts, the marked
-- overlap sum with the enhanced thin activity has a vanishing exponent.
theorem interfaceRgLiftFirstFullMarked_enhancedBudget
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ rate : ℝ → ℝ, Tendsto rate atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (hB : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
        {n a b : ℕ+} (hn : 1000 ≤ (n : ℕ)),
        ((a : ℝ) / n, (b : ℝ) / n) ∈ K →
        ∀ (hL : 2 ≤ ⌈β ^ (1 / 10 : ℝ)⌉₊) (hR : 2 ≤ historyRadius β)
          (T : RGTorusShape) (hshape : T = hmsosRgTorusShape n a b)
          (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
          (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ) (V : Finset (RGTorusEdgeOrbit T)),
          let ct := fun P => (interfaceRgTorusFullEnvelopeLiftFirst U K hK hn true β β _ hL _ hR T hΛ P).toReal
          let cf := fun P => (interfaceRgTorusFullEnvelopeLiftFirst U K hK hn false β β _ hL _ hR T hΛ P).toReal
          (∑ W ∈ rgOuterWitnesses (interfaceRgMarkedFamily U β T hΛ) root m V,
            ∑ C ∈ rgInnerCollections W V, ∏ P ∈ C,
              (ct P * Real.exp ((β ^ (2 / 5 : ℝ) / 16) * (rgTorusPatternSize P : ℝ) / 2)
                + cf P)) ≤ Real.exp (rate β * (V.card : ℝ)) := by
  obtain ⟨η, hη, he⟩ := interfaceRgTorusFullEnvelopeLiftFirst_real_bounds U K hK
  obtain ⟨θ, hθ, hf⟩ := interfaceRgTorusFullFatEnvelopeLiftFirst_rootedCount U K hK
  obtain ⟨_, _, hg⟩ := interfaceRgTorusFullFatEnvelopeLiftFirst_geometry U K hK
  obtain ⟨c, hc, rate, hr, hmarked⟩ := marked_enhancedBudget_of_rootedFatCount U η θ hη hθ
  refine ⟨rate, hr, ?_⟩
  filter_upwards [he, hf, hg, hmarked, auxiliaryLiftFirst_witnessScaleOrSmall K hK c hc] with β he hf hg hm hs
  intro hB n a b hn hk hL hR T hshape hΛ root m V ct cf
  rcases hs n a b hk with hrad | hcapacity
  · refine hm hrad T hΛ root m V ct cf (fun P => ?_) ?_
    · obtain ⟨h₁, h₂, _, ht, hf⟩ := he hB hn _ hL _ hR T hΛ P
      obtain ⟨_, _, hs⟩ := hg
      exact ⟨h₁, h₂, ht, hf, fun hP => (hs hn hL hR T hshape hΛ P hP).1⟩
    · exact hf hn hk hL hR T hshape hΛ
  · have hempty := interfaceRgMarkedFamily_eq_empty_of_smallTorus U β T hΛ hcapacity
    have hout : rgOuterWitnesses (interfaceRgMarkedFamily U β T hΛ) root m V = ∅ := by
      rw [hempty]
      simp [rgOuterWitnesses]
    rw [hout, Finset.sum_empty]
    exact Real.exp_nonneg _

end
end TiltedIsing.Impl.RG
