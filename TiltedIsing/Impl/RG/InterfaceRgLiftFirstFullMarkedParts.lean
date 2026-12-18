-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstFullMarkedCounts
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliarySmallTorus
import TiltedIsing.Impl.RG.RGMarkedFatUnionLemma
import TiltedIsing.Impl.RG.HmsosRgMarkedWitnessBounds
import TiltedIsing.Impl.RG.RGMarkedFatSupports
import TiltedIsing.Impl.RG.RGMarkedLabels
import TiltedIsing.Impl.RG.MarkedActivityNumerics
import TiltedIsing.Impl.RG.HmsosRgInputThinCount

/-! # Actual thin and fat marked insertions for lift-first coefficients -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal Topology
noncomputable section

-- Statement (Definition 4.4 [`def:rg-witness`] and 6965–6991).
-- The two labelled parts sum to the absolute insertion weight, obey the
-- thin decay and vanishing fat rate, and vanish outside the rooted union
-- and doubled minimum-size condition.
theorem interfaceRgLiftFirstFullMarked_parts_bound {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ rate : ℝ → ℝ, Tendsto rate atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (hB : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
        {n a b : ℕ+} (hn : 1000 ≤ (n : ℕ)),
        ((a : ℝ) / n, (b : ℝ) / n) ∈ K →
        ∀ (hL : 2 ≤ ⌈β ^ (1 / 10 : ℝ)⌉₊) (hR : 2 ≤ historyRadius β)
          (T : RGTorusShape) (hshape : T = hmsosRgTorusShape n a b)
          (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
          (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ) (V : Finset (RGTorusEdgeOrbit T)),
          let ct := fun P => (interfaceRgTorusFullEnvelopeLiftFirst
            U K hK hn true β β _ hL _ hR T hΛ P).toReal
          let cf := fun P => (interfaceRgTorusFullEnvelopeLiftFirst
            U K hK hn false β β _ hL _ hR T hΛ P).toReal
          let marked := interfaceRgMarkedFamily U β T hΛ
          let qt := rgMarkedThinPart ct cf marked root m (historyThinThreshold β) V
          let qf := rgMarkedFatPart ct cf marked root m (historyThinThreshold β) V
          (∑ W ∈ rgOuterWitnesses marked root m V, ∑ C ∈ rgInnerCollections W V,
            ∏ P ∈ C, (ct P + cf P)) = qt + qf ∧
          0 ≤ qt ∧ 0 ≤ qf ∧
          qt ≤ Real.exp (-(β ^ (3 / 10 : ℝ) / 64) * (V.card : ℝ)) ∧
          qf ≤ Real.exp (rate β * (V.card : ℝ)) ∧
          ((root ∉ rgTorusEdgeFamilySupport V ∨ (V.card : ℝ) < max (m : ℝ) (interfaceHistoryBudget β)) →
            qt = 0 ∧ qf = 0) := by
  obtain ⟨rate, hrate, hbudget⟩ := interfaceRgLiftFirstFullMarked_enhancedBudget U K hK
  refine ⟨rate, hrate, ?_⟩
  filter_upwards [hbudget, markedThinExponent_of_errorLimit hrate
    (show (0 : ℝ) < 1 / 16 by norm_num), eventually_ge_atTop (0 : ℝ)] with β hb hexponent hβ
  intro hB n a b hn hk hL hR T hshape hΛ root m V ct cf marked qt qf
  let A := β ^ (2 / 5 : ℝ) / 16
  obtain ⟨he, ht, hf, htb, hfb⟩ := rgMarkedParts_of_enhancedBound ct cf
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    marked root m (historyThinThreshold β) V A (rate β)
    (div_nonneg (Real.rpow_nonneg hβ _) (by norm_num)) (hb hB hn hk hL hR T hshape hΛ root m V)
  have hle : rate β - A * historyThinThreshold β / 2 ≤ -(β ^ (3 / 10 : ℝ) / 64) := by
    have hA : A = (1 / 16 : ℝ) * β ^ (2 / 5 : ℝ) := by dsimp [A]; ring
    rw [hA]
    apply hexponent.trans_eq
    rw [show (-(1 / 16 / 4) : ℝ) = -(64 : ℝ)⁻¹ by norm_num]
    ring
  refine ⟨he, ht, hf, htb.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))), hfb, ?_⟩
  intro h
  have hempty : rgOuterWitnesses marked root m V = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro W hW
    obtain ⟨_, _, _, _, hroot, hsize⟩ := interfaceRgAbsoluteInsertion_support U β T hΛ root m V W hW
    exact h.elim (fun hn => hn hroot) (fun hlt => (not_lt_of_ge hsize) hlt)
  have hlabels : rgMarkedLabels marked root m V = ∅ := by
    unfold rgMarkedLabels
    rw [hempty]
    simp
  simp [qt, qf, rgMarkedThinPart, rgMarkedFatPart, hlabels]

-- Statement (Definition 4.4 [`def:rg-witness`]).
-- The nonzero fat insertion has uniform flat-torus geometry. Use the
-- witness geometry on its marked member and the full fat-envelope geometry
-- on each other fat constituent, including constituents read in a planar chart.
theorem interfaceRgLiftFirstFullMarked_fatPart_isFat {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∃ (hε : 0 < ε β) (hr : 0 < historyRadius β / 2),
        ∀ {n a b : ℕ+} (hn : 1000 ≤ (n : ℕ)),
          ∀ (hL : 2 ≤ ⌈β ^ (1 / 10 : ℝ)⌉₊) (hR : 2 ≤ historyRadius β)
            (T : RGTorusShape) (hshape : T = hmsosRgTorusShape n a b)
            (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
            (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ) (P : RGTorusPattern T),
            let ct := fun Q => (interfaceRgTorusFullEnvelopeLiftFirst
              U K hK hn true β β _ hL _ hR T hΛ Q).toReal
            let cf := fun Q => (interfaceRgTorusFullEnvelopeLiftFirst
              U K hK hn false β β _ hL _ hR T hΛ Q).toReal
            rgMarkedFatPart ct cf (interfaceRgMarkedFamily U β T hΛ)
              root m (historyThinThreshold β) P.val ≠ 0 →
            rgIsFatTorusPattern T P ⟨ε β, hε⟩ ⟨historyRadius β / 2, hr⟩ := by
  obtain ⟨ε₀, hε₀, hg⟩ := interfaceRgTorusFullFatEnvelopeLiftFirst_geometry U K hK
  let ε := fun β => 64 * ε₀ β + interfaceRgMarkedGeometryError U β
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, mul_zero, zero_add] using (hε₀.const_mul 64).add (interfaceRgMarkedGeometryError_tendsto U)
  refine ⟨ε, hε, ?_⟩
  have hRad : Tendsto historyRadius atTop atTop := witnessPowerScale_atTop (by norm_num)
  filter_upwards [hg, eventually_gt_atTop (0 : ℝ), hRad.eventually_ge_atTop 2] with β hg hβ hR
  obtain ⟨hε₀β, hr, hg⟩ := hg
  have hδ : 0 ≤ historyThinThreshold β := Real.rpow_nonneg hβ.le _
  have hw : 0 < interfaceRgWitnessGeometryError U β := by
    unfold interfaceRgWitnessGeometryError
    have hRp : 0 < historyRadius β := by linarith
    have hlen : 0 ≤ historyLength β := by unfold historyLength; positivity
    exact add_pos_of_pos_of_nonneg (div_pos (by norm_num) hRp)
      (mul_nonneg (by norm_num) (mul_nonneg (interfaceWitnessConstantOf_nonneg U)
        (add_nonneg hδ (div_nonneg hlen (interfaceHistoryBudget_nonneg β)))))
  let e : {x : ℝ // 0 < x} := ⟨ε₀ β + interfaceRgWitnessGeometryError U β, add_pos hε₀β hw⟩
  let r : {x : ℝ // 0 < x} := ⟨historyRadius β / 2, hr⟩
  have heq : ε β = 64 * e.val + 32 * historyThinThreshold β := by
    dsimp only [ε, e, interfaceRgMarkedGeometryError]
    ring
  have hεp : 0 < ε β := by rw [heq]; linarith [e.property]
  refine ⟨hεp, hr, ?_⟩
  intro n a b hn hL hR T hshape hΛ root m P ct cf hP
  obtain ⟨W, C, G, hW, _, _, hWU, hC, hGC, hGmass, _, hFf⟩ :=
    rgMarkedFatPart_ne_zero ct cf _ root m (historyThinThreshold β) P.val hP
  have hCsz : ∑ Q ∈ C, rgTorusPatternSize Q ≤ P.val.card := by
    exact_mod_cast rgMarkedOverlapFamily_size_le hC
  have hWsz : rgTorusPatternSize W ≤ P.val.card := Finset.card_le_card hWU
  have hU : P.val = W.val ∪ ((C \ G) ∪ G).biUnion (fun Q => Q.val) := by
    rw [Finset.sdiff_union_of_subset hGC]
    exact hC.2.2.2.symm
  have hsize : rgTorusPatternSize W + ∑ Q ∈ C \ G, rgTorusPatternSize Q ≤ 2 * P.val.card := by
    have : ∑ Q ∈ C \ G, rgTorusPatternSize Q ≤ ∑ Q ∈ C, rgTorusPatternSize Q :=
      Finset.sum_le_sum_of_subset Finset.sdiff_subset
    omega
  have hfat : ∀ Q ∈ insert W (C \ G), rgIsFatTorusPattern T Q e r := by
    intro Q hQ
    rcases Finset.mem_insert.mp hQ with rfl | hQ
    · exact rgIsFatTorusPattern_mono_epsilon T Q _ _ _ (le_add_of_nonneg_left hε₀β.le)
        (interfaceRgMarkedFamily_isFat U hβ hR T hshape hΛ Q hW ⟨_, hw⟩ r rfl rfl)
    · exact rgIsFatTorusPattern_mono_epsilon T Q _ _ _ (le_add_of_nonneg_right hw.le)
        (hg hn hL hR T hshape hΛ Q (hFf Q hQ)).2
  have h := rgMarkedUnion_isFat P W (C \ G) G _ hδ e r hU hsize hGmass.le hfat
  exact rgIsFatTorusPattern_mono_epsilon T P _ _ _ heq.ge h

end
end TiltedIsing.Impl.RG
