-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RGMarkedLabels
public import TiltedIsing.Impl.RG.HmsosRgMarkedBigBeta
import TiltedIsing.Impl.RG.HmsosRgMarkedEnvelopeInstance
import TiltedIsing.Impl.Interface.InterfaceGroupSixClassRootedAnalysis
import TiltedIsing.Impl.RG.MarkedActivityBound
import TiltedIsing.Impl.RG.MarkedActivityNumerics

/-! # Numerical bounds for SOS marked collections on the full RG carrier -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Sos Interface Filter Topology
open scoped Classical
noncomputable section

private theorem rootedFilter_card {T : RGTorusShape}
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ)
    (p : RGTorusPattern T → Prop) [DecidablePred p] :
    (Finset.univ.filter fun P => x ∈ rgTorusPatternSupport P ∧ p P ∧
      rgTorusPatternSize P = m).card = (rgTorusRootedPatterns T x m p).ncard := by
  have he : (↑(Finset.univ.filter fun P => x ∈ rgTorusPatternSupport P ∧ p P ∧
      rgTorusPatternSize P = m) : Set _) = rgTorusRootedPatterns T x m p := by
    ext P
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      rgTorusRootedPatterns, Set.mem_setOf_eq]
    tauto
  rw [← he, Set.ncard_coe_finset]

/-- Numerical insertion bounds and the merged-support count use only
rooted counts of the constituents. This permits the SOS planar branch
and allows constituents with distinct containing references. -/
theorem sosRgMarkedNumerical_of_rootedCounts
    (rate : ℝ → ℝ) (hrate : Tendsto rate atTop (𝓝 0)) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (T : RGTorusShape)
        (ct cf : RGTorusPattern T → ℝ) (marked : Finset (RGTorusPattern T)),
      (∀ P, 0 ≤ ct P ∧ 0 ≤ cf P ∧
        ct P ≤ Real.exp (-((1 / 16 : ℝ) * β ^ (2 / 5 : ℝ)) * (rgTorusPatternSize P : ℝ)) ∧
        cf P ≤ Real.exp (rate β * (rgTorusPatternSize P : ℝ)) ∧
        (cf P ≠ 0 → historyBudget β ≤ (rgTorusPatternSize P : ℝ))) →
      (∀ P ∈ marked, historyBudget β ≤ (rgTorusPatternSize P : ℝ)) →
      (∀ x m, ((rgTorusRootedPatterns T x m (fun _ => True)).ncard : ℝ) ≤ 729 ^ m) →
      (∀ x m, ((rgTorusRootedPatterns T x m (fun P => cf P ≠ 0)).ncard : ℝ) ≤
        Real.exp (rate β * (m : ℝ))) →
      (∀ x m, ((rgTorusRootedPatterns T x m (fun P => P ∈ marked)).ncard : ℝ) ≤
        Real.exp (rate β * (m : ℝ))) →
      (∀ x s U,
        let qt := rgMarkedThinPart ct cf marked x s (hmsosRgMarkedDelta β) U
        let qf := rgMarkedFatPart ct cf marked x s (hmsosRgMarkedDelta β) U
        (∑ W ∈ rgOuterWitnesses marked x s U, ∑ C ∈ rgInnerCollections W U,
          ∏ P ∈ C, (ct P + cf P)) = qt + qf ∧
        0 ≤ qt ∧ 0 ≤ qf ∧
        qt ≤ Real.exp (-(1 / 16 : ℝ) * β ^ (3 / 10 : ℝ) * (U.card : ℝ)) ∧
        qf ≤ Real.exp (e β * (U.card : ℝ)) ∧
        ((x ∉ rgTorusEdgeFamilySupport U ∨ (U.card : ℝ) < max (s : ℝ) (historyBudget β)) →
          qt = 0 ∧ qf = 0)) ∧
      (∀ x s m, ((rgTorusRootedPatterns T x m (fun P => rgMarkedFatPart ct cf
        marked x s (hmsosRgMarkedDelta β) P.val ≠ 0)).ncard : ℝ) ≤ Real.exp (e β * m)) := by
  let ε := fun β => |rate β|
  let ζ := markedDamping ε
  let a := fun β : ℝ => 4 * Real.exp (-((1 / 16 : ℝ) * β ^ (2 / 5 : ℝ)) / 3) +
    4 * Real.sqrt (historyBudget β) * Real.exp (-Real.sqrt (historyBudget β) / 2)
  let l := fun β => Real.log (historyBudget β) / historyBudget β
  let e := fun β => ζ β + 2 * a β + ε β + 2 * l β
  let δ := hmsosRgMarkedDelta
  let q := fun β => δ β * (Real.log (1458 / δ β) + 2)
  have hε : Tendsto ε atTop (𝓝 0) := by simpa [ε] using hrate.abs
  have hζ := markedDamping_tendsto_of_rate hε
  have ha := markedActivityMajorant_tendsto 4 (1 / 16) (by norm_num)
  have hl : Tendsto l atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp historyBudget_tendsto_atTop
    simpa only [l, Function.comp_def, pow_one, one_mul, add_zero] using h
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (((hζ.add (ha.const_mul 2)).add hε).add (hl.const_mul 2))
  have hq : Tendsto q atTop (𝓝 0) := hmsosRgMarkedDeltaLog_tendsto
  refine ⟨fun β => e β + q β, by simpa using he.add hq, ?_⟩
  have hExp : ∀ᶠ β : ℝ in atTop, e β ≤ (1 / 16 : ℝ) * β ^ (3 / 10 : ℝ) := by
    filter_upwards [he.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 10)).eventually_ge_atTop 16]
      with β h₁ h₂
    linarith
  filter_upwards [hExp, hζ.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    historyBudget_tendsto_atTop.eventually_ge_atTop (Real.exp 1),
    markedThinRatios_eventually 729 (1 / 16) (by norm_num),
    eventually_ge_atTop ((4 : ℝ) ^ 10), eventually_gt_atTop (0 : ℝ)]
    with β hExp hζ₁ hBexp hratio hlarge hβ
  intro T ct cf marked hb hsize hall hcfCount hwCount
  let A := (1 / 16 : ℝ) * β ^ (2 / 5 : ℝ)
  let B := historyBudget β
  have hB := historyBudget_pos hβ
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (Real.rpow_nonneg hβ.le _)
  have hε₀ : 0 ≤ ε β := abs_nonneg _
  have hεle : rate β ≤ ε β := le_abs_self _
  have hζpos : 0 < ζ β := by
    unfold ζ markedDamping
    exact add_pos_of_nonneg_of_pos (by positivity) (inv_pos.mpr (Real.sqrt_pos.mpr hB))
  have hεζ : 4 * ε β ≤ ζ β := by
    unfold ζ markedDamping
    exact le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have ha₀ : 0 ≤ a β := by dsimp [a]; positivity
  have hd := hmsosRgMarkedDelta_pos hβ
  have hd₁ := hmsosRgMarkedDelta_le_one hlarge
  let dampingThin := Real.log (1458 / δ β)
  have hdampingThin : 0 ≤ dampingThin := Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith)
  have hq₀ : 0 ≤ q β := mul_nonneg hd.le (by linarith)
  have hrootCount (x : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ)
      (p : RGTorusPattern T → Prop) :
      ((rgTorusRootedPatterns T x m p).ncard : ℝ) ≤ 729 ^ m := by
    have hsub : rgTorusRootedPatterns T x m p ⊆ rgTorusRootedPatterns T x m (fun _ => True) :=
      fun P hP => ⟨hP.1, trivial, hP.2.2⟩
    exact (Nat.cast_le.mpr (Set.ncard_le_ncard hsub (Set.toFinite _))).trans (hall x m)
  have hw (x : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ) :
      ((Finset.univ.filter fun P => x ∈ rgTorusPatternSupport P ∧ P ∈ marked ∧
        rgTorusPatternSize P = m).card : ℝ) ≤ Real.exp (ε β * m) := by
    rw [rootedFilter_card]
    exact (hwCount x m).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hεle (Nat.cast_nonneg _)))
  have hactivity (f g : RGTorusPattern T → ℝ)
      (hf : ∀ P, f P ≤ Real.exp (-A * (rgTorusPatternSize P : ℝ)))
      (hg : ∀ P, g P ≤ Real.exp (ε β * (rgTorusPatternSize P : ℝ)))
      (hsub : ∀ P, g P ≠ 0 → cf P ≠ 0)
      (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
      unrestrictedTorusRootActivity x f g A (ζ β) ≤ a β := by
    have hact := unrestrictedTorusRootActivity_le_of_envelopeBounds x f g A B 729
      (ε β) (ζ β) (by norm_num) hB.le hε₀ hζpos hζ₁ hεζ hratio.1 hratio.2 hf hg
      (fun P hP => (hb P).2.2.2.2 (hsub P hP))
      (fun m => by
        rw [rootedFilter_card]
        exact hrootCount x m (fun P => f P ≠ 0)) (fun m => by
        rw [rootedFilter_card]
        have hle : rgTorusRootedPatterns T x m (fun P => g P ≠ 0) ⊆
            rgTorusRootedPatterns T x m (fun P => cf P ≠ 0) :=
          fun P hP => ⟨hP.1, hsub P hP.2.1, hP.2.2⟩
        exact (Nat.cast_le.mpr (Set.ncard_le_ncard hle (Set.toFinite _))).trans
          ((hcfCount x m).trans (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right hεle (Nat.cast_nonneg _)))))
    have ht : (ζ β)⁻¹ * Real.exp (-ζ β * B / 2) ≤
        Real.sqrt B * Real.exp (-Real.sqrt B / 2) := by
      simpa only [ζ, markedDamping, B] using markedDamping_tail_bound_of_nonneg B (ε β) hB hε₀
    have htail : 4 * (ζ β)⁻¹ * Real.exp (-ζ β * B / 2) ≤
        4 * Real.sqrt B * Real.exp (-Real.sqrt B / 2) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 4)
    change _ ≤ 4 * Real.exp (-A / 3) + 4 * Real.sqrt B * Real.exp (-Real.sqrt B / 2)
    refine hact.trans (add_le_add ?_ htail)
    linarith [Real.exp_nonneg (-A / 3)]
  have hcf (P : RGTorusPattern T) : cf P ≤ Real.exp (ε β * (rgTorusPatternSize P : ℝ)) :=
    (hb P).2.2.2.1.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hεle (Nat.cast_nonneg _)))
  have hW (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
      (U : Finset (RGTorusEdgeOrbit T)) (W : RGTorusPattern T)
      (hW : W ∈ rgOuterWitnesses marked x s U) :
      x ∈ rgTorusEdgeFamilySupport U ∧ max (s : ℝ) B ≤ (U.card : ℝ) := by
    obtain ⟨hm, hx, hs, hu⟩ := Finset.mem_filter.mp hW
    have hcard : (rgTorusPatternSize W : ℝ) ≤ U.card :=
      Nat.cast_le.mpr (Finset.card_le_card hu)
    exact ⟨hmsosRgSixClassRecordSupport_mono W U hu hx,
      max_le (le_trans (Nat.cast_le.mpr hs) hcard) ((hsize W hm).trans hcard)⟩
  constructor
  · intro x s U qt qf
    let g := fun P : RGTorusPattern T =>
      ct P * Real.exp (A * (rgTorusPatternSize P : ℝ) / 2) + cf P
    have hg (P : RGTorusPattern T) : 0 ≤ g P :=
      add_nonneg (mul_nonneg (hb P).1 (Real.exp_nonneg _)) (hb P).2.1
    have henh : (∑ W ∈ rgOuterWitnesses marked x s U, ∑ C ∈ rgInnerCollections W U,
        ∏ P ∈ C, g P) ≤ Real.exp (e β * (U.card : ℝ)) := by
      by_cases hn : (rgOuterWitnesses marked x s U).Nonempty
      · obtain ⟨W, hm⟩ := hn
        exact rgMarkedOverlapSum_le_of_unrestrictedRootActivityAndCount g g marked x s U
          B (ε β) (ζ β) (a β) hζpos.le ha₀ hε₀ hBexp
          ((le_max_right _ _).trans (hW x s U W hm).2) hg hg (fun _ => le_rfl)
          (hactivity ct cf (fun P => (hb P).2.2.1) hcf (fun _ h => h)) (by
            intro m
            rw [Finset.filter_congr_decidable]
            exact hw x m)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty]
        exact Real.exp_nonneg _
    obtain ⟨hs, ht, hf, hthin, hfat⟩ := rgMarkedParts_of_enhancedBound ct cf
      (fun P => (hb P).1) (fun P => (hb P).2.1) marked x s (δ β) U A (e β) hA henh
    refine ⟨hs, ht, hf, hthin.trans (Real.exp_le_exp.mpr ?_),
      hfat.trans (Real.exp_le_exp.mpr ?_), ?_⟩
    · apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      have hEq : A * δ β / 2 = 2 * (1/16 : ℝ) * β ^ (3 / 10 : ℝ) :=
        hmsosRgMarked_thinExponent hβ
      linarith
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hq₀) (Nat.cast_nonneg _)
    · intro hv
      have hempty : rgOuterWitnesses marked x s U = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro W hm
        obtain ⟨hx, hB⟩ := hW x s U W hm
        exact hv.elim (fun hn => hn hx) (fun hn => not_lt_of_ge hB hn)
      have hlabels : rgMarkedLabels marked x s U = ∅ := by
        unfold rgMarkedLabels
        rw [hempty]
        simp
      simp [qt, qf, rgMarkedThinPart, rgMarkedFatPart, hlabels]
  · intro x s m
    let S := rgTorusRootedPatterns T x m
      (fun P => rgMarkedFatPart ct cf marked x s (δ β) P.val ≠ 0)
    change (S.ncard : ℝ) ≤ _
    by_cases hS : S.Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.ncard_empty, Nat.cast_zero]
      exact Real.exp_nonneg _
    obtain ⟨P, hPm, hPf, _⟩ := hS
    obtain ⟨W, C, G, hWm, _, _, hWU, _⟩ := rgMarkedFatPart_ne_zero ct cf marked x s (δ β) P.val hPf
    have hBm : B ≤ (m : ℝ) := (hsize W hWm).trans (by
      have hle := Finset.card_le_card hWU
      exact_mod_cast hle.trans_eq hPm)
    let w := fun P : RGTorusPattern T =>
      if cf P ≠ 0 then Real.exp (ε β * (rgTorusPatternSize P : ℝ)) else 0
    have hfa (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
        attachedRootSum rgTorusPatternSupport rgTorusPatternSize (fun P => cf P ≠ 0)
          (ζ β - ε β) v ≤ a β := by
      have h := hactivity (fun _ => 0) w (fun _ => Real.exp_nonneg _) (fun P => by
        by_cases hp : cf P = 0
        · simp [w, hp, Real.exp_nonneg]
        · simp [w, hp])
        (fun P hp hzero => hp (by simp [w, hzero])) v
      refine le_trans ?_ h
      unfold attachedRootSum unrestrictedTorusRootActivity
      rw [Finset.sum_filter, Finset.sum_filter]
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro Q _
      by_cases hQ : cf Q ≠ 0
      · by_cases hv : v ∈ rgTorusPatternSupport Q
        · simp only [w, hv, true_and, and_true, ite_true, zero_mul, zero_add]
          rw [ite_eq_left hQ, ite_eq_left hQ, ← Real.exp_add]
          congr 1
          ring
        · simp [hv]
      · simp [w, hQ]
    have hta (v : QuotientHexVertex (rgPeriodLattice T.basis)) :=
      rgThinRootSum_le v (fun P => ct P ≠ 0) (δ β) hd hd₁ (fun m => by
        have hh := hrootCount v m (fun _ => True)
        rw [← rootedFilter_card] at hh
        simpa only [true_and, Finset.filter_congr_decidable] using hh)
    have hcount := rgMarkedFatSupports_ncard_le ct cf marked x s (δ β) m
      (ζ β - ε β) dampingThin (a β) (δ β)
      (Real.exp ((ε β + 2 * l β) * (m : ℝ))) (by linarith) hdampingThin ha₀ hd.le
      hfa hta (rgWitnessCard_le marked x m B (ε β) hε₀ hBexp hBm (by
        intro k
        rw [Finset.filter_congr_decidable]
        exact hw x k))
    refine hcount.trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [e, q, dampingThin]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg hε₀ hm]

end
end TiltedIsing.Impl.RG
