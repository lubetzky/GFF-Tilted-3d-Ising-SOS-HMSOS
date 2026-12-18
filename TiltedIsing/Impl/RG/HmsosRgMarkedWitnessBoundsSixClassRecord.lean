-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgMarkedWitnessBoundsSixClassTranslation
public import TiltedIsing.Impl.RG.RGMarkedOverlapUnrestrictedBudget
public import TiltedIsing.Impl.RG.MarkedActivitySize
public import TiltedIsing.Impl.RG.PeriodicMarkedFatGeometry

import Mathlib.Tactic

/-! # Full marked-witness record for the six-class family

The marked carrier here is the duplicate-free family of all connected
quotient patterns admitting the source six-class presentation. Its overlap
estimate uses a crude finite-volume bound below the marked-budget threshold
and the source unrestricted activity estimate above it.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Filter Topology
noncomputable section
open scoped Classical

local instance instDecidableEqSixClassRecordPattern (T : RGTorusShape) :
    DecidableEq (RGTorusPattern T) := Classical.decEq _
local instance instDecidableEqSixClassRecordPatternFamily (T : RGTorusShape) :
    DecidableEq (Finset (RGTorusPattern T)) := Classical.decEq _
local instance instDecidableEqSixClassRecordVertex (T : RGTorusShape) :
    DecidableEq (QuotientHexVertex (rgPeriodLattice T.basis)) := inferInstance

/-- A finite-volume overlap estimate without a lower bound on the marked size.
The source rooted-count rate is paid by summing sizes from zero through
`|U|`; `exp(|U|)` absorbs this polynomial factor. -/
theorem rgMarkedOverlapSum_le_of_unrestrictedRootActivityAndCountCrude
    {T : RGTorusShape} (q g : RGTorusPattern T → ℝ)
    (marked : Finset (RGTorusPattern T))
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (U : Finset (RGTorusEdgeOrbit T)) (ζ a E : ℝ)
    (hζ : 0 ≤ ζ) (ha : 0 ≤ a) (hE : 0 ≤ E)
    (hq : ∀ P, 0 ≤ q P) (hg : ∀ P, 0 ≤ g P)
    (hqg : ∀ P, q P ≤ g P)
    (hroot : ∀ v : QuotientHexVertex (rgPeriodLattice T.basis),
      (∑ P ∈ (Finset.univ : Finset (RGTorusPattern T)).filter
        (fun P => v ∈ rgTorusPatternSupport P),
        g P * Real.exp (-ζ * (rgTorusPatternSize P : ℝ))) ≤ a)
    (hcount : ∀ m : ℕ,
      (((Finset.univ : Finset (RGTorusPattern T)).filter (fun W =>
        root ∈ rgTorusPatternSupport W ∧ W ∈ marked ∧
          rgTorusPatternSize W = m)).card : ℝ) ≤ Real.exp (E * m)) :
    (∑ W ∈ marked.filter (fun W => root ∈ rgTorusPatternSupport W ∧
      s ≤ rgTorusPatternSize W ∧ W.1 ⊆ U),
      ∑ C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
        (IsRGMarkedOverlapFamily W.1 U), ∏ P ∈ C, q P) ≤
      Real.exp ((ζ + 2 * a + E + 1) * (U.card : ℝ)) := by
  classical
  let S := marked.filter (fun W => root ∈ rgTorusPatternSupport W ∧
    s ≤ rgTorusPatternSize W ∧ W.1 ⊆ U)
  have hsizeUpper (W : RGTorusPattern T) (hW : W ∈ S) :
      rgTorusPatternSize W ≤ U.card := by
    exact Finset.card_le_card (Finset.mem_filter.mp hW).2.2.2
  have hmaps (W : RGTorusPattern T) (hW : W ∈ S) :
      rgTorusPatternSize W ∈ Finset.range (U.card + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hsizeUpper W hW))
  have hgroup : (∑ W ∈ S, (1 : ℝ)) =
      ∑ m ∈ Finset.range (U.card + 1),
        ∑ W ∈ S with rgTorusPatternSize W = m, (1 : ℝ) :=
    (Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range (U.card + 1))
      hmaps (fun _ => (1 : ℝ))).symm
  have hfiber (m : ℕ) :
      ((S.filter (fun W => rgTorusPatternSize W = m)).card : ℝ) ≤
        Real.exp (E * (U.card : ℝ)) := by
    by_cases hne : (S.filter (fun W => rgTorusPatternSize W = m)).Nonempty
    · obtain ⟨W, hW⟩ := hne
      have hWS : W ∈ S := (Finset.mem_filter.mp hW).1
      have hWm : rgTorusPatternSize W = m := (Finset.mem_filter.mp hW).2
      have hWsize : (m : ℝ) ≤ (U.card : ℝ) := by
        rw [← hWm]
        exact_mod_cast hsizeUpper W hWS
      let F := (Finset.univ : Finset (RGTorusPattern T)).filter (fun W =>
        root ∈ rgTorusPatternSupport W ∧ W ∈ marked ∧
          rgTorusPatternSize W = m)
      have hsubset : (S.filter (fun W => rgTorusPatternSize W = m)) ⊆ F := by
        intro P hP
        have hPS := (Finset.mem_filter.mp hP).1
        have hPm := (Finset.mem_filter.mp hP).2
        have houter := (Finset.mem_filter.mp hPS).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨houter.1, (Finset.mem_filter.mp hPS).1, hPm⟩⟩
      have hcard := Finset.card_le_card hsubset
      have hcardR :
          ((S.filter (fun W => rgTorusPatternSize W = m)).card : ℝ) ≤
            (F.card : ℝ) := by exact_mod_cast hcard
      calc
        _ ≤ (F.card : ℝ) := hcardR
        _ ≤ Real.exp (E * m) := by simpa [F] using hcount m
        _ ≤ Real.exp (E * (U.card : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hWsize hE)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact Real.exp_nonneg _
  have hScard : (S.card : ℝ) ≤
      Real.exp ((E + 1) * (U.card : ℝ)) := by
    by_cases hU : U.card = 0
    · have hUempty : U = ∅ := Finset.card_eq_zero.mp hU
      subst U
      have hS : S = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro W hW
        have hWU := (Finset.mem_filter.mp hW).2.2.2
        have hWpos : 0 < W.1.card := Finset.card_pos.mpr W.2.1
        have : W.1.card ≤ 0 := by simpa using Finset.card_le_card hWU
        omega
      simp [hS]
    · have hUpos : 0 < U.card := Nat.pos_of_ne_zero hU
      have hcountSum : (S.card : ℝ) ≤
          ((U.card + 1 : ℕ) : ℝ) * Real.exp (E * (U.card : ℝ)) := by
        calc
          (S.card : ℝ) = ∑ W ∈ S, (1 : ℝ) := by simp
          _ = ∑ m ∈ Finset.range (U.card + 1),
              ∑ W ∈ S with rgTorusPatternSize W = m, (1 : ℝ) := hgroup
          _ ≤ ∑ m ∈ Finset.range (U.card + 1), Real.exp (E * (U.card : ℝ)) := by
            apply Finset.sum_le_sum
            intro m hm
            simpa using hfiber m
          _ = _ := by simp
      have hpoly : ((U.card + 1 : ℕ) : ℝ) ≤ Real.exp (U.card : ℝ) := by
        have hh := Real.add_one_le_exp (U.card : ℝ)
        have hcast : ((U.card + 1 : ℕ) : ℝ) = (U.card : ℝ) + 1 := by norm_num
        rw [hcast]
        exact hh
      calc
        (S.card : ℝ) ≤ ((U.card + 1 : ℕ) : ℝ) * Real.exp (E * (U.card : ℝ)) :=
          hcountSum
        _ ≤ Real.exp (U.card : ℝ) * Real.exp (E * (U.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
        _ = Real.exp ((E + 1) * (U.card : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have hinner (W : RGTorusPattern T) (hW : W ∈ S) :
      (∑ C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
        (IsRGMarkedOverlapFamily W.1 U), ∏ P ∈ C, q P) ≤
      Real.exp ((ζ + 2 * a) * (U.card : ℝ)) :=
    rgMarkedOverlapInner_le_of_unrestrictedRootActivity q g U W ζ a
      hζ ha hq hg hqg hroot ((Finset.mem_filter.mp hW).2.2.2)
  have hsum : (∑ W ∈ S,
      ∑ C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
        (IsRGMarkedOverlapFamily W.1 U), ∏ P ∈ C, q P) ≤
      Real.exp ((ζ + 2 * a + E + 1) * (U.card : ℝ)) := by
   calc
    _ ≤ (S.card : ℝ) * Real.exp ((ζ + 2 * a) * (U.card : ℝ)) := by
      calc
        _ ≤ ∑ W ∈ S, Real.exp ((ζ + 2 * a) * (U.card : ℝ)) :=
          Finset.sum_le_sum (fun W hW => hinner W hW)
        _ = _ := by simp
    _ ≤ Real.exp ((E + 1) * (U.card : ℝ)) *
        Real.exp ((ζ + 2 * a) * (U.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hScard (Real.exp_nonneg _)
    _ = Real.exp ((ζ + 2 * a + E + 1) * (U.card : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
  simpa [S] using hsum

/-- The constants and the full-range rooted count rate for the exact
six-class family (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
structure HmsosRgSixClassRecordCountData
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) where
  C : ℝ
  c : ℝ
  beta₁ : ℝ
  C_ge_one : 1 ≤ C
  c_pos : 0 < c
  rate_tendsto : Tendsto
    (hmsosRgSixClassCountRate C c hmsosRgSixClassConstant beta₁) atTop (𝓝 0)
  rooted_count : ∀ (β : ℝ) (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ),
      ((rgTorusRootedPatterns T root m (fun P =>
        P ∈ hmsosRgSixClassWitnessFamily K hK β T hT)).ncard : ℝ) ≤
        Real.exp ((hmsosRgSixClassCountRate C c hmsosRgSixClassConstant beta₁ β +
          (hmsosRgAdmissible K hK).shapeConstant / (T.scale : ℝ)) * (m : ℝ))

noncomputable def hmsosRgSixClassRecordCountData
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    HmsosRgSixClassRecordCountData K hK := by
  classical
  let h := hmsosRgSixClassRootedCount_parameters K hK
  let C := Classical.choose h
  have hCdata : ∃ c beta₁, 1 ≤ C ∧ 0 < c ∧
      Tendsto (hmsosRgSixClassCountRate C c hmsosRgSixClassConstant beta₁)
        atTop (𝓝 0) ∧
      ∀ (β : ℝ) (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange)
          (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
          (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ),
          ((rgTorusRootedPatterns T root m (fun P =>
            P ∈ hmsosRgSixClassWitnessFamily K hK β T hT)).ncard : ℝ) ≤
            Real.exp ((hmsosRgSixClassCountRate C c hmsosRgSixClassConstant
                beta₁ β +
              (hmsosRgAdmissible K hK).shapeConstant / (T.scale : ℝ)) *
              (m : ℝ)) := by
    exact Classical.choose_spec h
  let c := Classical.choose hCdata
  have hBetaData : ∃ beta₁, 1 ≤ C ∧ 0 < c ∧
      Tendsto (hmsosRgSixClassCountRate C c hmsosRgSixClassConstant beta₁)
        atTop (𝓝 0) ∧
      ∀ (β : ℝ) (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange)
          (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
          (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ),
          ((rgTorusRootedPatterns T root m (fun P =>
            P ∈ hmsosRgSixClassWitnessFamily K hK β T hT)).ncard : ℝ) ≤
            Real.exp ((hmsosRgSixClassCountRate C c hmsosRgSixClassConstant
                beta₁ β +
              (hmsosRgAdmissible K hK).shapeConstant / (T.scale : ℝ)) *
              (m : ℝ)) := by
    exact Classical.choose_spec hCdata
  let beta₁ := Classical.choose hBetaData
  have hprops := Classical.choose_spec hBetaData
  exact ⟨C, c, beta₁, hprops.1, hprops.2.1, hprops.2.2.1,
    hprops.2.2.2⟩

/-- The radius error in the explicit six-class fatness decomposition
(the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). The larger merged-fatness estimate
is used so its convergence is inherited from the established scale lemma. -/
noncomputable def hmsosRgSixClassRecordFatError (β : ℝ) : ℝ :=
  markedMergedFatnessError hmsosRgSixClassConstant β

/-- Fatness errors are nonnegative and tend to zero at the source scales. -/
theorem hmsosRgSixClassRecordFatError_tendsto :
    Tendsto hmsosRgSixClassRecordFatError atTop (𝓝 0) := by
  change Tendsto (fun β => markedMergedFatnessError
    hmsosRgSixClassConstant β) atTop (𝓝 0)
  exact markedMergedFatnessError_tendsto hmsosRgSixClassConstant

theorem hmsosRgSixClassRecordFatError_nonneg
    (β : ℝ) (hβ : 0 < β) : 0 ≤ hmsosRgSixClassRecordFatError β := by
  unfold hmsosRgSixClassRecordFatError markedMergedFatnessError
  have hR : 0 < historyRadius β := by
    unfold historyRadius
    have hpow : 0 < β ^ (1 / 100 : ℝ) :=
      Real.rpow_pos_of_pos hβ (1 / 100 : ℝ)
    exact_mod_cast Nat.ceil_pos.mpr hpow
  have hd : 0 ≤ historyThinThreshold β := by
    unfold historyThinThreshold
    positivity
  have hLB : 0 ≤ historyLength β / historyBudget β := by
    unfold historyLength historyBudget
    positivity
  have hK : 0 ≤ hmsosRgSixClassConstant :=
    le_trans (by norm_num) hmsosRgSixClassConstant_ge_one
  positivity

/-- The chosen marked exponential error. Its initial-interval branch is the
crude unrestricted animal estimate; the tail branch is the six-class
rooted entropy rate plus the original marked collection error. -/
noncomputable def hmsosRgSixClassRecordCountRate
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ) : ℝ :=
  hmsosRgSixClassCountRate
    (hmsosRgSixClassRecordCountData K hK).C
    (hmsosRgSixClassRecordCountData K hK).c
    hmsosRgSixClassConstant
    (hmsosRgSixClassRecordCountData K hK).beta₁ β

theorem hmsosRgSixClassRecordCountRate_nonneg
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ) :
    0 ≤ hmsosRgSixClassRecordCountRate K hK β := by
  unfold hmsosRgSixClassRecordCountRate hmsosRgSixClassCountRate
  split_ifs <;> first
    | exact Real.log_nonneg (by norm_num)
    | exact abs_nonneg _

noncomputable def hmsosRgSixClassRecordEpsilon
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ) : ℝ :=
  if β < hmsosRgMarkedThreshold K hK then
    (hmsosRgAdmissible K hK).epsilon β + 2 * Real.log 729 + 7 +
      hmsosRgSixClassRecordCountRate K hK β +
      hmsosRgSixClassRecordFatError β
  else
    hmsosRgMarkedEpsilon K hK β +
      hmsosRgSixClassCountRate
        (hmsosRgSixClassRecordCountData K hK).C
        (hmsosRgSixClassRecordCountData K hK).c
        hmsosRgSixClassConstant
        (hmsosRgSixClassRecordCountData K hK).beta₁ β +
      hmsosRgSixClassRecordFatError β

/-- The six-class error is positive on the admissible temperature range. -/
theorem hmsosRgSixClassRecordEpsilon_pos
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (β : ℝ) (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange) :
    0 < hmsosRgSixClassRecordEpsilon K hK β := by
  by_cases hcut : β < hmsosRgMarkedThreshold K hK
  · rw [hmsosRgSixClassRecordEpsilon, if_pos hcut]
    have hε := (hmsosRgAdmissible K hK).epsilon_pos β hβ
    have hlog : 0 ≤ Real.log 729 := Real.log_nonneg (by norm_num)
    have hrate := hmsosRgSixClassRecordCountRate_nonneg K hK β
    have hfat := hmsosRgSixClassRecordFatError_nonneg β
      ((hmsosRgAdmissible K hK).beta_positive β hβ)
    change 0 < (hmsosRgAdmissible K hK).epsilon β +
      2 * Real.log 729 + 7 + hmsosRgSixClassRecordCountRate K hK β +
        hmsosRgSixClassRecordFatError β
    have hcoarse : 0 ≤ 2 * Real.log 729 + 7 := by positivity
    have hrest : 0 ≤ 2 * Real.log 729 + 7 +
        hmsosRgSixClassRecordCountRate K hK β +
        hmsosRgSixClassRecordFatError β :=
      add_nonneg (add_nonneg hcoarse hrate) hfat
    have hle : (hmsosRgAdmissible K hK).epsilon β ≤
        (hmsosRgAdmissible K hK).epsilon β + 2 * Real.log 729 + 7 +
          hmsosRgSixClassRecordCountRate K hK β +
          hmsosRgSixClassRecordFatError β := by
      simpa [add_assoc] using
        (le_add_of_nonneg_right hrest :
          (hmsosRgAdmissible K hK).epsilon β ≤
            (hmsosRgAdmissible K hK).epsilon β +
              (2 * Real.log 729 + 7 + hmsosRgSixClassRecordCountRate K hK β +
                hmsosRgSixClassRecordFatError β))
    exact hε.trans_le hle
  · rw [hmsosRgSixClassRecordEpsilon, if_neg hcut]
    have hε := hmsosRgMarkedEpsilon_pos K hK β hβ
    have hrate := hmsosRgSixClassRecordCountRate_nonneg K hK β
    have hfat := hmsosRgSixClassRecordFatError_nonneg β
      ((hmsosRgAdmissible K hK).beta_positive β hβ)
    have hle : hmsosRgMarkedEpsilon K hK β ≤
        hmsosRgMarkedEpsilon K hK β +
          hmsosRgSixClassCountRate
            (hmsosRgSixClassRecordCountData K hK).C
            (hmsosRgSixClassRecordCountData K hK).c
            hmsosRgSixClassConstant
            (hmsosRgSixClassRecordCountData K hK).beta₁ β +
          hmsosRgSixClassRecordFatError β := by
      have hrate' : 0 ≤ hmsosRgSixClassCountRate
          (hmsosRgSixClassRecordCountData K hK).C
          (hmsosRgSixClassRecordCountData K hK).c
          hmsosRgSixClassConstant
          (hmsosRgSixClassRecordCountData K hK).beta₁ β := by
        simpa [hmsosRgSixClassRecordCountRate] using hrate
      nlinarith [hε, hrate', hfat]
    exact hε.trans_le hle

/-- The selected error vanishes: after the fixed marked threshold only
vanishing rates and the established six-class fatness error remain. -/
theorem hmsosRgSixClassRecordEpsilon_tendsto
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    Tendsto (hmsosRgSixClassRecordEpsilon K hK) atTop (𝓝 0) := by
  have htailRate := (hmsosRgSixClassRecordCountData K hK).rate_tendsto
  have hmarked := hmsosRgMarkedEpsilon_tendsto K hK
  have hfat := hmsosRgSixClassRecordFatError_tendsto
  have hsum : Tendsto (fun β => hmsosRgMarkedEpsilon K hK β +
      hmsosRgSixClassCountRate
        (hmsosRgSixClassRecordCountData K hK).C
        (hmsosRgSixClassRecordCountData K hK).c hmsosRgSixClassConstant
        (hmsosRgSixClassRecordCountData K hK).beta₁ β +
      hmsosRgSixClassRecordFatError β) atTop (𝓝 0) := by
    simpa [add_assoc] using hmarked.add (htailRate.add hfat)
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop (hmsosRgMarkedThreshold K hK)] with β hβ
  simp [hmsosRgSixClassRecordEpsilon, not_lt_of_ge hβ]

/-- Rooted all-pattern animal count in the exact generic torus carrier. -/
theorem hmsosRgSixClassRecord_allRootedCount
    (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ) :
    (((Finset.univ : Finset (RGTorusPattern T)).filter (fun P =>
      root ∈ rgTorusPatternSupport P ∧ rgTorusPatternSize P = m)).card : ℝ) ≤
      729 ^ m := by
  classical
  let F := (Finset.univ : Finset (RGTorusPattern T)).filter (fun P =>
    root ∈ rgTorusPatternSupport P ∧ rgTorusPatternSize P = m)
  let V := rgTorusRootedPatterns T root m (fun _ => True)
  have hsub : (F : Set (RGTorusPattern T)) ⊆ V := by
    intro P hP
    have hp := Finset.mem_filter.mp hP
    change rgTorusPatternSize P = m ∧ True ∧
      root ∈ rgTorusPatternSupport P
    exact ⟨hp.2.2, trivial, hp.2.1⟩
  have hcard := Set.ncard_le_ncard hsub (Set.toFinite V)
  rw [Set.ncard_coe_finset] at hcard
  have hcount := hmsosRgRootedPatternCount T n Θ₁ Θ₂ hL root m (fun _ => True)
  have hcast : (F.card : ℝ) ≤ (V.ncard : ℝ) := by exact_mod_cast hcard
  have hbase : (V.ncard : ℝ) ≤ (729 : ℝ) ^ m := by exact_mod_cast hcount
  simpa [F] using hcast.trans hbase

/-- Coefficient envelopes have a uniform crude rooted activity bound for all
admissible β. This is the initial-interval estimate used before the source
large-β damping hypotheses hold. -/
theorem hmsosRgSixClassRecord_crudeRootActivity
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) :
    unrestrictedTorusRootActivity root
      ((hmsosRgAdmissible K hK).torusThinEnvelope β () T hT)
      ((hmsosRgAdmissible K hK).torusFatEnvelope β () T hT)
      0 ((hmsosRgAdmissible K hK).epsilon β + Real.log 729 + 2) ≤ 2 := by
  classical
  let D := hmsosRgAdmissible K hK
  let ζ := D.epsilon β + Real.log 729 + 2
  let ct := D.torusThinEnvelope β () T hT
  let cf := D.torusFatEnvelope β () T hT
  let S := (Finset.univ : Finset (RGTorusPattern T)).filter
    (fun P => root ∈ rgTorusPatternSupport P)
  let wt : RGTorusPattern T → ℝ := fun P => ct P * Real.exp (-ζ *
    (rgTorusPatternSize P : ℝ))
  let wf : RGTorusPattern T → ℝ := fun P => cf P * Real.exp (-ζ *
    (rgTorusPatternSize P : ℝ))
  let qThin := Real.exp (-ζ)
  let qFat := Real.exp (D.epsilon β - ζ)
  have hβpos : 0 < β := D.beta_positive β hβ
  have hξ : () ∈ D.parameterRange := by simp [D, hmsosRgAdmissible, hmsosRgAssemble]
  have hA : 0 ≤ D.c₀ * Real.rpow β (2 / 5) :=
    mul_nonneg D.c₀_pos.le (Real.rpow_nonneg hβpos.le _)
  have hε : 0 ≤ D.epsilon β := (D.epsilon_pos β hβ).le
  have hct (P : RGTorusPattern T) : ct P ≤ 1 := by
    have hh := D.torus_thin_envelope β hβ () hξ T hT P
    dsimp [ct]
    have harg : -D.c₀ * Real.rpow β (2 / 5) *
        (rgTorusPatternSize P : ℝ) ≤ 0 := by
      have hh : -(D.c₀ * Real.rpow β (2 / 5)) *
          (rgTorusPatternSize P : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA) (Nat.cast_nonneg _)
      convert hh using 1 <;> ring
    exact hh.trans (Real.exp_le_one_iff.mpr harg)
  have hcf (P : RGTorusPattern T) : cf P ≤
      Real.exp (D.epsilon β * (rgTorusPatternSize P : ℝ)) := by
    simpa [cf, D] using D.torus_fat_envelope β hβ () hξ T hT P
  have hcount (m : ℕ) :
      (((S.filter (fun P => wt P ≠ 0)).filter
        (fun P => rgTorusPatternSize P = m)).card : ℝ) ≤ 729 ^ m := by
    let F := (Finset.univ : Finset (RGTorusPattern T)).filter (fun P =>
      root ∈ rgTorusPatternSupport P ∧ rgTorusPatternSize P = m)
    have hsub : ((S.filter (fun P => wt P ≠ 0)).filter
        (fun P => rgTorusPatternSize P = m)) ⊆ F := by
      intro P hP
      have hp := (Finset.mem_filter.mp hP).1
      have hs := (Finset.mem_filter.mp hP).2
      have hroot := (Finset.mem_filter.mp ((Finset.mem_filter.mp hp).1)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨hroot, hs⟩⟩
    have hc := Finset.card_le_card hsub
    have hcR :
        (((S.filter (fun P => wt P ≠ 0)).filter
          (fun P => rgTorusPatternSize P = m)).card : ℝ) ≤ (F.card : ℝ) :=
      by exact_mod_cast hc
    exact hcR.trans (hmsosRgSixClassRecord_allRootedCount T
      (hmsosRgShapePeriods T hT).1 (hmsosRgShapePeriods T hT).2.1
      (hmsosRgShapePeriods T hT).2.2
      (hmsosRgShapePeriods_lattice T hT) root m)
  have hcountFat (m : ℕ) :
      (((S.filter (fun P => wf P ≠ 0)).filter
        (fun P => rgTorusPatternSize P = m)).card : ℝ) ≤ 729 ^ m := by
    let F := (Finset.univ : Finset (RGTorusPattern T)).filter (fun P =>
      root ∈ rgTorusPatternSupport P ∧ rgTorusPatternSize P = m)
    have hsub : ((S.filter (fun P => wf P ≠ 0)).filter
        (fun P => rgTorusPatternSize P = m)) ⊆ F := by
      intro P hP
      have hp := (Finset.mem_filter.mp hP).1
      have hs := (Finset.mem_filter.mp hP).2
      have hroot := (Finset.mem_filter.mp ((Finset.mem_filter.mp hp).1)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨hroot, hs⟩⟩
    have hc := Finset.card_le_card hsub
    have hcR :
        (((S.filter (fun P => wf P ≠ 0)).filter
          (fun P => rgTorusPatternSize P = m)).card : ℝ) ≤ (F.card : ℝ) :=
      by exact_mod_cast hc
    exact hcR.trans (hmsosRgSixClassRecord_allRootedCount T
      (hmsosRgShapePeriods T hT).1 (hmsosRgShapePeriods T hT).2.1
      (hmsosRgShapePeriods T hT).2.2
      (hmsosRgShapePeriods_lattice T hT) root m)
  have hsize (P : RGTorusPattern T) (hP : P ∈ S) (hn : wt P ≠ 0) :
      1 ≤ rgTorusPatternSize P := by
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Finset.card_pos.mpr P.2.1))
  have hsizeFat (P : RGTorusPattern T) (hP : P ∈ S) (hn : wf P ≠ 0) :
      1 ≤ rgTorusPatternSize P := by
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Finset.card_pos.mpr P.2.1))
  have hwt (P : RGTorusPattern T) (hP : P ∈ S) : wt P ≤ qThin ^
      rgTorusPatternSize P := by
    have hz : 0 ≤ ζ := by dsimp [ζ]; positivity
    have hm : 0 ≤ (rgTorusPatternSize P : ℝ) := Nat.cast_nonneg _
    have hfirst : wt P ≤ Real.exp (-ζ * (rgTorusPatternSize P : ℝ)) := by
      dsimp [wt]
      calc
        ct P * Real.exp (-ζ * (rgTorusPatternSize P : ℝ)) ≤
            1 * Real.exp (-ζ * (rgTorusPatternSize P : ℝ)) :=
          by gcongr; exact hct P
        _ = Real.exp (-ζ * (rgTorusPatternSize P : ℝ)) := by ring
    have hexp : Real.exp (-ζ * (rgTorusPatternSize P : ℝ)) =
        qThin ^ rgTorusPatternSize P := by
      rw [← Real.exp_nat_mul]
      simp [qThin, mul_comm]
    exact hfirst.trans_eq hexp
  have hwf (P : RGTorusPattern T) (hP : P ∈ S) : wf P ≤ qFat ^
      rgTorusPatternSize P := by
    have hfirst : wf P ≤ Real.exp ((D.epsilon β - ζ) *
        (rgTorusPatternSize P : ℝ)) := by
      dsimp [wf]
      calc
        cf P * Real.exp (-ζ * (rgTorusPatternSize P : ℝ)) ≤
            Real.exp (D.epsilon β * (rgTorusPatternSize P : ℝ)) *
              Real.exp (-ζ * (rgTorusPatternSize P : ℝ)) := by
          gcongr
          exact hcf P
        _ = Real.exp ((D.epsilon β - ζ) * (rgTorusPatternSize P : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          ring
    have hexp : Real.exp ((D.epsilon β - ζ) * (rgTorusPatternSize P : ℝ)) =
        qFat ^ rgTorusPatternSize P := by
      rw [← Real.exp_nat_mul]
      simp [qFat, mul_comm]
    exact hfirst.trans_eq hexp
  have hratioThin : 0 ≤ (729 : ℝ) * qThin ∧
      (729 : ℝ) * qThin ≤ Real.exp (-2) := by
    have heq : (729 : ℝ) * qThin = Real.exp (-(D.epsilon β) - 2) := by
      dsimp [qThin, ζ]
      have h729 : (729 : ℝ) = Real.exp (Real.log 729) :=
        (Real.exp_log (by norm_num : (0 : ℝ) < 729)).symm
      calc
        (729 : ℝ) * Real.exp (-(D.epsilon β + Real.log 729 + 2)) =
            Real.exp (Real.log 729) *
              Real.exp (-(D.epsilon β + Real.log 729 + 2)) :=
          congrArg (fun z : ℝ => z * Real.exp
            (-(D.epsilon β + Real.log 729 + 2))) h729
        _ = Real.exp (Real.log 729 + -(D.epsilon β + Real.log 729 + 2)) := by
          rw [← Real.exp_add]
        _ = Real.exp (-(D.epsilon β) - 2) := by congr 1 <;> ring
    constructor
    · exact mul_nonneg (by norm_num) (Real.exp_nonneg _)
    · rw [heq]
      exact Real.exp_le_exp.mpr (by linarith)
  have hratioFat : 0 ≤ (729 : ℝ) * qFat ∧
      (729 : ℝ) * qFat = Real.exp (-2) := by
    have heq : (729 : ℝ) * qFat = Real.exp (-2) := by
      dsimp [qFat, ζ]
      have h729 : (729 : ℝ) = Real.exp (Real.log 729) :=
        (Real.exp_log (by norm_num : (0 : ℝ) < 729)).symm
      calc
        (729 : ℝ) * Real.exp
            (D.epsilon β - (D.epsilon β + Real.log 729 + 2)) =
            Real.exp (Real.log 729) * Real.exp
              (D.epsilon β - (D.epsilon β + Real.log 729 + 2)) :=
          congrArg (fun z : ℝ => z * Real.exp
            (D.epsilon β - (D.epsilon β + Real.log 729 + 2))) h729
        _ = Real.exp (Real.log 729 +
              (D.epsilon β - (D.epsilon β + Real.log 729 + 2))) := by
          rw [← Real.exp_add]
        _ = Real.exp (-2) := by congr 1 <;> ring
    exact ⟨mul_nonneg (by norm_num) (Real.exp_nonneg _), heq⟩
  have hexp2 : Real.exp (-2) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp 2 := Real.exp_pos _
    have hthree : 3 ≤ Real.exp 2 := by
      have hh := Real.add_one_le_exp (2 : ℝ)
      norm_num at hh ⊢
      linarith
    calc
      (Real.exp 2)⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hthree
      _ ≤ 1 / 2 := by norm_num
  have hratioTlt : (729 : ℝ) * qThin < 1 := by
    exact (hratioThin.2.trans_lt (lt_of_le_of_lt hexp2 (by norm_num)))
  have hratioFlt : (729 : ℝ) * qFat < 1 := by
    rw [hratioFat.2]
    exact lt_of_le_of_lt hexp2 (by norm_num)
  have hthinSum := markedSize_sum_le_of_fiberBounds S rgTorusPatternSize wt 1
    729 qThin (by norm_num) (Real.exp_nonneg _) hratioTlt
    hsize hwt hcount
  have hfatSum := markedSize_sum_le_of_fiberBounds S rgTorusPatternSize wf 1
    729 qFat (by norm_num) (Real.exp_nonneg _) hratioFlt
    hsizeFat hwf hcountFat
  have hsumThinLe : ((729 : ℝ) * qThin) ^ 1 /
      (1 - (729 : ℝ) * qThin) ≤ 1 := by
    have hr := hratioThin.2.trans hexp2
    have hden : 0 < 1 - (729 : ℝ) * qThin := by linarith
    rw [pow_one, div_le_iff₀ hden]
    nlinarith
  have hsumFatLe : ((729 : ℝ) * qFat) ^ 1 /
      (1 - (729 : ℝ) * qFat) ≤ 1 := by
    rw [hratioFat.2]
    have hden : 0 < 1 - Real.exp (-2) := by linarith [hexp2]
    rw [pow_one, div_le_iff₀ hden]
    nlinarith [hexp2]
  have hsumT : ∑ P ∈ S, wt P ≤ 1 := by
    calc
      _ ≤ ((729 : ℝ) * qThin) ^ 1 /
          (1 - (729 : ℝ) * qThin) := hthinSum
      _ ≤ 1 := hsumThinLe
  have hsumF : ∑ P ∈ S, wf P ≤ 1 := by
    calc
      _ ≤ ((729 : ℝ) * qFat) ^ 1 /
          (1 - (729 : ℝ) * qFat) := hfatSum
      _ ≤ 1 := hsumFatLe
  have hsum : ∑ P ∈ S, (wt P + wf P) ≤ 2 := by
    rw [Finset.sum_add_distrib]
    linarith
  change (∑ P ∈ S, (ct P * Real.exp (0 * (rgTorusPatternSize P : ℝ) / 2) +
      cf P) * Real.exp (-ζ * (rgTorusPatternSize P : ℝ))) ≤ 2
  have hterm : ∀ P ∈ S,
      (ct P * Real.exp (0 * (rgTorusPatternSize P : ℝ) / 2) + cf P) *
        Real.exp (-ζ * (rgTorusPatternSize P : ℝ)) = wt P + wf P := by
    intro P hP
    simp [wt, wf, ζ]
    ring
  rw [Finset.sum_congr rfl hterm]
  exact hsum

/-- The finite torus shape correction is absorbed by the minimum marked size
and the uniform bound on quotient pattern area. -/
theorem hmsosRgSixClassRecord_sizeConstant_pos
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    0 < hmsosRgMarkedSizeConstant K hK :=
  (Classical.choose_spec (hmsosRgMarked_uniform_patternSize_bound K hK)).1

theorem hmsosRgSixClassRecord_shapeEntropy_le
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (P : RGTorusPattern T)
    (hsize : historyBudget β ≤ (rgTorusPatternSize P : ℝ)) :
    (hmsosRgAdmissible K hK).shapeConstant / (T.scale : ℝ) ≤
      (hmsosRgAdmissible K hK).shapeConstant *
        Real.sqrt (hmsosRgMarkedSizeConstant K hK) /
          Real.sqrt (historyBudget β) := by
  let D := hmsosRgAdmissible K hK
  have hTK : T ∈ hmsosRgTori K := by
    simpa [D, hmsosRgAdmissible, hmsosRgAssemble] using hT
  have hMspec := Classical.choose_spec (hmsosRgMarked_uniform_patternSize_bound K hK)
  have hMpos : 0 < hmsosRgMarkedSizeConstant K hK :=
    hmsosRgSixClassRecord_sizeConstant_pos K hK
  have hM : (rgTorusPatternSize P : ℝ) ≤
      hmsosRgMarkedSizeConstant K hK * (T.scale : ℝ) ^ 2 :=
    hMspec.2 T hTK P
  have hbound : historyBudget β ≤
      hmsosRgMarkedSizeConstant K hK * (T.scale : ℝ) ^ 2 := hsize.trans hM
  have hscale : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hBpos : 0 < historyBudget β := by
    have hβpos := D.beta_positive β hβ
    unfold historyBudget
    positivity
  have hsqrtB : Real.sqrt (historyBudget β) ≤
      Real.sqrt (hmsosRgMarkedSizeConstant K hK) * (T.scale : ℝ) := by
    have hh := Real.sqrt_le_sqrt hbound
    rw [Real.sqrt_mul hMpos.le, Real.sqrt_sq_eq_abs, abs_of_nonneg hscale.le] at hh
    exact hh
  have hsqrtBpos : 0 < Real.sqrt (historyBudget β) := Real.sqrt_pos.mpr hBpos
  apply (div_le_div_iff₀ hscale hsqrtBpos).2
  have hh := mul_le_mul_of_nonneg_left hsqrtB D.shapeConstant_pos.le
  nlinarith [Real.sqrt_nonneg (historyBudget β)]

/-- Tail overlap estimate for the source six-class family. The inner activity
uses the unrestricted coefficient envelopes; the outer count uses the exact
six-class family (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem hmsosRgSixClassRecord_tailOverlap
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange)
    (hcut : hmsosRgMarkedThreshold K hK ≤ β)
    (hgood : hmsosRgMarkedGood K hK β)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (U : Finset (RGTorusEdgeOrbit T))
    (W : RGTorusPattern T)
    (hW : W ∈ hmsosRgSixClassWitnessFamily K hK β T hT)
    (hWroot : root ∈ rgTorusPatternSupport W)
    (hWs : s ≤ rgTorusPatternSize W)
    (hWU : W.1 ⊆ U)
    (hrootU : root ∈ rgTorusEdgeFamilySupport U)
    (hgate : max (s : ℝ) (historyBudget β) ≤ (U.card : ℝ)) :
    rgMarkedOverlapSum (hmsosRgAdmissible K hK) β () T hT
      (hmsosRgSixClassWitnessFamily K hK β T hT) root s U ≤
      Real.exp (hmsosRgSixClassRecordEpsilon K hK β * (U.card : ℝ)) := by
  classical
  let D := hmsosRgAdmissible K hK
  let marked := hmsosRgSixClassWitnessFamily K hK β T hT
  let A := D.c₀ * Real.rpow β (2 / 5)
  let ζ := hmsosRgMarkedDamping K hK β
  let ct := D.torusThinEnvelope β () T hT
  let cf := D.torusFatEnvelope β () T hT
  let q : RGTorusPattern T → ℝ := fun P => ct P + cf P
  let g : RGTorusPattern T → ℝ := fun P =>
    ct P * Real.exp (A * (rgTorusPatternSize P : ℝ) / 2) + cf P
  rcases hgood with ⟨_, hBexp, hζpos, hζ1, hthinHalf, hthinA, htail,
    hinv, hrateNonneg, haNonneg, herr⟩
  have hβpos : 0 < β := D.beta_positive β hβ
  have hξ : () ∈ D.parameterRange := by simp [D, hmsosRgAdmissible, hmsosRgAssemble]
  have hfatBudget : D.fatSize β = historyBudget β := by
    simp [D, hmsosRgAdmissible, hmsosRgAssemble]
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg D.c₀_pos.le (Real.rpow_nonneg hβpos.le _)
  have hWsize := hmsosRgSixClassWitnessFamily_size K hK β T hT W hW
  have hcorr := hmsosRgSixClassRecord_shapeEntropy_le K hK β hβ T hT W hWsize
  have hcorr' : D.shapeConstant / (T.scale : ℝ) ≤
      D.shapeConstant * Real.sqrt (hmsosRgMarkedSizeConstant K hK) /
        Real.sqrt (historyBudget β) := by simpa [D] using hcorr
  have hEρ : D.epsilon β + D.shapeConstant / (T.scale : ℝ) ≤
      hmsosRgMarkedRate K hK β := by
    change D.epsilon β + D.shapeConstant / (T.scale : ℝ) ≤
      D.epsilon β + D.shapeConstant * Real.sqrt
        (hmsosRgMarkedSizeConstant K hK) / Real.sqrt (historyBudget β)
    nlinarith [hcorr']
  have hεζ : 4 * (D.epsilon β + D.shapeConstant / (T.scale : ℝ)) ≤ ζ := by
    calc
      4 * (D.epsilon β + D.shapeConstant / (T.scale : ℝ)) ≤
          4 * hmsosRgMarkedRate K hK β :=
        mul_le_mul_of_nonneg_left hEρ (by norm_num)
      _ ≤ 4 * hmsosRgMarkedRate K hK β +
          (Real.sqrt (historyBudget β))⁻¹ :=
        le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = ζ := by simp [ζ, hmsosRgMarkedDamping, markedDamping,
        hmsosRgMarkedRate]
  have hactivity (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
      unrestrictedTorusRootActivity v ct cf A ζ ≤
        hmsosRgMarkedActivityMajorant K hK β := by
    have hact := hmsosRgUnrestrictedRootActivity_le K hK β hβ T hT v ζ
      hζpos hζ1 hεζ hthinHalf hthinA
    have hact' : unrestrictedTorusRootActivity v ct cf A ζ ≤
        2 * Real.exp (-A / 3) +
          4 * ζ⁻¹ * Real.exp (-ζ * D.fatSize β / 2) := by
      simpa [unrestrictedTorusRootActivity, A, ζ, ct, cf] using hact
    have htail' : ζ⁻¹ * Real.exp (-ζ * D.fatSize β / 2) ≤
        Real.sqrt (historyBudget β) *
          Real.exp (-Real.sqrt (historyBudget β) / 2) := by
      simpa [hfatBudget] using htail
    have hmajorant : 2 * Real.exp (-A / 3) +
        4 * ζ⁻¹ * Real.exp (-ζ * D.fatSize β / 2) ≤
        hmsosRgMarkedActivityMajorant K hK β := by
      have hthinEq : 2 * Real.exp (-A / 3) =
          2 * Real.exp (-(D.c₀ * Real.rpow β (2 / 5)) / 3) := by
        apply congrArg (fun z : ℝ => 2 * Real.exp z)
        dsimp [A]
      rw [hthinEq]
      have ht := mul_le_mul_of_nonneg_left htail'
        (by norm_num : (0 : ℝ) ≤ 4)
      have haEq : hmsosRgMarkedActivityMajorant K hK β =
          4 * Real.exp (-(D.c₀ * Real.rpow β (2 / 5)) / 3) +
          4 * Real.sqrt (historyBudget β) *
            Real.exp (-Real.sqrt (historyBudget β) / 2) := by
        simp [hmsosRgMarkedActivityMajorant, D, hmsosRgAdmissible,
          hmsosRgAssemble, hfatBudget] <;> ring
      rw [haEq]
      calc
        2 * Real.exp (-(D.c₀ * Real.rpow β (2 / 5)) / 3) +
            4 * ζ⁻¹ * Real.exp (-ζ * D.fatSize β / 2) =
          2 * Real.exp (-(D.c₀ * Real.rpow β (2 / 5)) / 3) +
            4 * (ζ⁻¹ * Real.exp (-ζ * D.fatSize β / 2)) := by ring
        _ ≤ 2 * Real.exp (-(D.c₀ * Real.rpow β (2 / 5)) / 3) +
            4 * (Real.sqrt (historyBudget β) *
              Real.exp (-Real.sqrt (historyBudget β) / 2)) :=
          add_le_add le_rfl ht
        _ ≤ 4 * Real.exp (-(D.c₀ * Real.rpow β (2 / 5)) / 3) +
            4 * (Real.sqrt (historyBudget β) *
              Real.exp (-Real.sqrt (historyBudget β) / 2)) := by
          have hpos := Real.exp_nonneg (-(D.c₀ * Real.rpow β (2 / 5)) / 3)
          nlinarith
        _ = 4 * Real.exp (-(D.c₀ * Real.rpow β (2 / 5)) / 3) +
            4 * Real.sqrt (historyBudget β) *
              Real.exp (-Real.sqrt (historyBudget β) / 2) := by ring
    exact hact'.trans hmajorant
  have hqnonneg (P : RGTorusPattern T) : 0 ≤ q P := by
    dsimp [q, ct, cf]
    exact add_nonneg (D.torus_envelopes_nonneg β hβ () hξ T hT P).1
      (D.torus_envelopes_nonneg β hβ () hξ T hT P).2
  have hgnonneg (P : RGTorusPattern T) : 0 ≤ g P := by
    dsimp [g, ct, cf]
    exact add_nonneg (mul_nonneg
      (D.torus_envelopes_nonneg β hβ () hξ T hT P).1 (Real.exp_nonneg _))
      (D.torus_envelopes_nonneg β hβ () hξ T hT P).2
  have hqg (P : RGTorusPattern T) : q P ≤ g P := by
    dsimp [q, g, ct, cf]
    have hctnonneg := (D.torus_envelopes_nonneg β hβ () hξ T hT P).1
    have harg : 0 ≤ A * (rgTorusPatternSize P : ℝ) / 2 := by positivity
    have hexp : 1 ≤ Real.exp (A * (rgTorusPatternSize P : ℝ) / 2) :=
      Real.one_le_exp harg
    nlinarith [mul_le_mul_of_nonneg_left hexp hctnonneg]
  have hrootActivity : ∀ v : QuotientHexVertex (rgPeriodLattice T.basis),
      (∑ P ∈ (Finset.univ : Finset (RGTorusPattern T)).filter
        (fun P => v ∈ rgTorusPatternSupport P),
        g P * Real.exp (-ζ * (rgTorusPatternSize P : ℝ))) ≤
          hmsosRgMarkedActivityMajorant K hK β := by
    intro v
    simpa [unrestrictedTorusRootActivity, g, ct, cf, A, ζ] using hactivity v
  let E := hmsosRgSixClassCountRate
      (hmsosRgSixClassRecordCountData K hK).C
      (hmsosRgSixClassRecordCountData K hK).c
      hmsosRgSixClassConstant
      (hmsosRgSixClassRecordCountData K hK).beta₁ β + D.shapeConstant / (T.scale : ℝ)
  have hE : 0 ≤ E := by
    dsimp [E]
    have hrate : 0 ≤ hmsosRgSixClassCountRate
      (hmsosRgSixClassRecordCountData K hK).C
      (hmsosRgSixClassRecordCountData K hK).c hmsosRgSixClassConstant
      (hmsosRgSixClassRecordCountData K hK).beta₁ β := by
      unfold hmsosRgSixClassCountRate
      split_ifs <;> first | exact Real.log_nonneg (by norm_num) | exact abs_nonneg _
    exact add_nonneg hrate (div_nonneg D.shapeConstant_pos.le
      (Nat.cast_nonneg _))
  have hcount : ∀ m : ℕ,
      (((Finset.univ : Finset (RGTorusPattern T)).filter (fun W =>
        root ∈ rgTorusPatternSupport W ∧ W ∈ marked ∧
          rgTorusPatternSize W = m)).card : ℝ) ≤ Real.exp (E * m) := by
    intro m
    let F := (Finset.univ : Finset (RGTorusPattern T)).filter (fun W =>
      root ∈ rgTorusPatternSupport W ∧ W ∈ marked ∧ rgTorusPatternSize W = m)
    have hsub : (F : Set (RGTorusPattern T)) ⊆
        rgTorusRootedPatterns T root m (fun P => P ∈ marked) := by
      intro P hP
      rcases (Finset.mem_filter.mp hP).2 with ⟨hrootP, hmarkP, hsizeP⟩
      change rgTorusPatternSize P = m ∧ P ∈ marked ∧
        root ∈ rgTorusPatternSupport P
      exact ⟨hsizeP, hmarkP, hrootP⟩
    have hcard := Set.ncard_le_ncard hsub
      (Set.toFinite (rgTorusRootedPatterns T root m (fun P => P ∈ marked)))
    rw [Set.ncard_coe_finset] at hcard
    have hcast : (F.card : ℝ) ≤
        (rgTorusRootedPatterns T root m (fun P => P ∈ marked)).ncard := by exact_mod_cast hcard
    have hbase := (hmsosRgSixClassRecordCountData K hK).rooted_count β hβ T hT root m
    have hbase' :
        ((rgTorusRootedPatterns T root m (fun P =>
          P ∈ hmsosRgSixClassWitnessFamily K hK β T hT)).ncard : ℝ) ≤
        Real.exp (E * m) := by
      simpa [E] using hbase
    exact hcast.trans hbase'
  have hBexp' : Real.exp 1 ≤ historyBudget β := hBexp
  have hBU : historyBudget β ≤ (U.card : ℝ) :=
    (le_max_right (s : ℝ) (historyBudget β)).trans hgate
  have hrootActivity' : ∀ v : QuotientHexVertex (rgPeriodLattice T.basis),
      (∑ P ∈ (Finset.univ : Finset (RGTorusPattern T)).filter
        (fun P => v ∈ rgTorusPatternSupport P),
        g P * Real.exp (-ζ * (rgTorusPatternSize P : ℝ))) ≤
          hmsosRgMarkedActivityMajorant K hK β := hrootActivity
  have houter := rgMarkedOverlapSum_le_of_unrestrictedRootActivityAndCount
    q g marked root s U (historyBudget β) E ζ
    (hmsosRgMarkedActivityMajorant K hK β)
    hζpos.le haNonneg hE hBexp' hBU hqnonneg hgnonneg hqg hrootActivity' hcount
  have hlog : 0 ≤ Real.log (historyBudget β) / historyBudget β := by
    have hBpos : 0 < historyBudget β := by unfold historyBudget; positivity
    apply div_nonneg
    · apply Real.log_nonneg
      have hBone : 1 ≤ historyBudget β := by
        calc
          (1 : ℝ) ≤ 2 := by norm_num
          _ ≤ Real.exp 1 := Real.exp_one_gt_two.le
          _ ≤ historyBudget β := hBexp
      exact hBone
    · exact hBpos.le
  have hbasebound : ζ + 2 * hmsosRgMarkedActivityMajorant K hK β +
      (D.epsilon β + D.shapeConstant / (T.scale : ℝ)) +
      2 * (Real.log (historyBudget β) / historyBudget β) ≤
      hmsosRgMarkedEpsilon K hK β := by
    have hh : ζ + 2 * hmsosRgMarkedActivityMajorant K hK β +
        (D.epsilon β + D.shapeConstant / (T.scale : ℝ)) +
        2 * (Real.log (historyBudget β) / historyBudget β) ≤
      hmsosRgMarkedCollectionError K hK β +
        Real.log (historyBudget β) / historyBudget β := by
      rw [hfatBudget] at *
      change 4 * hmsosRgMarkedRate K hK β +
        (Real.sqrt (historyBudget β))⁻¹ +
        2 * hmsosRgMarkedActivityMajorant K hK β +
        (D.epsilon β + D.shapeConstant / (T.scale : ℝ)) +
        2 * (Real.log (historyBudget β) / historyBudget β) ≤
        markedCollectionError (hmsosRgMarkedRate K hK)
        (hmsosRgMarkedActivityMajorant K hK) β +
          Real.log (historyBudget β) / historyBudget β +
          Real.log (historyBudget β) / historyBudget β
      dsimp [markedCollectionError, markedDamping]
      nlinarith [hEρ]
    have herr' : 0 ≤ hmsosRgMarkedCollectionError K hK β := herr
    rw [hmsosRgMarkedEpsilon, if_pos hcut, abs_of_nonneg herr']
    exact hh.trans (le_add_of_nonneg_right
      (inv_nonneg.mpr (Real.sqrt_nonneg (historyBudget β))))
  have hfinal : ζ + 2 * hmsosRgMarkedActivityMajorant K hK β +
      E + 2 * (Real.log (historyBudget β) / historyBudget β) ≤
      hmsosRgSixClassRecordEpsilon K hK β := by
    have hfatErr := hmsosRgSixClassRecordFatError_nonneg β hβpos
    have hh : ζ + 2 * hmsosRgMarkedActivityMajorant K hK β + E +
        2 * (Real.log (historyBudget β) / historyBudget β) ≤
      hmsosRgMarkedEpsilon K hK β +
        hmsosRgSixClassCountRate
          (hmsosRgSixClassRecordCountData K hK).C
          (hmsosRgSixClassRecordCountData K hK).c hmsosRgSixClassConstant
          (hmsosRgSixClassRecordCountData K hK).beta₁ β := by
      dsimp [E]
      have heps : 0 ≤ D.epsilon β := (D.epsilon_pos β hβ).le
      have hbaseNoEps : ζ + 2 * hmsosRgMarkedActivityMajorant K hK β +
          D.shapeConstant / (T.scale : ℝ) +
          2 * (Real.log (historyBudget β) / historyBudget β) ≤
          hmsosRgMarkedEpsilon K hK β := by
        nlinarith [hbasebound, heps]
      nlinarith [hbaseNoEps]
    rw [hmsosRgSixClassRecordEpsilon, if_neg (not_lt_of_ge hcut)]
    nlinarith [hh, hfatErr]
  have houter' :
      rgMarkedOverlapSum D β () T hT marked root s U ≤
        Real.exp ((ζ + 2 * hmsosRgMarkedActivityMajorant K hK β + E +
          2 * (Real.log (historyBudget β) / historyBudget β)) * (U.card : ℝ)) := by
    simpa [rgMarkedOverlapSum, q, ct, cf] using houter
  exact houter'.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hfinal (Nat.cast_nonneg _)))

/-- On the admissible β-range, the recorded error dominates the rooted-count
rate used for the exact marked family. -/
theorem hmsosRgSixClassRecordEpsilon_ge_countRate
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange) :
    hmsosRgSixClassRecordCountRate K hK β ≤
      hmsosRgSixClassRecordEpsilon K hK β := by
  by_cases hlow : β < hmsosRgMarkedThreshold K hK
  · rw [hmsosRgSixClassRecordEpsilon, if_pos hlow]
    have hε := (hmsosRgAdmissible K hK).epsilon_pos β hβ
    have hlog : 0 ≤ Real.log 729 := Real.log_nonneg (by norm_num)
    have hrate := hmsosRgSixClassRecordCountRate_nonneg K hK β
    have hfat := hmsosRgSixClassRecordFatError_nonneg β
      ((hmsosRgAdmissible K hK).beta_positive β hβ)
    dsimp [hmsosRgSixClassRecordCountRate]
    nlinarith
  · rw [hmsosRgSixClassRecordEpsilon, if_neg hlow]
    have hε := hmsosRgMarkedEpsilon_pos K hK β hβ
    have hfat := hmsosRgSixClassRecordFatError_nonneg β
      ((hmsosRgAdmissible K hK).beta_positive β hβ)
    dsimp [hmsosRgSixClassRecordCountRate]
    nlinarith

/-- The merged geometric error is at least the explicit single-witness
six-class error (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem hmsosRgSixClassRecordFatError_dominates_explicit
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange) :
    70 / historyRadius β + 32 * (hmsosRgSixClassConstant *
      (historyThinThreshold β + historyLength β / historyBudget β)) ≤
        hmsosRgSixClassRecordFatError β := by
  have hβpos := (hmsosRgAdmissible K hK).beta_positive β hβ
  have hR : 0 < historyRadius β := by
    have hh := (hmsosRgAdmissible K hK).fatRadius_pos β hβ
    simpa [hmsosRgAdmissible, hmsosRgAssemble] using hh
  have hB : 0 < historyBudget β := by
    unfold historyBudget
    positivity
  have hd : 0 ≤ historyThinThreshold β := by
    unfold historyThinThreshold
    exact Real.rpow_nonneg hβpos.le _
  have hℓ : 0 ≤ historyLength β / historyBudget β := by
    unfold historyLength historyBudget
    positivity
  have hKnonneg : 0 ≤ hmsosRgSixClassConstant :=
    le_trans (by norm_num) hmsosRgSixClassConstant_ge_one
  have hδ : 0 ≤ hmsosRgSixClassConstant *
      (historyThinThreshold β + historyLength β / historyBudget β) :=
    mul_nonneg hKnonneg (add_nonneg hd hℓ)
  have hbase : 0 ≤ 70 / historyRadius β + 32 *
      (hmsosRgSixClassConstant *
        (historyThinThreshold β + historyLength β / historyBudget β)) := by
    positivity
  unfold hmsosRgSixClassRecordFatError markedMergedFatnessError
  nlinarith

/-- The fat outer envelope is enabled when the root and both source size
cutoffs fit in the finite volume. -/
noncomputable def hmsosRgSixClassRecordOverlapFatEnvelope
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (_ξ : Unit) (T : RGTorusShape)
    (_hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (U : Finset (RGTorusEdgeOrbit T)) : ℝ :=
  if hgate : root ∈ rgTorusEdgeFamilySupport U ∧
      max (s : ℝ) (historyBudget β) ≤ (U.card : ℝ) then
    Real.exp (hmsosRgSixClassRecordEpsilon K hK β * (U.card : ℝ))
  else 0

theorem hmsosRgSixClassRecordSupport_mono {T : RGTorusShape}
    (P : RGTorusPattern T) (U : Finset (RGTorusEdgeOrbit T))
    (hPU : P.1 ⊆ U) :
    rgTorusPatternSupport P ⊆ rgTorusEdgeFamilySupport U := by
  intro v hv
  change v ∈ rgTorusEdgeFamilySupport P.1 at hv
  unfold rgTorusEdgeFamilySupport at hv ⊢
  obtain ⟨e, he, hv⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨e, hPU he, hv⟩

/-- A failed root or size gate leaves no six-class outer witnesses. -/
theorem hmsosRgSixClassRecordOuterFilter_eq_empty
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (U : Finset (RGTorusEdgeOrbit T))
    (habsence : root ∉ rgTorusEdgeFamilySupport U ∨
      (U.card : ℝ) < max (s : ℝ) (historyBudget β)) :
    (hmsosRgSixClassWitnessFamily K hK β T hT).filter (fun W =>
      root ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W ∧
        W.1 ⊆ U) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro W hW
  have hout := (Finset.mem_filter.mp hW).2
  have hmem := (Finset.mem_filter.mp hW).1
  have hWmem := (Finset.mem_filter.mp hmem).2
  have hWfam : W ∈ hmsosRgSixClassWitnessFamily K hK β T hT :=
    (mem_hmsosRgSixClassWitnessFamily K hK β T hT W).mpr hWmem
  have hWsize := hmsosRgSixClassWitnessFamily_size K hK β T hT W hWfam
  have hWsubset := hout.2.2
  have hsNat : rgTorusPatternSize W ≤ U.card := Finset.card_le_card hWsubset
  have hsReal : (rgTorusPatternSize W : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hsNat
  have hsReal' : (s : ℝ) ≤ (U.card : ℝ) := by
    have hss : (s : ℝ) ≤ (rgTorusPatternSize W : ℝ) := by
      exact_mod_cast hout.2.1
    exact hss.trans hsReal
  have hmax : max (s : ℝ) (historyBudget β) ≤ (U.card : ℝ) :=
    max_le_iff.mpr ⟨hsReal', hWsize.trans hsReal⟩
  have hrootU := hmsosRgSixClassRecordSupport_mono W U hWsubset hout.1
  rcases habsence with hroot | hsmall
  · exact hroot hrootU
  · exact (not_le_of_gt hsmall) hmax

/-- Initial-interval overlap bound from the unrestricted 729-animal estimate.
This handles every admissible β before the asymptotic source budget applies. -/
theorem hmsosRgSixClassRecord_crudeOverlap
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (U : Finset (RGTorusEdgeOrbit T)) :
    rgMarkedOverlapSum (hmsosRgAdmissible K hK) β () T hT
      (hmsosRgSixClassWitnessFamily K hK β T hT) root s U ≤
      Real.exp (((hmsosRgAdmissible K hK).epsilon β +
        2 * Real.log 729 + 7) * (U.card : ℝ)) := by
  classical
  let D := hmsosRgAdmissible K hK
  let marked := hmsosRgSixClassWitnessFamily K hK β T hT
  let ct := D.torusThinEnvelope β () T hT
  let cf := D.torusFatEnvelope β () T hT
  let q : RGTorusPattern T → ℝ := fun P => ct P + cf P
  let ζ := D.epsilon β + Real.log 729 + 2
  have hξ : () ∈ D.parameterRange := by simp [D, hmsosRgAdmissible, hmsosRgAssemble]
  have hζ : 0 ≤ ζ := by
    dsimp [ζ]
    have hε := D.epsilon_pos β hβ
    have hlog : 0 ≤ Real.log 729 := Real.log_nonneg (by norm_num)
    exact add_nonneg (add_nonneg hε.le hlog) (by norm_num)
  have ha : 0 ≤ (2 : ℝ) := by norm_num
  have hE : 0 ≤ Real.log 729 := Real.log_nonneg (by norm_num)
  have hq (P : RGTorusPattern T) : 0 ≤ q P := by
    dsimp [q, ct, cf]
    exact add_nonneg (D.torus_envelopes_nonneg β hβ () hξ T hT P).1
      (D.torus_envelopes_nonneg β hβ () hξ T hT P).2
  have hg (P : RGTorusPattern T) : 0 ≤ q P := hq P
  have hqg (P : RGTorusPattern T) : q P ≤ q P := le_rfl
  have hroot : ∀ v : QuotientHexVertex (rgPeriodLattice T.basis),
      (∑ P ∈ (Finset.univ : Finset (RGTorusPattern T)).filter
        (fun P => v ∈ rgTorusPatternSupport P),
        q P * Real.exp (-ζ * (rgTorusPatternSize P : ℝ))) ≤ 2 := by
    intro v
    have hh := hmsosRgSixClassRecord_crudeRootActivity K hK β hβ T hT v
    simpa [unrestrictedTorusRootActivity, q, ct, cf, ζ] using hh
  have hcount : ∀ m : ℕ,
      (((Finset.univ : Finset (RGTorusPattern T)).filter (fun W =>
        root ∈ rgTorusPatternSupport W ∧ W ∈ marked ∧
          rgTorusPatternSize W = m)).card : ℝ) ≤
        Real.exp (Real.log 729 * (m : ℝ)) := by
    intro m
    let F := (Finset.univ : Finset (RGTorusPattern T)).filter (fun W =>
      root ∈ rgTorusPatternSupport W ∧ W ∈ marked ∧ rgTorusPatternSize W = m)
    let G := (Finset.univ : Finset (RGTorusPattern T)).filter (fun W =>
      root ∈ rgTorusPatternSupport W ∧ rgTorusPatternSize W = m)
    have hsub : (F : Set (RGTorusPattern T)) ⊆
        rgTorusRootedPatterns T root m (fun _ => True) := by
      intro P hP
      rcases (Finset.mem_filter.mp hP).2 with ⟨hr, _, hm⟩
      change rgTorusPatternSize P = m ∧ True ∧
        root ∈ rgTorusPatternSupport P
      exact ⟨hm, trivial, hr⟩
    have hcard := Set.ncard_le_ncard hsub
      (Set.toFinite (rgTorusRootedPatterns T root m (fun _ => True)))
    rw [Set.ncard_coe_finset] at hcard
    have hcast : (F.card : ℝ) ≤
        (rgTorusRootedPatterns T root m (fun _ => True)).ncard := by exact_mod_cast hcard
    have hbase := hmsosRgSixClassRecord_allRootedCount T
      (hmsosRgShapePeriods T hT).1 (hmsosRgShapePeriods T hT).2.1
      (hmsosRgShapePeriods T hT).2.2 (hmsosRgShapePeriods_lattice T hT) root m
    have hpow : (729 : ℝ) ^ m = Real.exp (Real.log 729 * (m : ℝ)) := by
      calc
        (729 : ℝ) ^ m = (Real.exp (Real.log 729)) ^ m := by
          rw [Real.exp_log (by norm_num : (0 : ℝ) < 729)]
        _ = Real.exp (Real.log 729 * (m : ℝ)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
    have hbound : (G.card : ℝ) ≤ Real.exp (Real.log 729 * (m : ℝ)) := by
      simpa [G, hpow] using hbase
    have hFG : F ⊆ G := by
      intro P hP
      rcases (Finset.mem_filter.mp hP).2 with ⟨hr, _, hm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hr, hm⟩⟩
    have hcardFG : (F.card : ℝ) ≤ (G.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hFG
    exact hcardFG.trans hbound
  have houter := rgMarkedOverlapSum_le_of_unrestrictedRootActivityAndCountCrude
    q q marked root s U ζ 2 (Real.log 729)
    hζ ha hE hq hg hqg hroot hcount
  have harg : ζ + 2 * (2 : ℝ) + Real.log 729 + 1 ≤
      D.epsilon β + 2 * Real.log 729 + 7 := by
    dsimp [ζ]
    nlinarith
  have houter' : rgMarkedOverlapSum D β () T hT marked root s U ≤
      Real.exp ((ζ + 2 * (2 : ℝ) + Real.log 729 + 1) * (U.card : ℝ)) := by
    simpa [rgMarkedOverlapSum, q, ct, cf] using houter
  exact houter'.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right harg (Nat.cast_nonneg _)))

/-- The record's marked error absorbs the geometric fatness allowance. -/
theorem hmsosRgSixClassRecordEpsilon_ge_fatError
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange) :
    hmsosRgSixClassRecordFatError β ≤
      hmsosRgSixClassRecordEpsilon K hK β := by
  by_cases hlow : β < hmsosRgMarkedThreshold K hK
  · rw [hmsosRgSixClassRecordEpsilon, if_pos hlow]
    have hε := (hmsosRgAdmissible K hK).epsilon_pos β hβ
    have hlog : 0 ≤ Real.log 729 := Real.log_nonneg (by norm_num)
    have hrate := hmsosRgSixClassRecordCountRate_nonneg K hK β
    nlinarith
  · rw [hmsosRgSixClassRecordEpsilon, if_neg hlow]
    have hε := hmsosRgMarkedEpsilon_pos K hK β hβ
    have hrate := hmsosRgSixClassRecordCountRate_nonneg K hK β
    have hrate' : 0 ≤ hmsosRgSixClassCountRate
        (hmsosRgSixClassRecordCountData K hK).C
        (hmsosRgSixClassRecordCountData K hK).c
        hmsosRgSixClassConstant
        (hmsosRgSixClassRecordCountData K hK).beta₁ β := by
      simpa [hmsosRgSixClassRecordCountRate] using hrate
    nlinarith [hε, hrate']

theorem hmsosRgSixClassRecordRadius_pos
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange) :
    0 < historyRadius β / 2 := by
  have hh := (hmsosRgAdmissible K hK).fatRadius_pos β hβ
  have hR : 0 < historyRadius β := by
    simpa [hmsosRgAdmissible, hmsosRgAssemble] using hh
  exact div_pos hR (by norm_num)

theorem hmsosRgSixClassRecordRadius_tendsto
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    Tendsto (fun β => historyRadius β / 2) atTop atTop := by
  have hR : Tendsto historyRadius atTop atTop :=
    (hmsosRgVerifiedCore K hK).fatRadius_tendsto_top
  exact hR.atTop_div_const (by norm_num : (0 : ℝ) < 2)

/-- The completed marked-witness record with the source's six-class family
as its actual marked carrier. -/
noncomputable def hmsosRgMarkedWitnessBounds_sixClass
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    RGMarkedWitnessBounds (hmsosRgAdmissible K hK) := by
  classical
  let D := hmsosRgAdmissible K hK
  refine {
    marked := fun β _ T hT => hmsosRgSixClassWitnessFamily K hK β T hT
    markedThin := fun _ _ _ _ _ => False
    markedFat := fun β _ T hT P =>
      P ∈ hmsosRgSixClassWitnessFamily K hK β T hT
    marked_classified := ?_
    marked_translation_covariant := ?_
    marked_classes_translation_covariant := ?_
    epsilonMarked := hmsosRgSixClassRecordEpsilon K hK
    epsilonMarked_pos := hmsosRgSixClassRecordEpsilon_pos K hK
    epsilonMarked_tendsto_zero := hmsosRgSixClassRecordEpsilon_tendsto K hK
    markedRadius := fun β => historyRadius β / 2
    markedRadius_pos := hmsosRgSixClassRecordRadius_pos K hK
    markedRadius_tendsto_top := hmsosRgSixClassRecordRadius_tendsto K hK
    overlapThinEnvelope := fun _ _ _ _ _ _ _ => 0
    overlapFatEnvelope := hmsosRgSixClassRecordOverlapFatEnvelope K hK
    overlap_envelope_nonneg := ?_
    overlap_bound := ?_
    overlap_thin_bound := ?_
    overlap_fat_bound := ?_
    overlap_envelopes_vanish := ?_
    overlap_thin_root_count := ?_
    overlap_fat_size := ?_
    overlap_fat_shape := ?_
    overlap_fat_root_count := ?_ }
  · intro β ξ T hT P hP
    exact Or.inr hP
  · intro β ξ T hT P Q hPQ
    exact hmsosRgSixClassWitnessFamily_translation_covariant K hK β T hT P Q hPQ
  · intro β ξ T hT P Q hPQ
    exact ⟨Iff.rfl,
      hmsosRgSixClassWitnessFamily_translation_covariant K hK β T hT P Q hPQ⟩
  · intro β hβ ξ hξ T hT root s U hU
    constructor
    · simp
    · by_cases hgate : root ∈ rgTorusEdgeFamilySupport U ∧
        max (s : ℝ) (historyBudget β) ≤ (U.card : ℝ)
      · simpa [hmsosRgSixClassRecordOverlapFatEnvelope, hgate] using
          (Real.exp_nonneg
            (hmsosRgSixClassRecordEpsilon K hK β * (U.card : ℝ)))
      · have hgate' : ¬ (root ∈ rgTorusEdgeFamilySupport U ∧
            s ≤ U.card ∧ historyBudget β ≤ (U.card : ℝ)) := by
          rintro ⟨hr, hs, hb⟩
          apply hgate
          exact ⟨hr, max_le_iff.mpr ⟨by exact_mod_cast hs, hb⟩⟩
        simp [hmsosRgSixClassRecordOverlapFatEnvelope, hgate']
  · intro β hβ ξ hξ T hT root s U hU
    cases ξ
    let marked := hmsosRgSixClassWitnessFamily K hK β T hT
    by_cases hroot : root ∈ rgTorusEdgeFamilySupport U
    · by_cases hsize : max (s : ℝ) (historyBudget β) ≤ (U.card : ℝ)
      · by_cases hcut : hmsosRgMarkedThreshold K hK ≤ β
        · let hgood := hmsosRgMarkedThreshold_spec K hK β hcut
          let S := marked.filter (fun W => root ∈ rgTorusPatternSupport W ∧
            s ≤ rgTorusPatternSize W ∧ W.1 ⊆ U)
          by_cases hS : S.Nonempty
          · obtain ⟨W, hW⟩ := hS
            have hWmem : W ∈ marked := (Finset.mem_filter.mp hW).1
            have hWout := (Finset.mem_filter.mp hW).2
            have hbound := hmsosRgSixClassRecord_tailOverlap K hK β hβ hcut hgood
              T hT root s U W hWmem hWout.1 hWout.2.1 hWout.2.2 hroot hsize
            simpa [hmsosRgSixClassRecordOverlapFatEnvelope, hroot, hsize] using hbound
          · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
            have hzero : rgMarkedOverlapSum D β () T hT marked root s U = 0 := by
              simp [rgMarkedOverlapSum, S, hSempty, marked]
            rw [hzero]
            have hgate : root ∈ rgTorusEdgeFamilySupport U ∧
                max (s : ℝ) (historyBudget β) ≤ (U.card : ℝ) := ⟨hroot, hsize⟩
            have henv : hmsosRgSixClassRecordOverlapFatEnvelope K hK β () T hT
                root s U = Real.exp
                  (hmsosRgSixClassRecordEpsilon K hK β * (U.card : ℝ)) := by
              simp [hmsosRgSixClassRecordOverlapFatEnvelope, hgate]
            rw [henv]
            exact add_nonneg (by norm_num) (Real.exp_nonneg _)
        · have hcrude := hmsosRgSixClassRecord_crudeOverlap K hK β hβ T hT root s U
          have hcoarse : D.epsilon β + 2 * Real.log 729 + 7 ≤
              hmsosRgSixClassRecordEpsilon K hK β := by
            rw [hmsosRgSixClassRecordEpsilon, if_pos (lt_of_not_ge hcut)]
            have hε := D.epsilon_pos β hβ
            have hlog : 0 ≤ Real.log 729 := Real.log_nonneg (by norm_num)
            have hrate := hmsosRgSixClassRecordCountRate_nonneg K hK β
            have hfat := hmsosRgSixClassRecordFatError_nonneg β
              (D.beta_positive β hβ)
            nlinarith
          have hbound : rgMarkedOverlapSum D β () T hT marked root s U ≤
              Real.exp (hmsosRgSixClassRecordEpsilon K hK β * (U.card : ℝ)) := by
            have hcrude' : rgMarkedOverlapSum D β () T hT marked root s U ≤
                Real.exp ((D.epsilon β + 2 * Real.log 729 + 7) * (U.card : ℝ)) := by
              simpa [rgMarkedOverlapSum, marked] using hcrude
            exact hcrude'.trans (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_right hcoarse (Nat.cast_nonneg _)))
          simpa [hmsosRgSixClassRecordOverlapFatEnvelope, hroot, hsize] using hbound
      · have habsence : root ∉ rgTorusEdgeFamilySupport U ∨
            (U.card : ℝ) < max (s : ℝ) (historyBudget β) :=
          Or.inr (lt_of_not_ge hsize)
        have houter := hmsosRgSixClassRecordOuterFilter_eq_empty K hK β hβ T hT
          root s U habsence
        have hzero : rgMarkedOverlapSum D β () T hT marked root s U = 0 := by
          simp [rgMarkedOverlapSum, marked, houter]
        rw [hzero]
        have henv : hmsosRgSixClassRecordOverlapFatEnvelope K hK β () T hT
            root s U = 0 := by
          simp [hmsosRgSixClassRecordOverlapFatEnvelope, hroot, hsize]
        rw [henv]
        simp
    · have habsence : root ∉ rgTorusEdgeFamilySupport U ∨
          (U.card : ℝ) < max (s : ℝ) (historyBudget β) := Or.inl hroot
      have houter := hmsosRgSixClassRecordOuterFilter_eq_empty K hK β hβ T hT
        root s U habsence
      have hzero : rgMarkedOverlapSum D β () T hT marked root s U = 0 := by
        simp [rgMarkedOverlapSum, marked, houter]
      rw [hzero]
      have henv : hmsosRgSixClassRecordOverlapFatEnvelope K hK β () T hT
          root s U = 0 := by
        simp [hmsosRgSixClassRecordOverlapFatEnvelope, hroot]
      rw [henv]
      simp
  · intro β hβ ξ hξ T hT root s U hU
    simp
    positivity
  · intro β hβ ξ hξ T hT root s U hU
    by_cases hgate : root ∈ rgTorusEdgeFamilySupport U ∧
        max (s : ℝ) (historyBudget β) ≤ (U.card : ℝ)
    · simp [hmsosRgSixClassRecordOverlapFatEnvelope, hgate]
    · have hgate' : ¬ (root ∈ rgTorusEdgeFamilySupport U ∧
          s ≤ U.card ∧ historyBudget β ≤ (U.card : ℝ)) := by
        rintro ⟨hr, hs, hb⟩
        apply hgate
        exact ⟨hr, max_le_iff.mpr ⟨by exact_mod_cast hs, hb⟩⟩
      simp [hmsosRgSixClassRecordOverlapFatEnvelope, hgate']
      positivity
  · intro β hβ ξ hξ T hT x s U hU habsence
    rcases habsence with hx | hsmall
    · simp [hmsosRgSixClassRecordOverlapFatEnvelope, hx]
    · have hnot : ¬ (x ∈ rgTorusEdgeFamilySupport U ∧
        max (s : ℝ) (historyBudget β) ≤ (U.card : ℝ)) := by
        rintro ⟨_, hgate⟩
        have hsmall' : (U.card : ℝ) < max (s : ℝ) (historyBudget β) := by
          simpa [D, hmsosRgAdmissible, hmsosRgAssemble] using hsmall
        exact (not_le_of_gt hsmall') hgate
      have hnot' : ¬ (x ∈ rgTorusEdgeFamilySupport U ∧
          s ≤ U.card ∧ historyBudget β ≤ (U.card : ℝ)) := by
        rintro ⟨hx, hs, hb⟩
        have hs' : (s : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hs
        apply hnot
        exact ⟨hx, max_le_iff.mpr ⟨hs', hb⟩⟩
      simp [hmsosRgSixClassRecordOverlapFatEnvelope, hnot']
  · intro β hβ ξ hξ T hT root m
    simp [rgTorusRootedPatterns]
    exact pow_nonneg D.C₀_pos.le m
  · intro β hβ ξ hξ T hT P hP
    exact hmsosRgSixClassWitnessFamily_size K hK β T hT P hP
  · intro β hβ ξ hξ T hT P hP hfat
    have hepsGeom := hmsosRgSixClassRecordFatError_dominates_explicit K hK β hβ
    have hepsRecord := hmsosRgSixClassRecordEpsilon_ge_fatError K hK β hβ
    have hgeom := hmsosRgSixClassWitnessFamily_fat_explicit K hK β T hT P hP hβ
    have hexplicitPos := hmsosRgSixClassRecordFatError_nonneg β
      (D.beta_positive β hβ)
    have hεsource : 0 < 70 / historyRadius β + 32 *
        (hmsosRgSixClassConstant *
          (historyThinThreshold β + historyLength β / historyBudget β)) := by
      have hR := hmsosRgSixClassRecordRadius_pos K hK β hβ
      have hKpos : 0 < hmsosRgSixClassConstant :=
        lt_of_lt_of_le (by norm_num) hmsosRgSixClassConstant_ge_one
      have hβpos := D.beta_positive β hβ
      have hthin : 0 ≤ historyThinThreshold β := by
        unfold historyThinThreshold
        exact Real.rpow_nonneg hβpos.le _
      have hratio : 0 ≤ historyLength β / historyBudget β := by
        unfold historyLength historyBudget
        positivity
      have hsum : 0 ≤ historyThinThreshold β +
          historyLength β / historyBudget β := add_nonneg hthin hratio
      have hshape : 0 ≤ hmsosRgSixClassConstant *
          (historyThinThreshold β + historyLength β / historyBudget β) :=
        mul_nonneg hKpos.le hsum
      have hrad : 0 < historyRadius β := by linarith
      have hfirst : 0 < 70 / historyRadius β := by positivity
      nlinarith
    have hmono := rgIsFatTorusPattern_mono_epsilon T P
      ⟨70 / historyRadius β + 32 * (hmsosRgSixClassConstant *
        (historyThinThreshold β + historyLength β / historyBudget β)), hεsource⟩
      ⟨hmsosRgSixClassRecordEpsilon K hK β,
        hmsosRgSixClassRecordEpsilon_pos K hK β hβ⟩
      ⟨historyRadius β / 2, hmsosRgSixClassRecordRadius_pos K hK β hβ⟩
      (le_trans hepsGeom (le_trans le_rfl hepsRecord)) hgeom
    exact hmono
  · intro β hβ ξ hξ T hT root m
    have hdata := (hmsosRgSixClassRecordCountData K hK).rooted_count β hβ T hT root m
    have heps := hmsosRgSixClassRecordEpsilon_ge_countRate K hK β hβ
    have hset : rgTorusRootedPatterns T root m (fun P =>
        P ∈ hmsosRgSixClassWitnessFamily K hK β T hT ∧
          P ∈ hmsosRgSixClassWitnessFamily K hK β T hT) =
      rgTorusRootedPatterns T root m (fun P =>
        P ∈ hmsosRgSixClassWitnessFamily K hK β T hT) := by
      ext P
      simp
    rw [hset]
    apply le_trans hdata
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa [hmsosRgSixClassRecordCountRate] using heps

/-- The record's marked field is the exact six-class family; the carrier is
duplicate-free, so distinct six-class presentations do not duplicate a
pattern (§4.1.3 [`sec:hmsos-rg-verification`]). -/
theorem hmsosRgMarkedWitnessBounds_sixClass_marked
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (β : ℝ) (ξ : Unit) (T : RGTorusShape)
    (hT : T ∈ (hmsosRgAdmissible K hK).tori) :
    (hmsosRgMarkedWitnessBounds_sixClass K hK).marked β ξ T hT =
      hmsosRgSixClassWitnessFamily K hK β T hT := by
  simp [hmsosRgMarkedWitnessBounds_sixClass]

/-!
### Statement — `hmsosRgMarkedWitnessBounds_sixClass`

Lean statement, verbatim:

```lean
noncomputable def hmsosRgMarkedWitnessBounds_sixClass
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    RGMarkedWitnessBounds (hmsosRgAdmissible K hK)
```

* The fixed enlarged constant and six-class witness family, with duplicate presentations
  removed, occur in `marked := fun β _ T hT => hmsosRgSixClassWitnessFamily K hK β T hT`
  (§4.1.3 [`sec:hmsos-rg-verification`]).
* The source quantifies the marked family by β and the fixed HMSOS setup; the `marked` field
  ranges over every β, parameter, admissible torus, and pattern. The exact family includes all
  connected patterns of size at least `Bβ` with the six-class representation, with duplicates
  removed (§4.1.3 [`sec:hmsos-rg-verification`]).
* The marked classification declares no thin witnesses and marks every member fat. The size,
  fat-shape, and fat rooted-count fields prove those clauses for every family member (Lemma 4.12 [`lem:marked-union-envelopes`]).
* Translation covariance is the transported six-class equivalence. The marked exponential error
  tends to zero and the marked radius is `Rβ/2` (Lemma 4.12 [`lem:marked-union-envelopes`]).
* The overlap fields give a nonnegative thin/fat split, the thin exponential bound, the fat
  exponential bound, and vanishing outside the root and size gates (Lemma 4.12 [`lem:marked-union-envelopes`]).
* The thin rooted count is bounded by `C₀^m`; the fat rooted count is controlled by the marked
  error plus the torus shape correction (Lemma 4.12 [`lem:marked-union-envelopes`]; the proof of Lemma 4.12 [`lem:marked-union-envelopes`]).
* The overlap bound sums over all connected partial matchings, including noncontractible
  supports. Below the marked threshold it uses the crude 729 rooted animal count; above it the
  unrestricted inner-envelope budget, the six-class rooted rate, and the shape correction apply
  (Lemma 4.12 [`lem:marked-union-envelopes`]).
* The rooted-count estimate holds on the full admissible β-range: `hmsosRgSixClassCountRate`
  uses `log 729` for β below its threshold and the vanishing source rate on the tail, so the
  admissible β-range need not start above that threshold (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]).
-/

end
end TiltedIsing.Impl.RG
