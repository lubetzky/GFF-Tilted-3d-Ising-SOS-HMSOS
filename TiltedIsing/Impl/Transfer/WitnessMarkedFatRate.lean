-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMarkedThinRate
public import TiltedIsing.Impl.Transfer.WitnessFirstStepChartBudgetsAll
import Mathlib.Tactic

/-! # Rooted count for the marked fat rate

The size-by-size summation in the proof of Proposition 5.46 [`prop:witness-first-integration`], using the fat-support count of condition (W), Definition 4.4 [`def:rg-witness`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
  TiltedIsing.Impl.RG
open scoped Classical BigOperators ENNReal

/-- The marked fat activities, once bounded by `q^|P|`, sum by size with the
rooted fat-support count and vanish below the insertion threshold. -/
theorem witnessMarkedFatRate_le_of_pointwise {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (activity : RGTorusPattern T → ℝ≥0∞) (q : ℝ) (hq : 0 ≤ q)
    (hpoint : ∀ P, activity P ≤ if marked.fatEnvelope β ξ T hT x s P.1 ≠ 0 then
      ENNReal.ofReal (q ^ rgTorusPatternSize P) else 0) :
    (∑' P, activity P) ≤
      ∑ m ∈ Finset.univ.image (fun P : RGTorusPattern T => rgTorusPatternSize P),
        if max (s : ℝ) (D.fatSize β) ≤ m then
          ENNReal.ofReal ((Real.exp (marked.epsilonMarked β +
            D.shapeConstant / (T.scale : ℝ)) * q) ^ m) else 0 := by
  set t := fun P : RGTorusPattern T => marked.fatEnvelope β ξ T hT x s P.1
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun P _ => hpoint P).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun P : RGTorusPattern T => rgTorusPatternSize P)
    (t := Finset.univ.image (fun P : RGTorusPattern T => rgTorusPatternSize P))
    (fun P _ => Finset.mem_image_of_mem _ (Finset.mem_univ P))]
  refine Finset.sum_le_sum fun m _ => ?_
  have hinner : (∑ P ∈ Finset.univ.filter (fun P : RGTorusPattern T => rgTorusPatternSize P = m),
      (if t P ≠ 0 then ENNReal.ofReal (q ^ rgTorusPatternSize P) else 0)) =
      ((Finset.univ.filter (fun P : RGTorusPattern T =>
        rgTorusPatternSize P = m ∧ t P ≠ 0)).card : ℝ≥0∞) * ENNReal.ofReal (q ^ m) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_filter]
    rw [Finset.sum_congr rfl (g := fun _ => ENNReal.ofReal (q ^ m)) (fun P hP => by
      rw [(Finset.mem_filter.mp hP).2.1])]
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hinner]
  have hroot (P : RGTorusPattern T) (hP : t P ≠ 0) :
      x ∈ rgTorusPatternSupport P ∧ max (s : ℝ) (D.fatSize β) ≤ rgTorusPatternSize P := by
    by_contra h
    rw [not_and_or, not_le] at h
    exact hP (marked.envelopes_vanish β hβ ξ hξ T hT x s hs P.1
      (isConnectedRGPartialMatching_of_pattern P) h).2
  split_ifs with hmax
  · have hcount := marked.fat_support_count β hβ ξ hξ T hT x s hs m
    have hsub : (↑(Finset.univ.filter (fun P : RGTorusPattern T =>
        rgTorusPatternSize P = m ∧ t P ≠ 0)) : Set (RGTorusPattern T)) ⊆
        rgTorusRootedPatterns T x m (fun P => marked.fatEnvelope β ξ T hT x s P.1 ≠ 0) := by
      intro P hP
      have hP' := (Finset.mem_filter.mp (Finset.mem_coe.mp hP)).2
      exact ⟨hP'.1, hP'.2, (hroot P hP'.2).1⟩
    have hcard : ((Finset.univ.filter (fun P : RGTorusPattern T =>
        rgTorusPatternSize P = m ∧ t P ≠ 0)).card : ℝ) ≤
        Real.exp ((marked.epsilonMarked β + D.shapeConstant / (T.scale : ℝ)) * (m : ℝ)) := by
      rw [← Set.ncard_coe_finset]
      exact (Nat.cast_le.mpr (Set.ncard_le_ncard hsub (Set.toFinite _))).trans hcount
    rw [mul_pow, ENNReal.ofReal_mul' (pow_nonneg hq _), ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_right ?_ bot_le
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by simpa only [mul_comm] using hcard)
  · have hempty : Finset.univ.filter (fun P : RGTorusPattern T =>
        rgTorusPatternSize P = m ∧ t P ≠ 0) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun P _ hP => hmax ?_
      have h := (hroot P hP.2).2
      rwa [hP.1] at h
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]

/-- A chart margin with the internal traversal reserve gives the pointwise
exponential bound used by `witnessMarkedFatRate_le_of_pointwise`. -/
theorem witnessMarkedFatPlace_le_of_chartMargin {T : RGTorusShape}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (s ε c u p : ℝ) (hu : 0 ≤ u)
    (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (P : RGTorusPattern T) (ch : TorusFirstTreesInputChart P) (z : ℂ)
    (hmargin : ch.activity cut y (2 * s + ε) (c * Real.exp (2 * s + ε)) z W B ≤
      Real.exp (-p * (rgTorusPatternSize P : ℝ))) :
    witnessChartPlace cut y s ε c W B ch z *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (rgTorusPatternSupport P) ≤
      ENNReal.ofReal (Real.exp (-p + 12 * s + 2 * u) ^ rgTorusPatternSize P) := by
  have hS : ((rgTorusPatternSupport P).card : ℝ) = 2 * (rgTorusPatternSize P : ℝ) := by
    rw [rgTorusPatternSupport_card]
    push_cast
    ring
  rw [firstTreeExpWeight_ofReal u hu, witnessChartPlace, ← ENNReal.ofReal_mul' (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.exp (-p * (rgTorusPatternSize P : ℝ)) *
        Real.exp (2 * s * (3 * ((rgTorusPatternSupport P).card : ℝ))) *
        Real.exp (u * ((rgTorusPatternSupport P).card : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmargin (Real.exp_pos _).le)
        (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul, hS]
      congr 1
      ring

/-- Chart activity depends on a coefficient only through its norm. -/
theorem witnessChartActivity_eq_of_norm_eq {T : RGTorusShape}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (a c : ℝ)
    (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (P : RGTorusPattern T) (ch : TorusFirstTreesInputChart P) (z z' : ℂ)
    (h : ‖z‖ = ‖z'‖) : ch.activity cut y a c z W B = ch.activity cut y a c z' W B := by
  simp only [TorusFirstTreesInputChart.activity, torusFirstTrees_fatChartEnvelope, norm_div, h]

/-- The marked coefficient lies under the coefficient threshold required by the
all-fat chart margin whenever the marked envelope exponent is small enough. -/
theorem witnessMarkedFatCoefficient_le_of_exponent {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (hy : ∀ r, ‖y r‖ = 1)
    (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (ordChart mkChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (hordDet : ∀ P, ((ordChart P).patchMatrix cut.cutoff.weights y).det ≠ 0)
    (hmkDet : ∀ P : RGTorusPattern T, marked.fatEnvelope β ξ T hT x s P.1 ≠ 0 →
      ((mkChart P).patchMatrix cut.cutoff.weights y).det ≠ 0)
    (p : ℝ) (hp : marked.epsilonMarked β ≤ p / 16) (P : RGTorusPattern T) :
    ‖(witnessSlotSplitOfEnvelopes D marked β hβ ξ hξ T hT x s hs cut y C
        ordChart mkChart hordDet hmkDet).mkF P‖ ≤
      Real.exp ((p / 32) * (2 * (rgTorusPatternSize P : ℝ))) := by
  apply (witnessSlotSplitOfEnvelopes_mkT_norm_le D marked β hβ ξ hξ T hT x s hs cut y hy C
    ordChart mkChart hordDet hmkDet P).2.trans
  apply (marked.fat_bound β hβ ξ hξ T hT x s hs P.1
    (isConnectedRGPartialMatching_of_pattern P)).trans
  apply Real.exp_le_exp.mpr
  change marked.epsilonMarked β * (rgTorusPatternSize P : ℝ) ≤ _
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (Nat.cast_nonneg (α := ℝ) (rgTorusPatternSize P))]

/-- Fat chart margins sum with the marked rooted count. The coefficient must
vanish off the fat envelope and the displayed margin must hold on its support. -/
theorem witnessMarkedFatRate_le_of_chartMargins {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s' : ℕ) (hs' : 1 ≤ s')
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (s ε c u p : ℝ) (hu : 0 ≤ u)
    (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (ch : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (z : RGTorusPattern T → ℂ)
    (hzero : ∀ P, marked.fatEnvelope β ξ T hT x s' P.1 = 0 →
      witnessChartPlace cut y s ε c W B (ch P) (z P) = 0)
    (hmargin : ∀ P, marked.fatEnvelope β ξ T hT x s' P.1 ≠ 0 →
      (ch P).activity cut y (2 * s + ε) (c * Real.exp (2 * s + ε)) (z P) W B ≤
        Real.exp (-p * (rgTorusPatternSize P : ℝ))) :
    (∑' P, witnessChartPlace cut y s ε c W B (ch P) (z P) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (rgTorusPatternSupport P)) ≤
      ∑ m ∈ Finset.univ.image (fun P : RGTorusPattern T => rgTorusPatternSize P),
        if max (s' : ℝ) (D.fatSize β) ≤ m then
          ENNReal.ofReal ((Real.exp (marked.epsilonMarked β +
            D.shapeConstant / (T.scale : ℝ)) * Real.exp (-p + 12 * s + 2 * u)) ^ m) else 0 := by
  apply witnessMarkedFatRate_le_of_pointwise D marked β hβ ξ hξ T hT x s' hs'
    _ _ (Real.exp_pos _).le
  intro P
  split_ifs with hfat
  · exact witnessMarkedFatPlace_le_of_chartMargin cut y s ε c u p hu W B P (ch P) (z P)
      (hmargin P hfat)
  · rw [hzero P (not_not.mp hfat), zero_mul]

/-- A zero coefficient has zero chart activity. -/
theorem witnessChartPlace_zero {T : RGTorusShape} (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (s ε c : ℝ)
    (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (P : RGTorusPattern T) (ch : TorusFirstTreesInputChart P) :
    witnessChartPlace cut y s ε c W B ch 0 = 0 := by
  simp [witnessChartPlace, TorusFirstTreesInputChart.activity, torusFirstTrees_fatChartEnvelope]


/-- The all-fat chart margin applies to the marked envelope split itself. -/
theorem witnessMarkedFatRate_le_of_allFatMargins {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s' : ℕ) (hs' : 1 ≤ s')
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (hy : ∀ r, ‖y r‖ = 1)
    (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (ordChart mkChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (hordDet : ∀ P, ((ordChart P).patchMatrix cut.cutoff.weights y).det ≠ 0)
    (hmkDet : ∀ P : RGTorusPattern T, marked.fatEnvelope β ξ T hT x s' P.1 ≠ 0 →
      ((mkChart P).patchMatrix cut.cutoff.weights y).det ≠ 0)
    (s ε c u p r : ℝ) (hu : 0 ≤ u) (hp : marked.epsilonMarked β ≤ p / 16)
    (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (hmargin : ∀ P, marked.fatEnvelope β ξ T hT x s' P.1 ≠ 0 → ∀ z : ℂ,
      ‖z‖ ≤ Real.exp ((p / 32) * (2 * (rgTorusPatternSize P : ℝ))) →
      (mkChart P).activity cut y (2 * s + ε) (c * Real.exp (2 * s + ε)) z W B ≤
        Real.exp (-r * (rgTorusPatternSize P : ℝ))) :
    (∑' P, witnessChartPlace cut y s ε c W B (mkChart P)
        ((witnessSlotSplitOfEnvelopes D marked β hβ ξ hξ T hT x s' hs' cut y C
          ordChart mkChart hordDet hmkDet).mkF P) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (rgTorusPatternSupport P)) ≤
      ∑ m ∈ Finset.univ.image (fun P : RGTorusPattern T => rgTorusPatternSize P),
        if max (s' : ℝ) (D.fatSize β) ≤ m then
          ENNReal.ofReal ((Real.exp (marked.epsilonMarked β +
            D.shapeConstant / (T.scale : ℝ)) * Real.exp (-r + 12 * s + 2 * u)) ^ m) else 0 := by
  apply witnessMarkedFatRate_le_of_chartMargins D marked β hβ ξ hξ T hT x s' hs'
    cut y s ε c u r hu W B mkChart
  · intro P hzero
    have hz : (witnessSlotSplitOfEnvelopes D marked β hβ ξ hξ T hT x s' hs' cut y C
        ordChart mkChart hordDet hmkDet).mkF P = 0 := by
      simp [witnessSlotSplitOfEnvelopes, hzero, envelopeFraction_zero_left]
    rw [hz]
    exact witnessChartPlace_zero cut y s ε c W B P (mkChart P)
  · intro P hfat
    exact hmargin P hfat _ (witnessMarkedFatCoefficient_le_of_exponent D marked β hβ ξ hξ
      T hT x s' hs' cut y hy C ordChart mkChart hordDet hmkDet p hp P)

end TiltedIsing.Impl.Transfer
