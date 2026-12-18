-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopLineMajorant
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopLiftedCoefficient
import TiltedIsing.Impl.RG.ReferencePlanarWidthSelectionTails
import TiltedIsing.Impl.RG.ReferencePlanarWidthImageSum
import TiltedIsing.Impl.Reference.NativeUVInputC3TopRestoredCoefficient
import Mathlib.Tactic

/-! # Uniform tightness of the transported signed finite-cutoff densities

The same pinned line-system estimate as in the fixed-width comparison
pays the internal-position tails, using the two C.3 line envelopes.
-/

public section

open MeasureTheory Filter Topology Set Function
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem topBand_enorm_add_shift (L : ℝ) (hL : 0 < L)
    (t : NativeUVC3TopDilation) (h M : ℕ) (ω : Bool)
    (d : ℝ × ℝ) (z : ℤ × ℤ) :
    ‖nativeUVC3TopSpatialBand L hL t h M ω (d + referencePlanar_shift L z)‖ₑ =
      ‖nativeUVC3TopSpatialBand L hL t h M ω d‖ₑ := by
  rw [show referencePlanar_shift L z = referenceUV_imageDisplacement L z from rfl,
    nativeUVC3TopSpatialBand_add_image, enorm_mul]
  unfold referenceDensityTorusImageSign
  split_ifs <;> simp

/-- Each selected density is uniformly bounded and tight on the full
pinned bare chart at the fixed cutoff. The cutoff for the position tail is independent
of the real period and the Gaussian width. -/
theorem nativeUVC3TopLiftedSelectedDensity_realPeriod_bounds
    {r q f : ℕ} [Nonempty (Fin (r+q))] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (t₀ : NativeUVC3TopDilation) (h M : ℕ) (hh : h ≤ M) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    (∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (w : ℝ), a ≤ w → w ≤ b → ∀ (L : ℝ), max 1 b ≤ L → ∀ (hL : 0 < L) x,
      ‖nativeUVC3TopLiftedSelectedDensity t₀ w L hL h M χ s j x‖ₑ ≤ K) ∧
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℕ, ∀ (w : ℝ), a ≤ w → w ≤ b → ∀ (L : ℝ), max 1 b ≤ L → ∀ (hL : 0 < L),
      ∫⁻ x in (referencePlanar_boxConfigs R)ᶜ,
        ‖nativeUVC3TopLiftedSelectedDensity t₀ w L hL h M χ s j x‖ₑ
          ∂referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j) ≤ ε := by
  classical
  obtain ⟨g, hgm, hgi, hge, B, hB, hB1, hgB, hmaj⟩ := nativeUVC3Top_lineMajorant_on_interval ha hab M
  set A := referencePlanar_bareSelection χ s j with hA
  set root := referenceUV_bareOutputSite s j with hroot
  obtain ⟨bs, ws, hbp, hwp, hbs, hws⟩ := referencePlanar_bareSelection_sites χ s j
  set β : ℝ := B.toReal with hβdef
  have hβ0 : 0 ≤ β := ENNReal.toReal_nonneg
  have hbandB : ∀ w, a ≤ w → w ≤ b → ∀ L (hL1 : max 1 b ≤ L) (hL : 0 < L) ω d,
      ‖nativeUVC3TopSpatialBand L hL t₀ h M ω d‖ₑ ≤ B := fun w haw hwb L hL1 hL ω d => by
    obtain ⟨z, hz, -⟩ := referencePlanar_exists_wrap hL d
    rw [← topBand_enorm_add_shift L hL t₀ h M ω d z]
    exact ((hmaj w haw hwb L hL hL1 t₀ h hh).1 ω _ hz).trans (hgB _)
  have hpotB : ∀ w, a ≤ w → w ≤ b → ∀ L (hL1 : max 1 b ≤ L) d,
      ‖referencePlanar_widthPeriodicLift w L d‖ₑ ≤ B :=
    fun w haw hwb L hL1 d => by
    have hL : 0 < L := zero_lt_one.trans_le ((le_max_left _ _).trans hL1)
    obtain ⟨z, hz, -⟩ := referencePlanar_exists_wrap hL d
    rw [← referencePlanar_widthPotentialLine_add_shift w L (ha.trans_le haw) d z]
    exact ((hmaj w haw hwb L hL hL1 t₀ h hh).2 _ hz).trans (hgB _)
  have hbandβ : ∀ w, a ≤ w → w ≤ b → ∀ L (hL1 : max 1 b ≤ L) (hL : 0 < L) ω d,
      ‖nativeUVC3TopSpatialBand L hL t₀ h M ω d‖ ≤ β := fun w haw hwb L hL1 hL ω d => by
    rw [hβdef, ← toReal_enorm]
    exact ENNReal.toReal_mono hB (hbandB w haw hwb L hL1 hL ω d)
  let T := Σ S : Finset (ForestPair (Fin (r+q))),
    ContractionHistory A.contractedPairs S.toList.length
  let Tset : Finset T := (wickSpanningTrees (V := Fin (r+q))).sigma fun S =>
    compatibleContractionHistories S.toList A.occurrences.blackVertex A.occurrences.whiteVertex
  let ends : ∀ t : T, Fin r ⊕ Fin t.1.toList.length → Fin (2*r+q) × Fin (2*r+q) := fun t =>
    referencePlanar_lineEnds bs ws (jetKernelOneStepHistoryBlackEmbedding t.2)
      (jetKernelOneStepHistoryWhiteEmbedding t.2)
  let V : ∀ w L : ℝ, 0 < L → ∀ t : T, Fin r ⊕ Fin t.1.toList.length → ℝ × ℝ → ℝ≥0∞ :=
    fun w L hL t => Sum.elim
      (fun _ d => ‖referencePlanar_widthPeriodicLift w L d‖ₑ)
      (fun l d => ‖nativeUVC3TopSpatialBand L hL t₀ h M
        (A.blackChirality (jetKernelOneStepHistoryBlackEmbedding t.2 l)) d‖ₑ)
  let c : T → ℝ≥0∞ := fun t => if t ∈ Tset then
      ‖(monomialBasis A.probeSize).coord A.monomial
          (ExteriorAlgebra.ιMulti ℂ A.retainedSlots (A.retainedProbes 0))‖ₑ *
        ENNReal.ofReal ((A.contractedPairs - t.1.toList.length).factorial *
          β ^ (A.contractedPairs - t.1.toList.length))
    else 0
  have hc : ∀ t, c t ≠ ∞ := fun t => by
    dsimp only [c]; split_ifs
    · exact ENNReal.mul_ne_top enorm_ne_top ENNReal.ofReal_ne_top
    · exact ENNReal.zero_ne_top
  have hexp : ∀ w, a ≤ w → w ≤ b → ∀ L (hL1 : max 1 b ≤ L) (hL : 0 < L) (x : ReferenceUVBarePositions r q),
      ‖nativeUVC3TopLiftedSelectedDensity t₀ w L hL h M χ s j x‖ₑ ≤
        (referencePlanar_centralConfigs L root).indicator
          (fun x => ∑ t, c t * ∏ l, V w L hL t l (x (ends t l).1 - x (ends t l).2)) x := by
    intro w haw hwb L hL1 hL x
    unfold nativeUVC3TopLiftedSelectedDensity
    rw [enorm_indicator_eq_indicator_enorm]
    refine indicator_le_indicator ?_
    set Cx := referenceUV_bandOccurrenceCovariance (nativeUVC3TopSpatialBand L hL t₀ h M)
      A.blackChirality A.whiteChirality (A.blackPosition x) (A.whitePosition x) with hCx
    have hCβ : ∀ i i', ‖Cx i i'‖ ≤ β := by
      intro i i'
      simp only [Cx, referenceUV_bandOccurrenceCovariance, Matrix.of_apply]
      split_ifs
      · rw [norm_neg]; exact hbandβ w haw hwb L hL1 hL _ _
      · simpa using hβ0
    have hCline : ∀ i i', ‖Cx i i'‖ₑ ≤
        ‖nativeUVC3TopSpatialBand L hL t₀ h M (A.blackChirality i) (x (bs i) - x (ws i'))‖ₑ := by
      intro i i'
      rw [hCx, ← hbp x i, ← hwp x i']
      simp only [referenceUV_bandOccurrenceCovariance, Matrix.of_apply]
      split_ifs
      · rw [enorm_neg]
      · simp
    set K0 := ‖(monomialBasis A.probeSize).coord A.monomial
      (ExteriorAlgebra.ιMulti ℂ A.retainedSlots (A.retainedProbes 0))‖ₑ
    have hpot : ‖referencePlanar_barePotential (fun y => referencePlanar_widthPeriodicLift w L y) x‖ₑ = ∏ c', ‖referencePlanar_widthPeriodicLift w L
            (x (referenceUV_barePair c' 0) - x (referenceUV_barePair c' 1))‖ₑ := by
      simp only [referencePlanar_barePotential, enorm_eq_nnnorm, nnnorm_prod,
        ENNReal.ofNNReal_finsetProd]
    have hterm : ∀ t : T, ‖referencePlanar_barePotential
          (fun y => referencePlanar_widthPeriodicLift w L y) x‖ₑ *
        (K0 * ENNReal.ofReal ((A.contractedPairs - t.1.toList.length).factorial *
            β ^ (A.contractedPairs - t.1.toList.length)) *
          ∏ l, ‖Cx (jetKernelOneStepHistoryBlackEmbedding t.2 l)
            (jetKernelOneStepHistoryWhiteEmbedding t.2 l)‖ₑ) ≤
        K0 * ENNReal.ofReal ((A.contractedPairs - t.1.toList.length).factorial *
            β ^ (A.contractedPairs - t.1.toList.length)) *
          ∏ l, V w L hL t l (x (ends t l).1 - x (ends t l).2) := by
      intro t
      rw [Fintype.prod_sum_type, hpot]
      simp only [V, ends, referencePlanar_lineEnds, Sum.elim_inl, Sum.elim_inr]
      calc _ = K0 * ENNReal.ofReal ((A.contractedPairs - t.1.toList.length).factorial *
              β ^ (A.contractedPairs - t.1.toList.length)) *
            ((∏ c', ‖referencePlanar_widthPeriodicLift w L
              (x (referenceUV_barePair c' 0) - x (referenceUV_barePair c' 1))‖ₑ) *
            ∏ l, ‖Cx (jetKernelOneStepHistoryBlackEmbedding t.2 l)
              (jetKernelOneStepHistoryWhiteEmbedding t.2 l)‖ₑ) := by ring
        _ ≤ _ := by gcongr with l; exact hCline _ _
    rw [enorm_mul, ReferenceUVSelectedCoefficient.bandLogDensity_eq_markedTree,
      referencePlanar_bareSelection_probes χ s j x]
    refine (mul_le_mul' le_rfl
      (referencePlanar_markedTree_enorm_le A.occurrences _ _ Cx β hCβ)).trans ?_
    rw [Finset.sum_sigma', Finset.mul_sum]
    have hRHS : (∑ t, c t * ∏ l, V w L hL t l (x (ends t l).1 - x (ends t l).2)) =
        ∑ t ∈ Tset, K0 * ENNReal.ofReal ((A.contractedPairs - t.1.toList.length).factorial *
            β ^ (A.contractedPairs - t.1.toList.length)) *
          ∏ l, V w L hL t l (x (ends t l).1 - x (ends t l).2) := by
      simp only [c, ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hRHS]
    exact Finset.sum_le_sum fun t _ => hterm t
  have hVB : ∀ w, a ≤ w → w ≤ b → ∀ L (hL1 : max 1 b ≤ L) (hL : 0 < L) (t : T) l d, V w L hL t l d ≤ B := by
    intro w haw hwb L hL1 hL t l d
    cases l with
    | inl c' => exact hpotB w haw hwb L hL1 d
    | inr l => exact hbandB w haw hwb L hL1 hL _ d
  have hVm : ∀ w, a ≤ w → w ≤ b → ∀ L (hL1 : max 1 b ≤ L) (hL : 0 < L) (t : T) l, Measurable (V w L hL t l) := by
    intro w haw hwb L hL1 hL t l
    cases l with
    | inl c' => exact (referencePlanar_widthPotentialLine_continuous w L (ha.trans_le haw) (hwb.trans ((le_max_right _ _).trans hL1))).enorm.measurable
    | inr l => exact (nativeUVC3TopSpatialBand_continuous L hL t₀ h M _).enorm.measurable
  have hcentral : ∀ L, MeasurableSet (referencePlanar_centralConfigs (r := r) (q := q) L root) :=
    fun L => MeasurableSet.univ_pi fun i => by
      split_ifs
      · exact MeasurableSet.univ
      · exact Metric.isClosed_closedBall.measurableSet
  refine ⟨⟨∑ t, c t * B ^ Fintype.card (Fin r ⊕ Fin t.1.toList.length), ?_, ?_⟩, ?_⟩
  · exact ENNReal.sum_ne_top.mpr fun t _ => ENNReal.mul_ne_top (hc t) (ENNReal.pow_ne_top hB)
  · intro w haw hwb L hL1 hL x
    refine (hexp w haw hwb L hL1 hL x).trans
      ((Set.indicator_le_self _ _ x).trans (Finset.sum_le_sum fun t _ => mul_le_mul' le_rfl ?_))
    calc ∏ l, V w _ _ t l _ ≤ ∏ _l : Fin r ⊕ Fin t.1.toList.length, B :=
          Finset.prod_le_prod fun l _ => hVB w haw hwb L hL1 hL t l _
      _ = _ := by rw [Finset.prod_const, Finset.card_univ]
  · intro ε hε
    have hUt : ∀ t : T, ∃ U : ℕ → ℝ≥0∞, Tendsto U atTop (𝓝 0) ∧
        ∀ w, a ≤ w → w ≤ b → ∀ L (hL1 : max 1 b ≤ L) (hL : 0 < L) (R : ℕ), c t * ∫⁻ x in (referencePlanar_boxConfigs R)ᶜ,
          (referencePlanar_centralConfigs L root).indicator
            (fun x => ∏ l, V w L hL t l (x (ends t l).1 - x (ends t l).2)) x
          ∂referencePlanar_barePinnedMeasure root ≤ U R := by
      intro t
      by_cases ht : t ∈ Tset
      · obtain ⟨hS, hhist⟩ := Finset.mem_sigma.mp ht
        have hcomp := (Finset.mem_filter.mp hhist).2
        have hconn := referencePlanar_lineEnds_connected A.occurrences.blackVertex
          A.occurrences.whiteVertex bs ws hbs hws t.1 hS t.2 hcomp
        obtain ⟨U, hU, hbound⟩ :=
          referencePlanar_lineSystem_tail root (ends t) hconn g hgm hgi hge B hB hB1 hgB
        refine ⟨fun R => c t * U R, ?_, fun w haw hwb L hL1 hL R => mul_le_mul' le_rfl ?_⟩
        · simpa using ENNReal.Tendsto.const_mul hU (Or.inr (hc t))
        · refine hbound L hL (V w L hL t) (fun l d z => ?_) (fun l d hd => ?_) R
          · cases l with
            | inl c' =>
              simp only [V, Sum.elim_inl]
              rw [referencePlanar_widthPotentialLine_add_shift w L (ha.trans_le haw)]
            | inr l => exact topBand_enorm_add_shift L hL t₀ h M _ d z
          · cases l with
            | inl c' => exact (hmaj w haw hwb L hL hL1 t₀ h hh).2 d hd
            | inr l => exact (hmaj w haw hwb L hL hL1 t₀ h hh).1 _ d hd
      · exact ⟨fun _ => 0, tendsto_const_nhds, fun w haw hwb L hL1 hL R => by simp [c, ht]⟩
    choose U hU0 hUb using hUt
    have hsum : Tendsto (fun R => ∑ t, U t R) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun t _ => hU0 t
    obtain ⟨R, hR⟩ := (hsum.eventually (Iic_mem_nhds hε)).exists
    refine ⟨R, ?_⟩
    intro w haw hwb L hL1 hL
    have hPm : ∀ t : T, Measurable ((referencePlanar_centralConfigs L
        root).indicator (fun x : ReferenceUVBarePositions r q =>
          ∏ l, V w _ hL t l (x (ends t l).1 - x (ends t l).2))) := fun t =>
      (Finset.measurable_prod _ fun l _ => (hVm w haw hwb _ hL1 hL t l).comp
        ((measurable_pi_apply (ends t l).1).sub (measurable_pi_apply (ends t l).2))).indicator
        (hcentral _)
    calc _ ≤ ∫⁻ x in (referencePlanar_boxConfigs R)ᶜ, ∑ t, c t *
            (referencePlanar_centralConfigs L root).indicator
              (fun x => ∏ l, V w _ hL t l (x (ends t l).1 - x (ends t l).2)) x
            ∂referencePlanar_barePinnedMeasure root := by
          refine lintegral_mono fun x => (hexp w haw hwb _ hL1 hL x).trans ?_
          by_cases hx : x ∈ referencePlanar_centralConfigs L root
          · simp only [indicator_of_mem hx, le_refl]
          · simp only [indicator_of_notMem hx, mul_zero, Finset.sum_const_zero, le_refl]
      _ = ∑ t, c t * ∫⁻ x in (referencePlanar_boxConfigs R)ᶜ,
            (referencePlanar_centralConfigs L root).indicator
              (fun x => ∏ l, V w _ hL t l (x (ends t l).1 - x (ends t l).2)) x
            ∂referencePlanar_barePinnedMeasure root := by
          rw [lintegral_finsetSum _ fun t _ => (hPm t).const_mul _]
          exact Finset.sum_congr rfl fun t _ => lintegral_const_mul _ (hPm t)
      _ ≤ ∑ t, U t R := Finset.sum_le_sum fun t _ => hUb t w haw hwb _ hL1 hL R
      _ ≤ ε := hR

end TiltedIsing.Impl.Reference
