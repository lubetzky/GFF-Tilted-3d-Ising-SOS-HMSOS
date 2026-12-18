-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessSlotSplitEnvelope
import TiltedIsing.Impl.RG.FirstTreesActualActivity
import Mathlib.Tactic

/-! # The marked `thin` node rate

The proof of `prop:witness-first-integration` (the proof of Proposition 5.46 [`prop:witness-first-integration`]): "`it:rg-marked,rem:rg-sources` give its thin and fat envelopes and their rooted counts. The patch and Gram bounds of `eq:node-envelope,thm:torus-first-step`, using the original Kasteleyn operator at the moving cutoff, thus give `Ce^{-pm}` after summing marked nodes of size `m`." This file proves the `thin` half, with the thin
part of the merged coefficient on the ordinary chart (the ordinary-chart envelope
`‖z‖ L^{2|P|}`, as in `torusFirstTrees_chartRootedBudgets_indexed_radius_of_externalInputs`), the (W)
clauses `b̄ᵗ ≤ e^{-c₀β^{3/10}|U|}` (Definition 4.4 [`def:rg-witness`]), the vanishing of the envelopes unless `x ∈ S(U)` and `|U| ≥ max(s,B_β)` (`eq:rg-absolute-insertion`, `eq:marked-union-size`)
(Definition 4.4 [`def:rg-witness`]) and the rooted count of the `thin` supports of size `m` through `x` by `C₀^m` (not stated for the `thin` family in `it:rg-marked`; the proof of `prop:witness-first-integration` takes "their rooted counts" from `it:rg-marked,rem:rg-sources`) (Definition 4.4 [`def:rg-witness`]):

`∑_P (thin marked activity)(P) e^{u|S(P)|} ≤ ∑_{m ≥ max(s,B_β)} (C₀ q)^m`,
`q = e^{-c₀β^{3/10}} L² e^{12s + 2u}`.

The `fat` half (the marked fat chart on the `(ε'_β, R'_β)`-fat supports) is NOT proved here.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
  TiltedIsing.Impl.RG
open scoped Classical BigOperators ENNReal

noncomputable section

/-- The thin marked activity of one pattern, times its rooted-tree weight, is at most `q^{|P|}` on the
support of `b̄ᵗ` and vanishes off it. -/
theorem witnessMarkedThinPlace_le {Ξ : Type} [TopologicalSpace Ξ]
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
    (s ε c L u : ℝ) (hu : 0 ≤ u)
    (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (hL : 0 ≤ L)
    (ho : ∀ (P : RGTorusPattern T) (z : ℂ), (TorusFirstTreesInputChart.ordinary P).activity cut y
      (2 * s + ε) (c * Real.exp (2 * s + ε)) z W B ≤ ‖z‖ * L ^ (2 * rgTorusPatternSize P))
    (P : RGTorusPattern T) :
    witnessChartPlace cut y s ε c W B (TorusFirstTreesInputChart.ordinary P)
        ((witnessSlotSplitOfEnvelopes D marked β hβ ξ hξ T hT x s' hs' cut y C ordChart mkChart
          hordDet hmkDet).mkT P) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (rgTorusPatternSupport P) ≤
      if marked.thinEnvelope β ξ T hT x s' P.1 ≠ 0 then
        ENNReal.ofReal ((Real.exp (-D.c₀ * Real.rpow β (3 / 10)) * L ^ 2 *
          Real.exp (12 * s + 2 * u)) ^ rgTorusPatternSize P) else 0 := by
  set sp := witnessSlotSplitOfEnvelopes D marked β hβ ξ hξ T hT x s' hs' cut y C ordChart mkChart
    hordDet hmkDet
  have hS : ((rgTorusPatternSupport P).card : ℝ) = 2 * (rgTorusPatternSize P : ℝ) := by
    rw [rgTorusPatternSupport_card]
    push_cast
    ring
  have hnorm := (witnessSlotSplitOfEnvelopes_mkT_norm_le D marked β hβ ξ hξ T hT x s' hs' cut y hy C
    ordChart mkChart hordDet hmkDet P).1
  have hact := ho P (sp.mkT P)
  set m := rgTorusPatternSize P with hm
  set a := (TorusFirstTreesInputChart.ordinary P).activity cut y (2 * s + ε)
    (c * Real.exp (2 * s + ε)) (sp.mkT P) W B with ha
  rw [firstTreeExpWeight_ofReal u hu, witnessChartPlace, ← ENNReal.ofReal_mul' (Real.exp_pos _).le]
  have hE : Real.exp (2 * s * (3 * ((rgTorusPatternSupport P).card : ℝ))) *
      Real.exp (u * ((rgTorusPatternSupport P).card : ℝ)) = Real.exp (12 * s + 2 * u) ^ m := by
    rw [← Real.exp_add, ← Real.exp_nat_mul, hS]
    ring_nf
  split_ifs with ht
  · apply ENNReal.ofReal_le_ofReal
    have hthin := marked.thin_bound β hβ ξ hξ T hT x s' hs' P.1
      (isConnectedRGPartialMatching_of_pattern P)
    have hLm : 0 ≤ L ^ (2 * m) := pow_nonneg hL _
    have ha' : a ≤ Real.exp (-D.c₀ * Real.rpow β (3 / 10)) ^ m * (L ^ 2) ^ m := by
      calc a ≤ ‖sp.mkT P‖ * L ^ (2 * m) := hact
        _ ≤ marked.thinEnvelope β ξ T hT x s' P.1 * L ^ (2 * m) :=
          mul_le_mul_of_nonneg_right hnorm hLm
        _ ≤ Real.exp (-D.c₀ * Real.rpow β (3 / 10) * (P.1.card : ℝ)) * L ^ (2 * m) :=
          mul_le_mul_of_nonneg_right hthin hLm
        _ = _ := by
          rw [← pow_mul, ← Real.exp_nat_mul]
          congr 1
          rw [hm, rgTorusPatternSize]
          ring_nf
    calc a * Real.exp (2 * s * (3 * ((rgTorusPatternSupport P).card : ℝ))) *
          Real.exp (u * ((rgTorusPatternSupport P).card : ℝ))
        = a * (Real.exp (2 * s * (3 * ((rgTorusPatternSupport P).card : ℝ))) *
          Real.exp (u * ((rgTorusPatternSupport P).card : ℝ))) := by ring
      _ = a * Real.exp (12 * s + 2 * u) ^ m := by rw [hE]
      _ ≤ (Real.exp (-D.c₀ * Real.rpow β (3 / 10)) ^ m * (L ^ 2) ^ m) *
          Real.exp (12 * s + 2 * u) ^ m :=
          mul_le_mul_of_nonneg_right ha' (pow_nonneg (Real.exp_pos _).le _)
      _ = _ := by rw [mul_pow, mul_pow]
  · have hzero : sp.mkT P = 0 := by
      have h0 : marked.thinEnvelope β ξ T hT x s' P.1 = 0 := not_not.mp ht
      exact norm_le_zero_iff.mp (hnorm.trans h0.le)
    have ha0 : a ≤ 0 := by simpa [hzero] using hact
    rw [ENNReal.ofReal_of_nonpos]
    have he1 := Real.exp_pos (2 * s * (3 * ((rgTorusPatternSupport P).card : ℝ)))
    have he2 := Real.exp_pos (u * ((rgTorusPatternSupport P).card : ℝ))
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ha0 (mul_pos he1 he2).le]

/-- The marked `thin` node rate: grouped by size, with at most `C₀^m` supports of size `m` through `x`
and nothing below `max(s,B_β)`. -/
theorem witnessMarkedThinRate_le {Ξ : Type} [TopologicalSpace Ξ]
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
    (s ε c L u : ℝ) (hu : 0 ≤ u)
    (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (hL : 0 ≤ L)
    (ho : ∀ (P : RGTorusPattern T) (z : ℂ), (TorusFirstTreesInputChart.ordinary P).activity cut y
      (2 * s + ε) (c * Real.exp (2 * s + ε)) z W B ≤ ‖z‖ * L ^ (2 * rgTorusPatternSize P)) :
    (∑' P, witnessChartPlace cut y s ε c W B (TorusFirstTreesInputChart.ordinary P)
        ((witnessSlotSplitOfEnvelopes D marked β hβ ξ hξ T hT x s' hs' cut y C ordChart mkChart
          hordDet hmkDet).mkT P) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (rgTorusPatternSupport P)) ≤
      ∑ m ∈ Finset.univ.image (fun P : RGTorusPattern T => rgTorusPatternSize P),
        if max (s' : ℝ) (D.fatSize β) ≤ m then
          ENNReal.ofReal ((D.C₀ * (Real.exp (-D.c₀ * Real.rpow β (3 / 10)) * L ^ 2 *
            Real.exp (12 * s + 2 * u))) ^ m) else 0 := by
  set q := Real.exp (-D.c₀ * Real.rpow β (3 / 10)) * L ^ 2 * Real.exp (12 * s + 2 * u) with hq
  have hq0 : 0 ≤ q := by positivity
  set t := fun P : RGTorusPattern T => marked.thinEnvelope β ξ T hT x s' P.1 with ht_def
  rw [tsum_fintype]
  refine (Finset.sum_le_sum fun P _ => witnessMarkedThinPlace_le D marked β hβ ξ hξ T hT x s' hs'
    cut y hy C ordChart mkChart hordDet hmkDet s ε c L u hu W B hL ho P).trans ?_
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
      x ∈ rgTorusPatternSupport P ∧ max (s' : ℝ) (D.fatSize β) ≤ rgTorusPatternSize P := by
    by_contra h
    rw [not_and_or, not_le] at h
    exact hP (marked.envelopes_vanish β hβ ξ hξ T hT x s' hs' P.1
      (isConnectedRGPartialMatching_of_pattern P) h).1
  split_ifs with hmax
  · have hcount := marked.thin_support_count β hβ ξ hξ T hT x s' hs' m
    have hsub : (↑(Finset.univ.filter (fun P : RGTorusPattern T =>
        rgTorusPatternSize P = m ∧ t P ≠ 0)) : Set (RGTorusPattern T)) ⊆
        rgTorusRootedPatterns T x m (fun P => marked.thinEnvelope β ξ T hT x s' P.1 ≠ 0) := by
      intro P hP
      have hP' := (Finset.mem_filter.mp (Finset.mem_coe.mp hP)).2
      exact ⟨hP'.1, hP'.2, (hroot P hP'.2).1⟩
    have hcard : ((Finset.univ.filter (fun P : RGTorusPattern T =>
        rgTorusPatternSize P = m ∧ t P ≠ 0)).card : ℝ) ≤ D.C₀ ^ m := by
      rw [← Set.ncard_coe_finset]
      exact (Nat.cast_le.mpr (Set.ncard_le_ncard hsub (Set.toFinite _))).trans hcount
    rw [mul_pow D.C₀ q m, ENNReal.ofReal_mul' (pow_nonneg hq0 _)]
    refine mul_le_mul_of_nonneg_right ?_ bot_le
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hcard
  · have hempty : Finset.univ.filter (fun P : RGTorusPattern T =>
        rgTorusPatternSize P = m ∧ t P ≠ 0) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun P _ hP => hmax ?_
      have h := (hroot P hP.2).2
      rwa [hP.1] at h
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]

end

end TiltedIsing.Impl.Transfer
