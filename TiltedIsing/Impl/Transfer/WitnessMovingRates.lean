-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingSlotSplit
public import TiltedIsing.Impl.Transfer.WitnessSlotSplitEnvelope
import TiltedIsing.Impl.Transfer.WitnessMarkedFatExponential
import TiltedIsing.Impl.Transfer.WitnessMarkedThinExponential
import TiltedIsing.Impl.Transfer.WitnessOrdinaryTraversal
import TiltedIsing.Impl.RG.FirstTreesActualActivity
import Mathlib.Tactic

/-! # Marked rates and traversal reserve for the matched chart activities -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Classical RG Grassmann Lozenge Dimers
open scoped BigOperators ENNReal

/-- Multiplying a coefficient by the patch sign leaves its chart activity unchanged. -/
private theorem witnessMovingChartPlace_patchSign {T : RGTorusShape} (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (s ε c : ℝ)
    (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ)
    (P : RGTorusPattern T) (ch : TorusFirstTreesInputChart P) (z : ℂ) :
    witnessMovingChartPlace cut y s ε c W B ch (torusFirstTreesPatchInputSign P * z) =
      witnessMovingChartPlace cut y s ε c W B ch z := by
  simp only [witnessMovingChartPlace, witnessMovingChartActivity,
    witnessMovingChartEnvelope, norm_div, norm_mul, torusFirstTreesPatchInputSign,
    norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- A first-step rooted activity bound remains valid after the patch sign and internal
traversal are charged to its exponential reserve. -/
private theorem witnessMovingOrdinaryChart_rooted_le_of_budget {T : RGTorusShape}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (s ε c v v' : ℝ)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hreserve : v + 6 * s ≤ v')
    (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ)
    (ch : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (z : RGTorusPattern T → ℂ) (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
    (∑' P, if x ∈ rgTorusPatternSupport P then
      witnessMovingChartPlace cut y s ε c W B (ch P) (torusFirstTreesPatchInputSign P * z P) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (rgTorusPatternSupport P) else 0) ≤
    ∑' P, if x ∈ rgTorusPatternSupport P then
      ENNReal.ofReal (witnessMovingChartActivity cut y (2 * s + ε) (c * Real.exp (2 * s + ε))
        (ch P)
        (z P) W B) * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v')
        (rgTorusPatternSupport P) else 0 := by
  let activity (P : RGTorusPattern T) := ENNReal.ofReal (witnessMovingChartActivity cut y (2 * s + ε) (c * Real.exp (2 * s + ε))
        (ch P) (z P) W B)
  have h := torusFirstTrees_rootedMass_chargeInternalTraversal activity s v v' hs hv hreserve x
  convert h using 1
  apply tsum_congr
  intro P
  rw [witnessMovingChartPlace_patchSign]
  simp only [witnessMovingChartPlace, activity, ENNReal.ofReal_mul' (Real.exp_pos _).le]
/-- The two first-step rooted budgets supply the ordinary activity budget after
charging both internal traversals to the same reserve. -/
theorem witnessMovingOrdinaryRate_le_of_budgets {T : RGTorusShape}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (s ε c v v' : ℝ)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (hreserve : v + 6 * s ≤ v')
    (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ)
    (ch₁ ch₂ : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (z₁ z₂ : RGTorusPattern T → ℂ) (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (δ₁ δ₂ : ℝ≥0∞)
    (h₁ : (∑' P, if x ∈ rgTorusPatternSupport P then
      ENNReal.ofReal (witnessMovingChartActivity cut y (2 * s + ε) (c * Real.exp (2 * s + ε))
        (ch₁ P)
        (z₁ P) W B) * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v')
          (rgTorusPatternSupport P) else 0) ≤ δ₁)
    (h₂ : (∑' P, if x ∈ rgTorusPatternSupport P then
      ENNReal.ofReal (witnessMovingChartActivity cut y (2 * s + ε) (c * Real.exp (2 * s + ε))
        (ch₂ P)
        (z₂ P) W B) * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v')
          (rgTorusPatternSupport P) else 0) ≤ δ₂) :
    (∑' P, if x ∈ rgTorusPatternSupport P then
      (witnessMovingChartPlace cut y s ε c W B (ch₁ P) (torusFirstTreesPatchInputSign P * z₁ P) +
       witnessMovingChartPlace cut y s ε c W B (ch₂ P) (torusFirstTreesPatchInputSign P * z₂ P)) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (rgTorusPatternSupport P) else 0) ≤
      δ₁ + δ₂ := by
  have ht := witnessMovingOrdinaryChart_rooted_le_of_budget cut y s ε c v v' hs hv hreserve W B ch₁ z₁ x
  have hf := witnessMovingOrdinaryChart_rooted_le_of_budget cut y s ε c v v' hs hv hreserve W B ch₂ z₂ x
  calc
    _ = (∑' P, if x ∈ rgTorusPatternSupport P then
      witnessMovingChartPlace cut y s ε c W B (ch₁ P) (torusFirstTreesPatchInputSign P * z₁ P) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (rgTorusPatternSupport P) else 0) +
      (∑' P, if x ∈ rgTorusPatternSupport P then
      witnessMovingChartPlace cut y s ε c W B (ch₂ P) (torusFirstTreesPatchInputSign P * z₂ P) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (rgTorusPatternSupport P) else 0) := by
          rw [← ENNReal.tsum_add]
          congr 1
          funext P
          split <;> simp_all [add_mul]
    _ ≤ δ₁ + δ₂ := add_le_add (ht.trans h₁) (hf.trans h₂)
/-- The thin marked activity of one pattern, times its rooted-tree weight, is at most `q^{|P|}` on the
support of `b̄ᵗ` and vanishes off it. -/
private theorem witnessMovingMarkedThinPlace_le {Ξ : Type} [TopologicalSpace Ξ]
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
    (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ)
    (hL : 0 ≤ L)
    (ho : ∀ (P : RGTorusPattern T) (z : ℂ), witnessMovingChartActivity cut y (2 * s + ε) (c * Real.exp (2 * s + ε))
        (TorusFirstTreesInputChart.ordinary P) z W B ≤ ‖z‖ * L ^ (2 * rgTorusPatternSize P))
    (P : RGTorusPattern T) :
    witnessMovingChartPlace cut y s ε c W B (TorusFirstTreesInputChart.ordinary P)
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
  set a := witnessMovingChartActivity cut y (2 * s + ε) (c * Real.exp (2 * s + ε))
        (TorusFirstTreesInputChart.ordinary P) (sp.mkT P) W B with ha
  rw [firstTreeExpWeight_ofReal u hu, witnessMovingChartPlace, ← ENNReal.ofReal_mul' (Real.exp_pos _).le]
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
private theorem witnessMovingMarkedThinRate_le {Ξ : Type} [TopologicalSpace Ξ]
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
    (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ)
    (hL : 0 ≤ L)
    (ho : ∀ (P : RGTorusPattern T) (z : ℂ), witnessMovingChartActivity cut y (2 * s + ε) (c * Real.exp (2 * s + ε))
        (TorusFirstTreesInputChart.ordinary P) z W B ≤ ‖z‖ * L ^ (2 * rgTorusPatternSize P)) :
    (∑' P, witnessMovingChartPlace cut y s ε c W B (TorusFirstTreesInputChart.ordinary P)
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
  refine (Finset.sum_le_sum fun P _ => witnessMovingMarkedThinPlace_le D marked β hβ ξ hξ T hT x s' hs'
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
/-- If the thin activity beats the rooted support count by a fixed margin,
its total contribution decays exponentially in the insertion threshold. -/
private theorem witnessMovingMarkedThinRate_exp_le_of_margin {Ξ : Type} [TopologicalSpace Ξ]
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
    (s ε c L u a : ℝ) (hu : 0 ≤ u) (ha : 0 < a)
    (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ)
    (hL : 0 ≤ L)
    (ho : ∀ (P : RGTorusPattern T) (z : ℂ), witnessMovingChartActivity cut y (2 * s + ε) (c * Real.exp (2 * s + ε))
        (TorusFirstTreesInputChart.ordinary P) z W B ≤ ‖z‖ * L ^ (2 * rgTorusPatternSize P))
    (hq0 : 0 ≤ D.C₀ * (Real.exp (-D.c₀ * Real.rpow β (3 / 10)) * L ^ 2 *
      Real.exp (12 * s + 2 * u)))
    (hq : D.C₀ * (Real.exp (-D.c₀ * Real.rpow β (3 / 10)) * L ^ 2 *
      Real.exp (12 * s + 2 * u)) ≤ Real.exp (-2 * a)) :
    (∑' P, witnessMovingChartPlace cut y s ε c W B (TorusFirstTreesInputChart.ordinary P)
        ((witnessSlotSplitOfEnvelopes D marked β hβ ξ hξ T hT x s' hs' cut y C ordChart mkChart
          hordDet hmkDet).mkT P) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (rgTorusPatternSupport P)) ≤
      ENNReal.ofReal ((1 - Real.exp (-a))⁻¹ *
        Real.exp (-a * max (s' : ℝ) (D.fatSize β))) := by
  exact (witnessMovingMarkedThinRate_le D marked β hβ ξ hξ T hT x s' hs' cut y hy C ordChart mkChart
    hordDet hmkDet s ε c L u hu W B hL ho).trans
    (witnessMarked_sizeSum_le_geometric _ _ a _ ha hq0 hq)
/-- A chart margin with the internal traversal reserve gives the pointwise
exponential bound used by `witnessMarkedFatRate_le_of_pointwise`. -/
private theorem witnessMovingMarkedFatPlace_le_of_chartMargin {T : RGTorusShape}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (s ε c u p : ℝ) (hu : 0 ≤ u)
    (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ)
    (P : RGTorusPattern T) (ch : TorusFirstTreesInputChart P) (z : ℂ)
    (hmargin : witnessMovingChartActivity cut y (2 * s + ε) (c * Real.exp (2 * s + ε))
        ch z W B ≤
      Real.exp (-p * (rgTorusPatternSize P : ℝ))) :
    witnessMovingChartPlace cut y s ε c W B ch z *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (rgTorusPatternSupport P) ≤
      ENNReal.ofReal (Real.exp (-p + 12 * s + 2 * u) ^ rgTorusPatternSize P) := by
  have hS : ((rgTorusPatternSupport P).card : ℝ) = 2 * (rgTorusPatternSize P : ℝ) := by
    rw [rgTorusPatternSupport_card]
    push_cast
    ring
  rw [firstTreeExpWeight_ofReal u hu, witnessMovingChartPlace, ← ENNReal.ofReal_mul' (Real.exp_pos _).le]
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

/-- Fat chart margins sum with the marked rooted count. The coefficient must
vanish off the fat envelope and the displayed margin must hold on its support. -/
private theorem witnessMovingMarkedFatRate_le_of_chartMargins {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s' : ℕ) (hs' : 1 ≤ s')
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (s ε c u p : ℝ) (hu : 0 ≤ u)
    (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ)
    (ch : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (z : RGTorusPattern T → ℂ)
    (hzero : ∀ P, marked.fatEnvelope β ξ T hT x s' P.1 = 0 →
      witnessMovingChartPlace cut y s ε c W B (ch P) (z P) = 0)
    (hmargin : ∀ P, marked.fatEnvelope β ξ T hT x s' P.1 ≠ 0 →
      witnessMovingChartActivity cut y (2 * s + ε) (c * Real.exp (2 * s + ε))
        (ch P) (z P) W B ≤
        Real.exp (-p * (rgTorusPatternSize P : ℝ))) :
    (∑' P, witnessMovingChartPlace cut y s ε c W B (ch P) (z P) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (rgTorusPatternSupport P)) ≤
      ∑ m ∈ Finset.univ.image (fun P : RGTorusPattern T => rgTorusPatternSize P),
        if max (s' : ℝ) (D.fatSize β) ≤ m then
          ENNReal.ofReal ((Real.exp (marked.epsilonMarked β +
            D.shapeConstant / (T.scale : ℝ)) * Real.exp (-p + 12 * s + 2 * u)) ^ m) else 0 := by
  apply witnessMarkedFatRate_le_of_pointwise D marked β hβ ξ hξ T hT x s' hs'
    _ _ (Real.exp_pos _).le
  intro P
  split_ifs with hfat
  · exact witnessMovingMarkedFatPlace_le_of_chartMargin cut y s ε c u p hu W B P (ch P) (z P)
      (hmargin P hfat)
  · rw [hzero P (not_not.mp hfat), zero_mul]

/-- A zero coefficient has zero chart activity. -/
private theorem witnessMovingChartPlace_zero {T : RGTorusShape} (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (s ε c : ℝ)
    (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ)
    (P : RGTorusPattern T) (ch : TorusFirstTreesInputChart P) :
    witnessMovingChartPlace cut y s ε c W B ch 0 = 0 := by
  simp [witnessMovingChartPlace, witnessMovingChartActivity, witnessMovingChartEnvelope]

/-- The all-fat chart margin applies to the marked envelope split itself. -/
private theorem witnessMovingMarkedFatRate_le_of_allFatMargins {Ξ : Type} [TopologicalSpace Ξ]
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
    (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ)
    (hmargin : ∀ P, marked.fatEnvelope β ξ T hT x s' P.1 ≠ 0 → ∀ z : ℂ,
      ‖z‖ ≤ Real.exp ((p / 32) * (2 * (rgTorusPatternSize P : ℝ))) →
      witnessMovingChartActivity cut y (2 * s + ε) (c * Real.exp (2 * s + ε))
        (mkChart P) z W B ≤
        Real.exp (-r * (rgTorusPatternSize P : ℝ))) :
    (∑' P, witnessMovingChartPlace cut y s ε c W B (mkChart P)
        ((witnessSlotSplitOfEnvelopes D marked β hβ ξ hξ T hT x s' hs' cut y C
          ordChart mkChart hordDet hmkDet).mkF P) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (rgTorusPatternSupport P)) ≤
      ∑ m ∈ Finset.univ.image (fun P : RGTorusPattern T => rgTorusPatternSize P),
        if max (s' : ℝ) (D.fatSize β) ≤ m then
          ENNReal.ofReal ((Real.exp (marked.epsilonMarked β +
            D.shapeConstant / (T.scale : ℝ)) * Real.exp (-r + 12 * s + 2 * u)) ^ m) else 0 := by
  apply witnessMovingMarkedFatRate_le_of_chartMargins D marked β hβ ξ hξ T hT x s' hs'
    cut y s ε c u r hu W B mkChart
  · intro P hzero
    have hz : (witnessSlotSplitOfEnvelopes D marked β hβ ξ hξ T hT x s' hs' cut y C
        ordChart mkChart hordDet hmkDet).mkF P = 0 := by
      simp [witnessSlotSplitOfEnvelopes, hzero, envelopeFraction_zero_left]
    rw [hz]
    exact witnessMovingChartPlace_zero cut y s ε c W B P (mkChart P)
  · intro P hfat
    exact hmargin P hfat _ (witnessMarkedFatCoefficient_le_of_exponent D marked β hβ ξ hξ
      T hT x s' hs' cut y hy C ordChart mkChart hordDet hmkDet p hp P)
/-- A fixed gap after traversal and entropy costs gives exponential threshold decay. -/
private theorem witnessMovingMarkedFatRate_exp_le_of_allFatMargins {Ξ : Type} [TopologicalSpace Ξ]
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
    (s ε c u p r a : ℝ) (hu : 0 ≤ u) (ha : 0 < a) (hp : marked.epsilonMarked β ≤ p / 16)
    (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ)
    (hmargin : ∀ P, marked.fatEnvelope β ξ T hT x s' P.1 ≠ 0 → ∀ z : ℂ,
      ‖z‖ ≤ Real.exp ((p / 32) * (2 * (rgTorusPatternSize P : ℝ))) →
      witnessMovingChartActivity cut y (2 * s + ε) (c * Real.exp (2 * s + ε))
        (mkChart P) z W B ≤
        Real.exp (-r * (rgTorusPatternSize P : ℝ)))
    (hgap : Real.exp (marked.epsilonMarked β + D.shapeConstant / (T.scale : ℝ)) *
      Real.exp (-r + 12 * s + 2 * u) ≤ Real.exp (-2 * a)) :
    (∑' P, witnessMovingChartPlace cut y s ε c W B (mkChart P)
        ((witnessSlotSplitOfEnvelopes D marked β hβ ξ hξ T hT x s' hs' cut y C
          ordChart mkChart hordDet hmkDet).mkF P) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (rgTorusPatternSupport P)) ≤
      ENNReal.ofReal ((1 - Real.exp (-a))⁻¹ *
        Real.exp (-a * max (s' : ℝ) (D.fatSize β))) := by
  apply (witnessMovingMarkedFatRate_le_of_allFatMargins D marked β hβ ξ hξ T hT x s' hs'
    cut y hy C ordChart mkChart hordDet hmkDet s ε c u p r hu hp W B hmargin).trans
  exact witnessMarked_sizeSum_le_geometric _ _ a _ ha
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hgap

/-- Conditional marked-node rate with a common thin and fat exponential margin.
The split, charts and Gram vectors are shared by both estimates. -/
theorem witnessMovingMarkedRate_exp_le_of_margins {Ξ : Type} [TopologicalSpace Ξ]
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
    (s ε c L u p r a : ℝ) (hu : 0 ≤ u) (ha : 0 < a)
    (hp : marked.epsilonMarked β ≤ p / 16)
    (W : HexCoord → ℝ) (B : CorrectGramBlackForm → ℝ)
    (hL : 0 ≤ L)
    (ho : ∀ (P : RGTorusPattern T) (z : ℂ), witnessMovingChartActivity cut y (2 * s + ε) (c * Real.exp (2 * s + ε))
        (TorusFirstTreesInputChart.ordinary P) z W B ≤ ‖z‖ * L ^ (2 * rgTorusPatternSize P))
    (hq0 : 0 ≤ D.C₀ * (Real.exp (-D.c₀ * Real.rpow β (3 / 10)) * L ^ 2 *
      Real.exp (12 * s + 2 * u)))
    (hq : D.C₀ * (Real.exp (-D.c₀ * Real.rpow β (3 / 10)) * L ^ 2 *
      Real.exp (12 * s + 2 * u)) ≤ Real.exp (-2 * a))
    (hmargin : ∀ P, marked.fatEnvelope β ξ T hT x s' P.1 ≠ 0 → ∀ z : ℂ,
      ‖z‖ ≤ Real.exp ((p / 32) * (2 * (rgTorusPatternSize P : ℝ))) →
      witnessMovingChartActivity cut y (2 * s + ε) (c * Real.exp (2 * s + ε))
        (mkChart P) z W B ≤
        Real.exp (-r * (rgTorusPatternSize P : ℝ)))
    (hgap : Real.exp (marked.epsilonMarked β + D.shapeConstant / (T.scale : ℝ)) *
      Real.exp (-r + 12 * s + 2 * u) ≤ Real.exp (-2 * a)) :
    (∑' P, (witnessSlotSplitOfEnvelopes D marked β hβ ξ hξ T hT x s' hs' cut y C
      ordChart mkChart hordDet hmkDet).movingMarkPlace s ε c W B P *
      TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (rgTorusPatternSupport P)) ≤
      ENNReal.ofReal ((1 - Real.exp (-a))⁻¹ * Real.exp (-a * max (s' : ℝ) (D.fatSize β))) +
      ENNReal.ofReal ((1 - Real.exp (-a))⁻¹ * Real.exp (-a * max (s' : ℝ) (D.fatSize β))) := by
  let sp := witnessSlotSplitOfEnvelopes D marked β hβ ξ hξ T hT x s' hs' cut y C
    ordChart mkChart hordDet hmkDet
  change (∑' P, (witnessMovingChartPlace cut y s ε c W B (TorusFirstTreesInputChart.ordinary P)
      (sp.mkT P) + witnessMovingChartPlace cut y s ε c W B (sp.mkChart P) (sp.mkF P)) *
      TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (rgTorusPatternSupport P)) ≤ _
  simp_rw [add_mul]
  rw [ENNReal.tsum_add]
  apply add_le_add
  · exact witnessMovingMarkedThinRate_exp_le_of_margin D marked β hβ ξ hξ T hT x s' hs' cut y hy C
      ordChart mkChart hordDet hmkDet s ε c L u a hu ha W B hL ho hq0 hq
  · exact witnessMovingMarkedFatRate_exp_le_of_allFatMargins D marked β hβ ξ hξ T hT x s' hs' cut y hy C
      ordChart mkChart hordDet hmkDet s ε c u p r a hu ha hp W B hmargin hgap

end TiltedIsing.Impl.Transfer
end
