-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputFixedPeriod
import all TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import Mathlib.Tactic

/-! # On bounded configurations the native weight is bounded -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG SimpleGraph

/-- The coarse bound for a fixed number of observed positions. In a
local variation limit the order is fixed, so no uniformity in that
number is needed for this comparison. -/
theorem nativeUVTreeLength_le_card_sqrt_diam {X : Type*} [PseudoMetricSpace X]
    (s : Finset X) (hs : s.Nonempty) :
    nativeUVTreeLength s ≤ (s.card : ℝ) * Real.sqrt (Metric.diam (s : Set X)) := by
  classical
  letI : Nonempty {x // x ∈ s} := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  obtain ⟨T, _, ht⟩ := (connected_top : (⊤ : SimpleGraph {x // x ∈ s}).Connected).exists_isTree_le
  letI edgeFintype (G : SimpleGraph {x // x ∈ s}) : Fintype G.edgeSet := Fintype.ofFinite _
  let E : Finset (Sym2 {x // x ∈ s}) := T.edgeFinset
  have hn : ∀ e : Sym2 {x // x ∈ s}, 0 ≤ referenceUV_steinerEdgeCost s e := by
    intro e
    induction e using Sym2.inductionOn
    exact Real.sqrt_nonneg _
  have hc (G : SimpleGraph {x // x ∈ s}) :
      referenceUV_steinerTreeCost s G = ∑ e ∈ G.edgeFinset, referenceUV_steinerEdgeCost s e := by
    unfold referenceUV_steinerTreeCost
    rfl
  have hb : BddBelow {t | ∃ T : SimpleGraph {x // x ∈ s},
      T.IsTree ∧ t = referenceUV_steinerTreeCost s T} := by
    refine ⟨0, ?_⟩
    rintro t ⟨G, _, rfl⟩
    rw [hc]
    exact Finset.sum_nonneg fun e _ => hn e
  have he (e : Sym2 {x // x ∈ s}) :
      referenceUV_steinerEdgeCost s e ≤ Real.sqrt (Metric.diam (s : Set X)) := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      exact Real.sqrt_le_sqrt (Metric.dist_le_diam_of_mem (Finset.finite_toSet _).isBounded x.property y.property)
  have hE : E.card ≤ s.card := by
    have hcard := ht.card_edgeFinset
    simpa only [E, Fintype.card_coe] using (Nat.le_add_right E.card 1).trans hcard.le
  calc
    _ ≤ referenceUV_steinerTreeCost s T := csInf_le hb ⟨T, ht, rfl⟩
    _ ≤ (E.card : ℝ) * Real.sqrt (Metric.diam (s : Set X)) := by
      rw [hc]
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := E) fun e _ => he e)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hE) (Real.sqrt_nonneg _)

/-- A uniform upper bound on the native weight on every bounded
configuration of the prescribed order. -/
theorem nativeUVWeight_le_of_diam {I X : Type*} [Fintype I] [Nonempty I] [PseudoMetricSpace X]
    (c D : ℝ) (hc : 0 ≤ c) (x : I → X)
    (hD : letI : DecidableEq X := Classical.decEq X
      Metric.diam ((Finset.univ.image x : Finset X) : Set X) ≤ D) :
    nativeUVWeight c x ≤ ENNReal.ofReal ((1+D)^2 *
      Real.exp (c * (Fintype.card I : ℝ) * Real.sqrt D)) := by
  classical
  let s := Finset.univ.image x
  have hs : s.Nonempty := Finset.univ_nonempty.image _
  have hD₀ := Metric.diam_nonneg.trans hD
  change ENNReal.ofReal ((1+Metric.diam (s : Set X))^2 *
    Real.exp (c * nativeUVTreeLength s)) ≤ _
  apply ENNReal.ofReal_le_ofReal
  have hcard : s.card ≤ Fintype.card I := Finset.card_image_le.trans_eq Finset.card_univ
  have hcard' : (s.card : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast hcard
  have hlen : nativeUVTreeLength s ≤ (Fintype.card I : ℝ) * Real.sqrt D :=
    (nativeUVTreeLength_le_card_sqrt_diam s hs).trans
      (mul_le_mul hcard' (Real.sqrt_le_sqrt hD) (Real.sqrt_nonneg _) (by positivity))
  apply mul_le_mul
  · exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · rw [mul_assoc]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlen hc)
  · exact (Real.exp_pos _).le
  · positivity

/-- Fixed-period removal in the spanning-tree weight used by the
native statement. The comparison here uses compactness only at the
already fixed period, so the multiplicative constant may depend on
the period and the field and source degrees. -/
theorem nativeUVInput_fixedPeriod_fermion_nativeWeight (w : ℝ) (hw : 0 < w) :
    ∃ c > 0, ∃ γ > 0, ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
      ∀ (h f m : ℕ), 2 ≤ f →
      ∀ (χ : Fin m → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin m),
        ∃ U : ℕ → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ,
          Tendsto (fun M => ∑' r, ENNReal.ofReal (γ^r) * ∫⁻ x,
            nativeUVWeight c (referenceUV_toSquareTorus L ∘ x) ∂
              (nativeUVCoefficient L hL w hw h (max h M) r χ α j - U r).variation) atTop (𝓝 0) := by
  classical
  obtain ⟨κ, hκ, γ, hγ, H⟩ := nativeUVInput_fixedPeriod_fermion w hw
  refine ⟨κ, hκ, γ, hγ, ?_⟩
  intro L _ hL hs h f m hf χ α j
  rcases Nat.even_or_odd f with he | ho
  · obtain ⟨E, hE, hlim⟩ := H h f m ⟨hf, he⟩
    obtain ⟨U, _, hU⟩ := hlim L hL hs χ α j
    refine ⟨U, ?_⟩
    letI : Nonempty (Fin f ⊕ Fin m) := ⟨j⟩
    let D := Metric.diam (Set.univ : Set (ReferenceUVSquareTorus L))
    let K := ENNReal.ofReal ((1+D)^2 * Real.exp (κ * (Fintype.card (Fin f ⊕ Fin m) : ℝ) * Real.sqrt D))
    have hbound (x : (Fin f ⊕ Fin m) → ℝ × ℝ) :
        nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ≤
          K * referenceUV_torusSteinerWeight L κ x := by
      refine (nativeUVWeight_le_of_diam κ D hκ.le _ ?_).trans ?_
      · exact Metric.diam_mono (Set.subset_univ _) isCompact_univ.isBounded
      · exact le_mul_of_one_le_right' (referenceUV_torusSteinerWeight_one_le L κ hκ.le x)
    have hK : K ≠ ⊤ := ENNReal.ofReal_ne_top
    have hP := ENNReal.Tendsto.const_mul hU (Or.inr hK)
    rw [mul_zero] at hP
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hP
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun M => ?_)
    simp only [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun r => ?_
    rw [mul_left_comm K]
    apply mul_le_mul' le_rfl
    refine (lintegral_mono hbound).trans_eq ?_
    exact lintegral_const_mul _ (referenceUV_torusSteinerWeight_measurable L κ)
  · refine ⟨fun _ => 0, ?_⟩
    simpa [nativeUVCoefficient, referenceUV_torusCoefficient_eq_zero_of_odd ho] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))

end TiltedIsing.Impl.Reference
