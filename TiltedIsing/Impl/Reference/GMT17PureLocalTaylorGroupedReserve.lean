-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDiameterTree
import TiltedIsing.Impl.RG.ShortMemorySpatialMoments
import Mathlib.Tactic

/-! # The long-lift reserve with grouped incoming supports

The rooted norm pays one diameter per incoming support, independently of
the Wick degree at that support. On a long lift the same diameter weights
and tree-line lengths pay a uniform inverse-square size factor. This is
the grouped version of the reserve in manuscript the proof of Lemma 5.36 [`lem:finite-size-source-kernels`].
-/

public section

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG

/-- On lifts with two distant occurrences, the product of reserved
spatial weights pays the inverse-square finite-size factor. Each
incoming support contributes only one diameter weight. -/
theorem labelledTree_longLift_inverseSquare_reserve {E : Type*} [PseudoMetricSpace E]
    [DecidableEq E] {κ : ℝ} (hκ : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {r : ℕ}
      (T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees})
      (X : Fin (r + 1) → Finset E) (a b : Fin r → E),
      (∀ j, a j ∈ X (firstTreeLabelledParent T j)) → (∀ j, b j ∈ X j.succ) →
      ∀ {L : ℝ}, 0 < L →
      ∀ (u v : E), u ∈ Finset.univ.biUnion X → v ∈ Finset.univ.biUnion X →
        L / 2 ≤ dist u v →
      1 ≤ (K / L^2) *
        ((∏ i, Real.exp (κ * Real.sqrt (Metric.diam (↑(X i) : Set E)))) *
          ∏ j, Real.exp (κ * Real.sqrt (dist (a j) (b j)))) := by
  obtain ⟨K, hK, hp⟩ := shortMemory_polynomial_le_stretched_exp κ hκ
  refine ⟨4*K, by positivity, ?_⟩
  intro r T X a b ha hb L hL u v hu hv hfar
  let S := Finset.univ.biUnion X
  let d := Metric.diam (↑S : Set E)
  let W := (∏ i, Real.exp (κ * Real.sqrt (Metric.diam (↑(X i) : Set E)))) *
    ∏ j, Real.exp (κ * Real.sqrt (dist (a j) (b j)))
  have hdd : L / 2 ≤ d := hfar.trans
    (Metric.dist_le_diam_of_mem S.finite_toSet.isBounded hu hv)
  have hspatial : Real.exp (κ * Real.sqrt d) ≤ W := by
    simpa only [one_mul, d, S, W] using
      labelledTree_diameterWeight_le κ 1 hκ.le zero_le_one T X a b ha hb
  have hp' : (1+d)^2 ≤ K*W :=
    (hp d Metric.diam_nonneg).trans (mul_le_mul_of_nonneg_left hspatial hK.le)
  have hsize : (L/2)^2 ≤ K*W :=
    (pow_le_pow_left₀ (by positivity) (by linarith only [hdd] : L/2 ≤ 1+d) _).trans hp'
  change 1 ≤ (4*K / L^2) * W
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hL), one_mul]
  linarith only [hsize]

end TiltedIsing.Impl.Reference.SiteCluster
