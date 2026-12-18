-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedCentralLimit
public import TiltedIsing.Impl.Reference.C3QuarticOccupiedFastBound
import Mathlib.Tactic

/-! # Integrated fast C.3 rows paired with the surviving slow factor -/

public section

open MeasureTheory Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters

private theorem occupiedRow_polynomial_product {I : Type*} [Fintype I]
    (a : I → ℝ) (ha : ∀ i, 0 < a i) (K : ℝ) :
    (∏ i, K/(a i)^4) * (∏ i, a i) = (∏ _ : I, K) * (∏ i, ((a i)^3)⁻¹) := by
  classical
  simp only [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hi := (ha i).ne'
  field_simp

/-- The signed fast factors of a compatible occupied row have a plane
limit in the pinned chart. The slow amplitude may use one power of the
selected displacements, paid by taking four powers of decay on each
fast line. Both occurrence signs stay in the limiting row. -/
theorem packet7C3OccupiedRow_integrable_and_integral_tendsto_of_slowFactor
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s)
    (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    {r m t : ℕ} (A : GaussianOccurrenceFamily (Fin (r+1)) (m+m+t))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (v : Fin (m+m+t) → ℝ × ℝ) (χ ψ : Fin m → Bool) :
    let P := packet7C3Parameters G
    let S := H.1.val
    let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
    let I := {i : Fin (r+1) // i ≠ root}
    let p := renormalizedAnchorParent J (wickSpanningTrees_isTree H.1.property).connected root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let ib := jetKernelOneStepHistoryBlackEmbedding H.2.val
    let iw := jetKernelOneStepHistoryWhiteEmbedding H.2.val
    let b (i : Fin m) := Fin.castAdd t (Fin.castAdd m i)
    let w (i : Fin m) := Fin.castAdd t (Fin.natAdd m i)
    let offset (i : I) := v (b (ib (k i))) - v (w (iw (k i)))
    let fwd (i : I) : Bool := decide (A.blackVertex (ib (k i)) = i.val)
    let extend (a : I → ℝ × ℝ) (i : Fin (r+1)) := if hi : i ≠ root then a ⟨i, hi⟩ else 0
    let D (a : I → ℝ × ℝ) (i : I) := if fwd i then a i + (offset i - extend a (p i))
      else extend a (p i) + (offset i - a i)
    let Q (L : ℝ) := D ⁻¹' Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (s*L/2))
    let ν := Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
    let x (a : I → ℝ × ℝ) (i : Fin m) := v (b i) + extend a (A.blackVertex i)
    let y (a : I → ℝ × ℝ) (i : Fin m) := v (w i) + extend a (A.whiteVertex i)
    let C (L : ℝ) a := packet7C3OccupiedProbeMatrix P s L j z χ ψ (x a) (y a)
    let C₀ a : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i l =>
      if χ i = ψ l then -(P.sqrtDisc : ℂ) *
        shellInverseFourierInterpolation
          (packet7C3WardVacuumMultiplier P 2 j z (if χ i then 1 else -1)) (y a l - x a i)
      else 0
    let F (M : Matrix (Fin m) (Fin m) ℂ) :=
      (A.wickSign * (contractionHistorySign H.2.val : ℂ)) *
        contractionCovarianceProduct M H.2.val *
        ∫ u in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S A.blackVertex A.whiteVertex M u H.2.val).det
    ∀ (E : ℝ → (I → ℝ × ℝ) → ℂ) (E₀ : (I → ℝ × ℝ) → ℂ) (B : ℝ),
      0 ≤ B → (∀ᶠ L in atTop, Measurable (fun a => F (C L a) * E L a)) →
      (∀ᶠ L in atTop, ∀ a, ‖E L a‖ ≤ B * ∏ i, (1 + ‖D a i‖)) →
      (∀ a, Tendsto (fun L => E L a) atTop (𝓝 (E₀ a))) →
      Integrable (fun a => F (C₀ a) * E₀ a) ν ∧
      Tendsto (fun L => ∫ a in Q L, F (C L a) * E L a ∂ν)
        atTop (𝓝 (∫ a, F (C₀ a) * E₀ a ∂ν)) := by
  classical
  intro P S J I p k ib iw b w offset fwd extend D Q ν x y C C₀ F E E₀ B hB hEmeas hE hElim
  have hJ : J.Connected := (wickSpanningTrees_isTree H.1.property).connected
  have hRoot (i : Fin (r+1)) (hi : i ≠ root) : J.dist root root < J.dist i root := by
    rw [SimpleGraph.dist_self]
    exact hJ.pos_dist_of_ne hi
  let Γ := P.sqrtDisc * (2 * (192*2/(Real.pi^2*P.sqrtDisc)/2^j))
  have hΓ : 0 ≤ Γ := by
    have hp := P.sqrtDisc_pos
    dsimp only [Γ]
    positivity
  obtain ⟨K, hK, hLines⟩ := packet7C3OccupiedTreeLines_norm_le_on_center G j 4
  have hSign : ‖A.wickSign * (contractionHistorySign H.2.val : ℂ)‖ = 1 := by
    obtain ⟨ε, hε⟩ := A.wickSign_is_unit_sign
    rw [norm_mul, hε, firstTree_unitSign_norm, firstTree_unitSign_norm, mul_one]
  have hT : ∀ᶠ L : ℝ in atTop, 2 ≤ s*L := by
    filter_upwards [eventually_ge_atTop (2/s)] with L hL
    exact mul_comm L s ▸ (div_le_iff₀ hs).mp hL
  apply packet7C3CentralTree_integrable_and_integral_tendsto_of_domination root (fun i => J.dist i root) hRoot p
    (renormalizedAnchorParent_decreases J hJ root) offset fwd s hs
    (fun L a => F (C L a) * E L a) (fun a => F (C₀ a) * E₀ a)
    (Γ^(m-S.toList.length) * B * ∏ _ : I, K)
  · positivity
  · exact hEmeas.mono fun L hL => hL.aestronglyMeasurable
  · filter_upwards [hT, eventually_gt_atTop (0 : ℝ), hE] with L hTL hL hEL
    intro a ha
    have hCenter (i : I) : ‖D a i‖ ≤ s*L/2 := by
      have h := ha i (Set.mem_univ i)
      simpa only [Metric.mem_closedBall, dist_zero_right] using h
    have hExt (i : I) : extend a i.val = a i := dif_pos i.property
    have hD (i : I) :
        (if A.blackVertex (ib (k i)) = i.val then extend a i.val + (offset i - extend a (p i))
          else extend a (p i) + (offset i - extend a i.val)) = D a i := by
      simp only [D, fwd, decide_eq_true_eq, hExt]
    have hLine : ‖contractionCovarianceProduct (C L a) H.2.val‖ ≤
        ∏ i : I, K/(1+‖D a i‖)^4 := by
      have h := hLines s L hs hL hTL z hz A H root v χ ψ (extend a)
        (fun i => (congrArg norm (hD i)).le.trans (hCenter i))
      refine h.trans_eq ?_
      apply Finset.prod_congr rfl
      intro i _
      rw [← hD i]
    have hGram := packet7C3OccupiedResidualIntegral_le P s L hs hL j z hz χ ψ (x a) (y a)
      S A.blackVertex A.whiteVertex H.2.val
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_mul, hSign, one_mul]
    calc
      _ ≤ ((∏ i : I, K/(1+‖D a i‖)^4) * Γ^(m-S.toList.length)) *
          (B * ∏ i, (1+‖D a i‖)) :=
        mul_le_mul (mul_le_mul hLine hGram (norm_nonneg _) (by positivity))
          (hEL a) (norm_nonneg _) (by positivity)
      _ = (Γ^(m-S.toList.length) * B) *
          ((∏ i : I, K/(1+‖D a i‖)^4) * ∏ i, (1+‖D a i‖)) := by ring
      _ = _ := by
        rw [occupiedRow_polynomial_product (fun i => 1+‖D a i‖) (fun _ => by positivity) K]
        rw [← mul_assoc]
  · intro a
    exact packet7C3OccupiedSignedFactors_tendsto A S H.1.property H.2.val
      (packet7C3OccupiedProbeMatrix_tendsto_plane G s hs j z hz χ ψ (x a) (y a))
      (hElim a)

/-- The integral convergence of the dominated signed rows. -/
theorem packet7C3OccupiedRow_integral_tendsto_of_slowFactor
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s)
    (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    {r m t : ℕ} (A : GaussianOccurrenceFamily (Fin (r+1)) (m+m+t))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (v : Fin (m+m+t) → ℝ × ℝ) (χ ψ : Fin m → Bool) :
    let P := packet7C3Parameters G
    let S := H.1.val
    let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
    let I := {i : Fin (r+1) // i ≠ root}
    let p := renormalizedAnchorParent J (wickSpanningTrees_isTree H.1.property).connected root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let ib := jetKernelOneStepHistoryBlackEmbedding H.2.val
    let iw := jetKernelOneStepHistoryWhiteEmbedding H.2.val
    let b (i : Fin m) := Fin.castAdd t (Fin.castAdd m i)
    let w (i : Fin m) := Fin.castAdd t (Fin.natAdd m i)
    let offset (i : I) := v (b (ib (k i))) - v (w (iw (k i)))
    let fwd (i : I) : Bool := decide (A.blackVertex (ib (k i)) = i.val)
    let extend (a : I → ℝ × ℝ) (i : Fin (r+1)) := if hi : i ≠ root then a ⟨i, hi⟩ else 0
    let D (a : I → ℝ × ℝ) (i : I) := if fwd i then a i + (offset i - extend a (p i))
      else extend a (p i) + (offset i - a i)
    let Q (L : ℝ) := D ⁻¹' Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (s*L/2))
    let ν := Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
    let x (a : I → ℝ × ℝ) (i : Fin m) := v (b i) + extend a (A.blackVertex i)
    let y (a : I → ℝ × ℝ) (i : Fin m) := v (w i) + extend a (A.whiteVertex i)
    let C (L : ℝ) a := packet7C3OccupiedProbeMatrix P s L j z χ ψ (x a) (y a)
    let C₀ a : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i l =>
      if χ i = ψ l then -(P.sqrtDisc : ℂ) *
        shellInverseFourierInterpolation
          (packet7C3WardVacuumMultiplier P 2 j z (if χ i then 1 else -1)) (y a l - x a i)
      else 0
    let F (M : Matrix (Fin m) (Fin m) ℂ) :=
      (A.wickSign * (contractionHistorySign H.2.val : ℂ)) *
        contractionCovarianceProduct M H.2.val *
        ∫ u in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S A.blackVertex A.whiteVertex M u H.2.val).det
    ∀ (E : ℝ → (I → ℝ × ℝ) → ℂ) (E₀ : (I → ℝ × ℝ) → ℂ) (B : ℝ),
      0 ≤ B → (∀ᶠ L in atTop, Measurable (fun a => F (C L a) * E L a)) →
      (∀ᶠ L in atTop, ∀ a, ‖E L a‖ ≤ B * ∏ i, (1 + ‖D a i‖)) →
      (∀ a, Tendsto (fun L => E L a) atTop (𝓝 (E₀ a))) →
      Tendsto (fun L => ∫ a in Q L, F (C L a) * E L a ∂ν)
        atTop (𝓝 (∫ a, F (C₀ a) * E₀ a ∂ν)) := by
  intro P S J I p k ib iw b w offset fwd extend D Q ν x y C C₀ F E E₀ B hB hEmeas hE hElim
  exact (packet7C3OccupiedRow_integrable_and_integral_tendsto_of_slowFactor
    G s hs j z hz A H root v χ ψ E E₀ B hB hEmeas hE hElim).2

end TiltedIsing.Impl.Reference
