-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticReadout
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellTreeIntegral
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarVariation
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellTreeIntegral
import Mathlib.Tactic

/-! # Steiner mass for the occupied ordinary kinetic test -/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The retained kinetic pair pays for its displacement in the
two-slot Steiner norm. The estimate includes the exact Haar
normalization and no next-shell field divisor. -/
theorem nativeKineticTestTwo_retainedPair_area_enorm_le_steiner
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius D / 2)*L)]
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      n ∈ irModes (packet7InitialRadius D) L)
    (β : Fin 2 → Bool × Bool) (y : Fin 2 → ℝ × ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    let c := packet7InitialRadius D
    let s := c/2
    let Q := packet7C3Parameters D
    let T := s*L
    let a : ℝ := (Real.sqrt (s^3 * Q.sqrtDisc))⁻¹
    ‖(T : ℂ)^2 * nativeKineticTestTwo c L
      (ExteriorAlgebra.ιMulti ℂ 2 (fun i => packet7C3RetainedPositionProbe c L T a (β i) (y i)))‖ₑ ≤
      ENNReal.ofReal Q.sqrtDisc * referenceUV_torusSteinerWeight T κ y := by
  classical
  intro c s Q T a
  let Y := Finset.univ.image (fun i => referenceUV_toSquareTorus T (y i))
  have hY : Y.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  have hD : dist (referenceUV_toSquareTorus T (y 1)) (referenceUV_toSquareTorus T (y 0)) ≤
      Metric.diam (↑Y : Set (ReferenceUVSquareTorus T)) :=
    Metric.dist_le_diam_of_mem Y.finite_toSet.isBounded
      (Finset.mem_image_of_mem _ (Finset.mem_univ 1)) (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
  have hi : 1 ≤ Real.exp (2*κ*referenceUV_steinerLength Y) := Real.one_le_exp (by
    positivity [referenceUV_steinerLength_nonneg Y hY])
  have hd : Metric.diam (↑Y : Set (ReferenceUVSquareTorus T)) ≤ referenceUV_steinerWeight κ Y := by
    unfold referenceUV_steinerWeight
    have hsq : Metric.diam (↑Y : Set (ReferenceUVSquareTorus T)) ≤
        (1 + Metric.diam (↑Y : Set (ReferenceUVSquareTorus T)))^2 := by
      nlinarith [sq_nonneg (Metric.diam (↑Y : Set (ReferenceUVSquareTorus T))),
        Metric.diam_nonneg (s := (↑Y : Set (ReferenceUVSquareTorus T)))]
    exact hsq.trans (le_mul_of_one_le_right (sq_nonneg _) hi)
  rw [← ofReal_norm, referenceUV_torusSteinerWeight, referenceUV_steinerTupleWeight,
    ← ENNReal.ofReal_mul Q.sqrtDisc_pos.le]
  exact ENNReal.ofReal_le_ofReal ((nativeKineticTestTwo_retainedPair_area_norm_le D hL hMode β y).trans
    (mul_le_mul_of_nonneg_left (hD.trans hd) Q.sqrtDisc_pos.le))

/-- An absolute spatial integral tested by a retained Steiner weight
is bounded by one weighted line mass per tree edge and one weighted
coefficient mass per occupied incoming block. The line kernels and the
complex integrand are on the same restored torus. -/
theorem nativeRestoredTree_steinerIntegral_le
    {n : ℕ} {f : Fin (n+1) → ℕ} [∀ i, Nonempty (Fin (f i) ⊕ Fin 0)]
    {J : Type*} [Fintype J]
    (L : ℝ) [Fact (0 < L)] {κ : ℝ} (hκ : 0 ≤ κ)
    (root : Fin (n+1)) (rank : Fin (n+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1))
    (hp : ∀ i, rank (p i) < rank i.val)
    (a : ∀ i : {i : Fin (n+1) // i ≠ root}, (Fin (f (p i)) ⊕ Fin 0))
    (b : ∀ i : {i : Fin (n+1) // i ≠ root}, (Fin (f i.val) ⊕ Fin 0))
    (K : {i : Fin (n+1) // i ≠ root} → (ℝ × ℝ) → ℂ)
    (hK : ∀ i, Continuous (K i))
    (hCell : ∀ i y, ‖K i (referenceUV_squareCellLift L (referenceUV_toSquareTorus L y))‖ =
      ‖K i y‖)
    (keep : J → Σ i, (Fin (f i) ⊕ Fin 0))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (F : (∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) → ℂ) (B : ℝ≥0∞)
    (hB : ∀ x, ‖F x‖ₑ ≤ B *
      referenceUV_torusSteinerWeight L κ (fun j => x (keep j).1 (keep j).2) *
      ∏ i : {i : Fin (n+1) // i ≠ root}, ‖K i (x i.val (b i) - x (p i) (a i))‖ₑ) :
    let G := ReferenceUVSquareTorus L
    let σ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (U i))
    ‖∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; σ]‖ₑ ≤
      (B * ∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(U i).variation) *
        ((volume : Measure G) Set.univ * ∏ i : {i : Fin (n+1) // i ≠ root},
          ∫⁻ y : G, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (0 : G) y) *
            ‖K i (referenceUV_squareCellLift L y)‖ₑ) := by
  classical
  intro G σ
  let E := {i : Fin (n+1) // i ≠ root}
  let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  let μ := Measure.pi fun i => (U i).variation
  let ν := (Measure.pi (fun _ : Fin (n+1) => (volume : Measure G))).prod μ
  let R (x : (Fin (n+1) → G) × X) (i : Fin (n+1)) :=
    referenceUV_restoreLift L (x.1 i,x.2 i)
  let d (i : E) (x : X) : G :=
    referenceUV_toSquareTorus L (x i.val (b i)) - referenceUV_toSquareTorus L (x (p i) (a i))
  let W (x : X) := ∏ i, referenceUV_torusSteinerWeight L κ (x i)
  let M (i : E) (y : G) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (0 : G) y) *
    ‖K i (referenceUV_squareCellLift L y)‖ₑ
  have hd (i : E) : Measurable (d i) :=
    ((referenceUV_toSquareTorus_measurable L).comp
      ((measurable_pi_apply (b i)).comp (measurable_pi_apply i.val))).sub
    ((referenceUV_toSquareTorus_measurable L).comp
      ((measurable_pi_apply (a i)).comp (measurable_pi_apply (p i))))
  have hM (i : E) : Measurable (M i) := by
    refine Measurable.mul ?_ ((hK i).measurable.enorm.comp (referenceUV_squareCellLift_measurable L))
    have hW : Continuous (fun y : G => referenceUV_steinerEdgeWeight κ 0 y) := by
      unfold referenceUV_steinerEdgeWeight
      fun_prop
    exact hW.measurable.ennreal_ofReal
  have hW : Measurable W := Finset.measurable_prod _ fun i _ =>
    (referenceUV_torusSteinerWeight_measurable L κ).comp (measurable_pi_apply i)
  have hR : Measurable R := Measurable.of_eval fun i =>
    (referenceUV_restoreLift_measurable L).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  let F₀ (v : (Fin (n+1) → G) × X) := (B * W v.2) *
    ∏ i : E, M i (v.1 i.val + (d i v.2 - v.1 (p i)))
  have hpw (v : (Fin (n+1) → G) × X) : ‖F (R v)‖ₑ ≤ F₀ v := by
    let Y (i : Fin (n+1)) := Finset.univ.image (fun l : (Fin (f i) ⊕ Fin 0) => referenceUV_toSquareTorus L (R v i l))
    let P (i : E) := referenceUV_toSquareTorus L (R v (p i) (a i))
    let Q (i : E) := referenceUV_toSquareTorus L (R v i.val (b i))
    have hsub : Finset.univ.image (fun l : J => referenceUV_toSquareTorus L (R v (keep l).1 (keep l).2))
        ⊆ Finset.univ.biUnion Y := by
      intro x hx
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_biUnion.mpr ⟨(keep l).1, Finset.mem_univ _,
        Finset.mem_image_of_mem _ (Finset.mem_univ (keep l).2)⟩
    obtain ⟨i⟩ := (inferInstance : Nonempty ((Fin (f root) ⊕ Fin 0)))
    have hn : (Finset.univ.biUnion Y).Nonempty := ⟨referenceUV_toSquareTorus L (R v root i),
      Finset.mem_biUnion.mpr ⟨root, Finset.mem_univ _,
        Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩
    have hwt := (referenceUV_steinerWeight_mono κ hκ hn hsub).trans
      (referenceUV_steinerWeight_tree_of_rank κ hκ root rank hr p hp Y P Q
        (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ (a i)))
        (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ (b i))))
    have h := ENNReal.ofReal_le_ofReal hwt
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => by
        unfold referenceUV_steinerWeight
        positivity),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => by unfold referenceUV_steinerWeight; positivity),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => by unfold referenceUV_steinerEdgeWeight; positivity)] at h
    have hY (i : Fin (n+1)) :
        ENNReal.ofReal (referenceUV_steinerWeight κ (Y i)) =
        referenceUV_torusSteinerWeight L κ (v.2 i) :=
      referenceUV_torusSteinerWeight_restore L κ (v.1 i,v.2 i)
    simp_rw [hY] at h
    refine (hB (R v)).trans (le_trans (mul_le_mul' (mul_le_mul' le_rfl h) le_rfl) ?_)
    change (B * (W v.2 * ∏ i : E, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (P i) (Q i)))) *
      (∏ i : E, ‖K i (R v i.val (b i) - R v (p i) (a i))‖ₑ) ≤ F₀ v
    unfold F₀
    rw [← mul_assoc B, mul_assoc (B * W v.2), ← Finset.prod_mul_distrib]
    refine mul_le_mul' le_rfl (Finset.prod_le_prod fun i _ => ?_)
    let y := R v i.val (b i) - R v (p i) (a i)
    have hsub (x z : ℝ × ℝ) : referenceUV_toSquareTorus L (x-z) =
        referenceUV_toSquareTorus L x - referenceUV_toSquareTorus L z :=
      Prod.ext (AddCircle.coe_sub L _ _) (AddCircle.coe_sub L _ _)
    have hy : referenceUV_toSquareTorus L y = Q i - P i := hsub _ _
    have he : Q i - P i = v.1 i.val + (d i v.2 - v.1 (p i)) := by
      unfold Q P R d
      have hr (v₀ : Fin (n+1)) (a₀ : Fin (f v₀) ⊕ Fin 0) :
          referenceUV_toSquareTorus L (referenceUV_restoreLift L (v.1 v₀,v.2 v₀) a₀) =
            referenceUV_toSquareTorus L (v.2 v₀ a₀) + v.1 v₀ :=
        referenceUV_squareCellLift_quotient L _
      rw [hr, hr]
      abel
    have hdist : dist (0 : G) (Q i-P i) = dist (P i) (Q i) := by
      rw [dist_zero_left, dist_comm (P i), dist_eq_norm]
    rw [← he, ← hy]
    simp only [M, hy, referenceUV_steinerEdgeWeight, hdist]
    have hnorm : ‖K i (referenceUV_squareCellLift L (referenceUV_toSquareTorus L y))‖ₑ =
        ‖K i y‖ₑ := by
      simpa only [ofReal_norm] using congrArg ENNReal.ofReal (hCell i y)
    rw [← hy, hnorm]
  have hinv : (volume : Measure G).IsAddRightInvariant := by
    change ((volume : Measure (AddCircle L)).prod volume).IsAddRightInvariant
    infer_instance
  let T₀ := ContinuousLinearMap.mul ℝ ℂ
  have ht : (σ.transpose T₀).variation = σ.variation :=
    VectorMeasure.variation_transpose_eq _ _ (by intro a b; simp [T₀, nnnorm_mul])
  calc
    _ ≤ ∫⁻ y, ‖F y‖ₑ ∂σ.variation := by
      rw [← ht]
      exact VectorMeasure.enorm_integral_le_lintegral_enorm_transpose
    _ ≤ ∫⁻ y, ‖F y‖ₑ ∂ν.map R :=
      lintegral_mono' (referenceUV_torusRestoreProduct_variation_le L U) le_rfl
    _ ≤ ∫⁻ v, F₀ v ∂ν :=
      (lintegral_map_le _ hR.aemeasurable).trans (lintegral_mono hpw)
    _ = _ := by
      have h := referenceUV_rootedTree_haarMass_with_weight
        (volume : Measure G) μ root rank hr p hp d hd M hM (fun x => B * W x)
        (measurable_const.mul hW)
      change (∫⁻ v, F₀ v ∂ν) = _
      rw [h, lintegral_const_mul _ hW, show (∫⁻ x, W x ∂μ) =
        ∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(U i).variation from
          lintegral_pi_mul _ _ (fun i => referenceUV_torusSteinerWeight_measurable L κ)]

end TiltedIsing.Impl.Reference.Packet7R1
