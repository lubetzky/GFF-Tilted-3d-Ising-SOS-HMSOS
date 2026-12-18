-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedPinnedRow
public import TiltedIsing.Impl.Reference.C3QuarticOccupiedHaarPin
import all TiltedIsing.Impl.Reference.C3WardVacuumIntegratedRows
import all TiltedIsing.Impl.Reference.C3AnnularPositiveSeries
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulantNaturality
import Mathlib.Tactic

/-! # The root-area factor of the signed occupied shell rows -/

public section

open MeasureTheory Metric
open scoped Matrix.Norms.Elementwise

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

private theorem occupiedProbeMatrix_continuous_bounded
    {m : ℕ} (P : GMT20Parameters) (s L : ℝ) (j : ℕ) (z : ℂ) (χ ψ : Fin m → Bool) :
    let Y := (Fin m → ℝ × ℝ) × (Fin m → ℝ × ℝ)
    let C (x : Y) := packet7C3OccupiedProbeMatrix P s L j z χ ψ x.1 x.2
    Continuous C ∧ ∃ B : ℝ, ∀ x, ‖C x‖ ≤ B := by
  intro Y C
  let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
  let B i (x : ℝ × ℝ) := packet7C3RetainedPositionProbe (2*s) L (s*L) a (χ i,true) x
  let W i (x : ℝ × ℝ) := packet7C3RetainedPositionProbe (2*s) L (s*L) a (ψ i,false) x
  let F l := packet7C3WardShellVacuumCovariance P (2*s) L j z l
  have hB i : Continuous (B i) := retainedPositionProbe_continuous _ _ _ _ _
  have hW i : Continuous (W i) := retainedPositionProbe_continuous _ _ _ _ _
  have hEntry (x : Y) (i k : Fin m) :
      C x i k = ∑ l, B i (x.1 i) (phiIdx l false) * F l * W k (x.2 k) (phiIdx l true) := rfl
  refine ⟨continuous_matrix fun i k => ?_, ?_⟩
  · simp only [hEntry]
    exact continuous_finsetSum _ fun l _ =>
      (((continuous_apply _).comp ((hB i).comp ((continuous_apply i).comp continuous_fst))).mul
        continuous_const).mul
      ((continuous_apply _).comp ((hW k).comp ((continuous_apply k).comp continuous_snd)))
  · have hB' i : ∃ R : ℝ, ∀ x, ‖B i x‖ ≤ R := retainedPositionProbe_norm_le _ _ _ _ _
    have hW' i : ∃ R : ℝ, ∀ x, ‖W i x‖ ≤ R := retainedPositionProbe_norm_le _ _ _ _ _
    choose M hM using hB'
    choose N hN using hW'
    let R := ∑ i, (max (M i) 0 + max (N i) 0)
    have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => by positivity
    let K := ∑ l, R * ‖F l‖ * R
    refine ⟨K, fun x => (Matrix.norm_le_iff (show 0 ≤ K by positivity)).mpr ?_⟩
    intro i k
    have hSingle (i : Fin m) : max (M i) 0 + max (N i) 0 ≤ R := by
      dsimp only [R]
      exact Finset.single_le_sum
        (fun (k : Fin m) _ => add_nonneg (le_max_right (M k) 0) (le_max_right (N k) 0))
        (Finset.mem_univ i)
    have hi : M i ≤ R :=
      ((le_max_left _ _).trans (le_add_of_nonneg_right (le_max_right (N i) 0))).trans
        (hSingle i)
    have hk : N k ≤ R :=
      ((le_max_left _ _).trans (le_add_of_nonneg_left (le_max_right (M k) 0))).trans
        (hSingle k)
    rw [hEntry]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun l _ => ?_
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right ((norm_le_pi_norm _ _).trans ((hM i _).trans hi))
      (norm_nonneg _)) ((norm_le_pi_norm _ _).trans ((hN k _).trans hk))
      (norm_nonneg _) (mul_nonneg hR (norm_nonneg _))

private theorem occupiedDensity_continuous
    {n m t d : ℕ} (A : GaussianOccurrenceFamily (Fin n) (m+m+t))
    (u : Finset (Fin (2*d))) (S : Finset (ForestPair (Fin n))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory m S.toList.length) :
    Continuous (fun y : (Fin m → Fin m → ℂ) × (Fin t → GeneratorSpace d) =>
      referenceUV_markedDensity A id id y.2 y.1 u S H) := by
  simp only [referenceUV_markedDensity, Matrix.submatrix_id_id, map_smul, smul_eq_mul]
  exact ((continuous_const.mul ((wardVacuumContractionProduct_continuous H).comp continuous_fst)).mul
    ((wardVacuumResidualIntegral_continuous S hS A.blackVertex A.whiteVertex H).comp continuous_fst)).mul
    (coordContinuous_ιMulti (fun i => (continuous_apply i).comp continuous_snd) u)

private theorem occupiedSlowVectors_continuous_bounded
    {X : Type*} [TopologicalSpace X] {t : ℕ} (c L T : ℝ) (a : ℂ)
    (β : Fin t → Bool × Bool) (p : Fin t → X → ℝ × ℝ)
    (hp : ∀ i, Continuous (p i)) :
    let E (x : X) (i : Fin t) := phiGen (shiftGen (packet7C3RetainedPositionProbe c L T a (β i) (p i x)))
    Continuous E ∧ ∃ B : ℝ, ∀ x, ‖E x‖ ≤ B := by
  intro E
  let Q := ((phiGen (m := irDim c L)).comp shiftGen).toContinuousLinearMap
  have hE : Continuous E := continuous_pi fun i => Q.continuous.comp
    ((retainedPositionProbe_continuous c L T a (β i)).comp (hp i))
  have hN (i : Fin t) : ∃ B : ℝ, ∀ x, ‖E x i‖ ≤ B := by
    obtain ⟨N,hN⟩ := retainedPositionProbe_norm_le c L T a (β i)
    exact ⟨‖Q‖ * N, fun x => (Q.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hN (p i x)) (norm_nonneg _))⟩
  choose N hN using hN
  let R := ∑ i, max (N i) 0
  refine ⟨hE,R,fun x => (pi_norm_le_iff_of_nonneg
    (Finset.sum_nonneg fun i _ => le_max_right (N i) 0)).mpr ?_⟩
  intro i
  exact (hN i x).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun k _ => le_max_right (N k) 0) (Finset.mem_univ i)))

private theorem occupiedRow_comp_continuous_bounded
    {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [ProperSpace Y]
    (F : Y → ℂ) (G : X → Y) (hF : Continuous F) (hG : Continuous G)
    (B : ℝ) (hB : ∀ x, ‖G x‖ ≤ B) :
    Continuous (F ∘ G) ∧ ∃ K : ℝ, ∀ x, ‖F (G x)‖ ≤ K := by
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : Y) B).exists_bound_of_continuousOn hF.continuousOn
  exact ⟨hF.comp hG, K, fun x => hK (G x) (mem_closedBall.mpr ((dist_zero_right _).trans_le (hB x)))⟩

private theorem occupiedDensity_comp_continuous_bounded
    {X : Type*} [TopologicalSpace X] {n m t d : ℕ}
    (A : GaussianOccurrenceFamily (Fin n) (m+m+t))
    (u : Finset (Fin (2*d))) (S : Finset (ForestPair (Fin n))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory m S.toList.length)
    (C : X → Matrix (Fin m) (Fin m) ℂ) (E : X → Fin t → GeneratorSpace d)
    (hC : Continuous C) (hE : Continuous E)
    (M R : ℝ) (hM : ∀ x, ‖C x‖ ≤ M) (hR : ∀ x, ‖E x‖ ≤ R) :
    let F x := referenceUV_markedDensity A id id (E x) (C x) u S H
    Continuous F ∧ ∃ B : ℝ, ∀ x, ‖F x‖ ≤ B := by
  intro F
  let Y := (Fin m → Fin m → ℂ) × (Fin t → GeneratorSpace d)
  let G (x : X) : Y := (C x,E x)
  let D (y : Y) := referenceUV_markedDensity A id id y.2 y.1 u S H
  change Continuous (D ∘ G) ∧ ∃ B : ℝ, ∀ x, ‖D (G x)‖ ≤ B
  exact occupiedRow_comp_continuous_bounded D G (occupiedDensity_continuous A u S hS H)
    (hC.prodMk hE) (max M R) (fun x => max_le_max (hM x) (hR x))

/-- At fixed period and depth a signed row is a bounded continuous test
of the full input positions, including the surviving fields. -/
theorem packet7C3OccupiedSignedRow_continuous_bounded
    {n m t : ℕ} {f : Fin n → ℕ}
    (P : GMT20Parameters) (s L : ℝ) (j : ℕ) (z : ℂ)
    (A : GaussianOccurrenceFamily (Fin n) (m+m+t))
    (e : Fin (m+m+t) ≃ JetKernelOneStepInputSlots f)
    (β : ∀ i, Fin (f i) → Bool × Bool) (u : Finset (Fin (2*irDim (2*s) L)))
    (S : Finset (ForestPair (Fin n))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory m S.toList.length) :
    Continuous (packet7C3OccupiedSignedRow P s L j z A e β u S H) ∧
      ∃ B : ℝ, ∀ x, ‖packet7C3OccupiedSignedRow P s L j z A e β u S H x‖ ≤ B := by
  let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  let b (i : Fin m) := e (Fin.castAdd t (Fin.castAdd m i))
  let w (i : Fin m) := e (Fin.castAdd t (Fin.natAdd m i))
  let v (i : Fin t) := e (Fin.natAdd (m+m) i)
  let p (x : X) (i : JetKernelOneStepInputSlots f) := x i.1 (.inl i.2)
  let χ i := (β (b i).1 (b i).2).1
  let ψ i := (β (w i).1 (w i).2).1
  let Y := (Fin m → ℝ × ℝ) × (Fin m → ℝ × ℝ)
  let Q (y : Y) := packet7C3OccupiedProbeMatrix P s L j z χ ψ y.1 y.2
  let positions (x : X) : Y := (fun i => p x (b i),fun k => p x (w k))
  let C := Q ∘ positions
  let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
  let E (x : X) (i : Fin t) := phiGen (shiftGen
    (packet7C3RetainedPositionProbe (2*s) L (s*L) a (β (v i).1 (v i).2) (p x (v i))))
  have hp (i : JetKernelOneStepInputSlots f) : Continuous (fun x : X => p x i) :=
    (continuous_apply (Sum.inl (β := Fin 0) i.2)).comp (continuous_apply i.1)
  have hpos : Continuous positions :=
    (continuous_pi fun i => hp (b i)).prodMk (continuous_pi fun i => hp (w i))
  obtain ⟨hProbe, M, hM⟩ : Continuous Q ∧ ∃ M : ℝ, ∀ y, ‖Q y‖ ≤ M :=
    occupiedProbeMatrix_continuous_bounded P s L j z χ ψ
  have hC : Continuous C := hProbe.comp hpos
  obtain ⟨hE,R,hR⟩ : Continuous E ∧ ∃ R : ℝ, ∀ x, ‖E x‖ ≤ R :=
    occupiedSlowVectors_continuous_bounded (2*s) L (s*L) a
      (fun i => β (v i).1 (v i).2) (fun i x => p x (v i)) (fun i => hp (v i))
  have hBC : ∀ x, ‖C x‖ ≤ M := fun x => hM (positions x)
  let F := packet7C3OccupiedSignedRow P s L j z A e β u S H
  have hDef : F = fun x => referenceUV_markedDensity A id id (E x) (C x) u S H := rfl
  change Continuous F ∧ ∃ B : ℝ, ∀ x, ‖F x‖ ≤ B
  rw [hDef]
  exact occupiedDensity_comp_continuous_bounded A u S hS H C E hC hE M R hBC hR

/-- Exact finite-period Haar pinning for a signed row at a neutral Fourier
support. This removes the area of a single common translation. -/
theorem packet7C3OccupiedSignedRow_integral_eq_pinned_of_neutral
    {n m t : ℕ} {f : Fin (n+1) → ℕ}
    (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s) (hL : 0 < L) [Fact (0 < s*L)]
    (j : ℕ) (z : ℂ) (A : GaussianOccurrenceFamily (Fin (n+1)) (m+m+t))
    (e : Fin (m+m+t) ≃ JetKernelOneStepInputSlots f)
    (β : ∀ i, Fin (f i) → Bool × Bool) (u : Finset (Fin (2*irDim (2*s) L)))
    (S : Finset (ForestPair (Fin (n+1)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory m S.toList.length) (root : Fin (n+1))
    (hf : ∀ i, Even (f i)) (μ : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation]
    (hNeutral : ∀ y, (∏ k ∈ u, packet7C3SlowTranslationWeight (2*s) L (s*L) y k) = 1) :
    let T := s*L
    let I := {i : Fin (n+1) // i ≠ root}
    let Z (a : I → ReferenceUVSquareTorus T) (i : Fin (n+1)) :=
      referenceUV_squareCellLift T (if hi : i ≠ root then a ⟨i, hi⟩ else 0)
    let M := ContinuousLinearMap.mul ℝ ℂ
    let F := packet7C3OccupiedSignedRow P s L j z A e β u S H
    (∫ᵛ x, F x ∂[M; referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (μ i))]) =
      (T : ℂ)^2 * ∫ᵛ x, (∫ a, F (fun i k => x i k + Z a i)
        ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus T)))) ∂[M; referenceUV_coefficientProduct μ] := by
  intro T I Z M F
  obtain ⟨hF,B,hB⟩ := packet7C3OccupiedSignedRow_continuous_bounded P s L j z A e β u S hS H
  exact packet7C3_occupiedRestoredPair_eq_area_mul_pinned_of_translation T (mul_pos hs hL) root
    hf μ F hF.measurable B hB
    (packet7C3OccupiedSignedRow_add_images P s L hs hL j z A e β u S H)
    (fun x y => packet7C3OccupiedSignedRow_translate_of_neutral P s L hs hL j z A e β u S H x y
      (hNeutral y))

end TiltedIsing.Impl.Reference
