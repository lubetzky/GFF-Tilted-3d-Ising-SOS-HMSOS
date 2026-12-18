-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardVacuumTreeIntegral
public import TiltedIsing.Impl.Reference.C3WardVacuumArity
import all TiltedIsing.Impl.RG.JetKernelPropagatorMarksWickIntegratedHistory
import all TiltedIsing.Impl.Reference.C3AnnularPositiveSeries
import TiltedIsing.Impl.Reference.C3WardVacuumAritySum
import Mathlib.Tactic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Finite integration of the signed scalar BBF rows -/

public section

open MeasureTheory Metric
open scoped Matrix.Norms.Elementwise

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

private theorem wardVacuumResidualIntegral_continuous
    {V : Type*} [Fintype V] [LinearOrder V] {m : ℕ}
    (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (b w : Fin m → V) (H : ContractionHistory m S.toList.length) :
    Continuous (fun D : Matrix (Fin m) (Fin m) ℂ =>
      ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S b w D t H).det) := by
  change Continuous (fun D : Fin m → Fin m → ℂ =>
    ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S b w D t H).det)
  exact continuous_parametric_integral_of_continuous
    (wickResidual_continuous hS b w H _ _ continuous_fst continuous_snd).matrix_det isCompact_Icc

private theorem wardVacuumContractionProduct_continuous
    {m k : ℕ} (H : ContractionHistory m k) :
    Continuous (fun D : Matrix (Fin m) (Fin m) ℂ => contractionCovarianceProduct D H) := by
  simp only [jetKernelOneStep_history_covariance_prod]
  exact continuous_finsetProd _ (fun i _ =>
    (continuous_apply (jetKernelOneStepHistoryWhiteEmbedding H i)).comp
      (continuous_apply (jetKernelOneStepHistoryBlackEmbedding H i)))

private theorem wardVacuumProbeMatrix_regular
    {n : ℕ} {f : Fin n → ℕ} (P : GMT20Parameters) (c L T : ℝ) (j : ℕ) (z a : ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool) :
    let σ := jetKernelOneStepInputEnum f
    let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let probe (x : X) k := packet7C3RetainedPositionProbe c L T a
      (β (σ.symm k).1 (σ.symm k).2) (x (σ.symm k).1 (.inl (σ.symm k).2))
    let C (x : X) := Matrix.of fun b w => ∑ k,
      probe x b (phiIdx k false) * packet7C3WardShellVacuumCovariance P c L j z k *
        probe x w (phiIdx k true)
    Measurable C ∧ ∃ B : ℝ, ∀ x, ‖C x‖ ≤ B := by
  classical
  intro σ X probe C
  have hprobe (i) (k : Fin (4 * irDim c L)) : Continuous (fun x : X => probe x i k) := by
    exact (continuous_apply k).comp ((retainedPositionProbe_continuous c L T a _).comp
      ((continuous_apply (Sum.inl (β := Fin 0) (σ.symm i).2)).comp (continuous_apply (σ.symm i).1)))
  have hC : Continuous C := by
    apply continuous_matrix
    intro i k
    change Continuous (fun x : X => ∑ v, probe x i (phiIdx v false) *
      packet7C3WardShellVacuumCovariance P c L j z v * probe x k (phiIdx v true))
    exact continuous_finsetSum _ fun v _ =>
      ((hprobe i (phiIdx v false)).mul continuous_const).mul (hprobe k (phiIdx v true))
  have hEach (i : Fin (Fintype.card (JetKernelOneStepInputSlots f))) :
      ∃ B : ℝ, ∀ x : X, ‖probe x i‖ ≤ B := by
    exact (retainedPositionProbe_norm_le c L T a (β (σ.symm i).1 (σ.symm i).2)).imp
      fun B hB x => hB (x (σ.symm i).1 (.inl (σ.symm i).2))
  choose A hA using hEach
  let R := ∑ i, max (A i) 0
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => le_max_right _ _
  have hRead (x : X) (i) (k : Fin (4 * irDim c L)) : ‖probe x i k‖ ≤ R :=
    (norm_le_pi_norm _ _).trans ((hA i x).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (fun u _ => le_max_right (A u) 0) (Finset.mem_univ i))))
  let B := ∑ k, R * ‖packet7C3WardShellVacuumCovariance P c L j z k‖ * R
  refine ⟨hC.measurable, B, fun x => (Matrix.norm_le_iff (show 0 ≤ B by positivity)).mpr ?_⟩
  intro b w
  change ‖∑ k, probe x b (phiIdx k false) * packet7C3WardShellVacuumCovariance P c L j z k *
    probe x w (phiIdx k true)‖ ≤ ∑ k, R * ‖packet7C3WardShellVacuumCovariance P c L j z k‖ * R
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hRead x b _) (norm_nonneg _))
    (hRead x w _) (norm_nonneg _) (mul_nonneg hR (norm_nonneg _))

/-- The signed marked-tree coefficient can be integrated row by row against
a finite complex measure if the covariance entries are measurable and
uniformly bounded. The external coefficient and both fermionic signs stay
inside each integrated row. -/
theorem packet7C3WardVacuum_integral_markedTree_eq_sum_of_bounded
    {X V : Type*} [MeasurableSpace X] [Fintype V] [LinearOrder V]
    {m q t : ℕ} (a : GaussianOccurrenceFamily V (q + q + t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace 0)
    (C : X → Matrix (Fin m) (Fin m) ℂ) (hC : Measurable C)
    (B : ℝ) (hCBound : ∀ x, ‖C x‖ ≤ B)
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] :
    let row (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length) (x : X) :=
      (monomialBasis 0).coord ∅
        (((a.wickSign * (contractionHistorySign H : ℂ)) *
          contractionCovarianceProduct ((C x).submatrix b w) H *
          (∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix S a.blackVertex a.whiteVertex ((C x).submatrix b w) s H).det)) •
          ExteriorAlgebra.ιMulti ℂ t e)
    (∫ᵛ x, gaussianMarkedTreeCoefficient a b w e (C x) ∅
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      ∑ S ∈ wickSpanningTrees (V := V),
        ∑ H ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
          ∫ᵛ x, row S H x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  intro row
  have hRow (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
      (H : ContractionHistory q S.toList.length) : μ.Integrable (row S H) := by
    let κ : ℂ := (monomialBasis 0).coord ∅ (ExteriorAlgebra.ιMulti ℂ t e)
    let F (D : Matrix (Fin m) (Fin m) ℂ) :=
      ((a.wickSign * (contractionHistorySign H : ℂ)) *
        contractionCovarianceProduct (D.submatrix b w) H *
        (∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S a.blackVertex a.whiteVertex (D.submatrix b w) s H).det)) * κ
    have hSub : Continuous (fun D : Matrix (Fin m) (Fin m) ℂ => D.submatrix b w) :=
      continuous_matrix fun i j => (continuous_apply (w j)).comp (continuous_apply (b i))
    have hF : Continuous F := ((continuous_const.mul
      ((wardVacuumContractionProduct_continuous H).comp hSub)).mul
      ((wardVacuumResidualIntegral_continuous S hS a.blackVertex a.whiteVertex H).comp hSub)).mul
      continuous_const
    have hCompact : IsCompact (closedBall (0 : Fin m → Fin m → ℂ) B) := isCompact_closedBall _ _
    obtain ⟨M, hM⟩ := hCompact.exists_bound_of_continuousOn
      (show ContinuousOn (fun D : Fin m → Fin m → ℂ => F D) _ from hF.continuousOn)
    have he : row S H = F ∘ C := by
      funext x
      simp only [row, F, Function.comp_apply, κ, map_smul, smul_eq_mul]
    rw [he]
    refine Integrable.of_bound (hF.measurable.comp hC).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x => hM (C x) ?_)
    change (fun i j => C x i j) ∈ closedBall (0 : Fin m → Fin m → ℂ) B
    exact mem_closedBall.mpr ((dist_zero_right _).trans_le (hCBound x))
  simp only [gaussianMarkedTreeCoefficient]
  rw [VectorMeasure.integral_finsetSum _ (fun S hS =>
    VectorMeasure.Integrable.fun_finsetSum _ (fun H _ => hRow S hS H))]
  exact Finset.sum_congr rfl fun S hS =>
    VectorMeasure.integral_finsetSum _ (fun H _ => hRow S hS H)

/-- At one occupied ordinary shell the scalar cumulant is the sum of
the signed radius-two history integrals of its restored input measures.
The determinant factor transports once for every contracted pair. -/
theorem packet7C3WardVacuumCumulant_eq_sum_restoredHistories
    {n : ℕ} [Nonempty (Fin n)] (P : GMT20Parameters)
    (s L : ℝ) (hs : 0 < s) (hL : 0 < L) [Fact (0 < s*L)]
    (j : ℕ) (z : ℂ) (f : Fin n → ℕ) (β : ∀ i, Fin (f i) → Bool × Bool)
    (hf : ∀ i, Even (f i))
    (K : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation] :
    let c := 2*s
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let μ i := referenceUV_restoreCoefficient T (K i)
    let V (i : Fin n) := ∑ u : Finset (Fin (4*irDim c L)),
      (∫ᵛ x, (basis _).coord u (ExteriorAlgebra.ιMulti ℂ (f i)
        (fun k => packet7C3RetainedPositionProbe c L T a (β i k) (x (.inl k))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ i]) • basis _ u
    let D := Matrix.diagonal (packet7C3WardShellVacuumCovariance P c L j z)
    let σ := jetKernelOneStepInputEnum f
    let role := referenceUV_torusPlacedRole β (fun _ _ => none (α := Fin 0))
    ExteriorAlgebra.algebraMapInv
        (gaussianCovarianceJointCumulant D (fun i => splitAlg (substitute (V i)))) =
      if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
        let m := firstTreeRoleCount role .fastBlack
        let t := firstTreeRoleCount role .external
        let e := firstTreeBalancedRoleEnum role h
        let F := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
        let b (i : Fin m) := σ.symm (e (Fin.castAdd t (Fin.castAdd m i)))
        let w (i : Fin m) := σ.symm (e (Fin.castAdd t (Fin.natAdd m i)))
        let χ i := (β (b i).1 (b i).2).1
        let ψ i := (β (w i).1 (w i).2).1
        ∑ S : ↥(wickSpanningTrees (V := Fin n)),
          ∑ H : JetKernelOneStepCompatibleHistories S.val.toList F.blackVertex F.whiteVertex,
            (F.wickSign * (contractionHistorySign H.val : ℂ)) *
              ((-(P.sqrtDisc : ℂ))^m *
                packet7C3WardVacuumHistoryIntegral P 2 T j z S.val b w χ ψ H K)
      else 0 := by
  classical
  intro c T a μ V D σ role
  rw [packet7C3WardVacuumCumulant_eq_integral_markedTree P c L T j z a f β hf K]
  by_cases h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
  · have h' : firstTreeRoleCount (referenceUV_torusPlacedRole β (fun _ _ => none (α := Fin 0))) .fastWhite =
        firstTreeRoleCount (referenceUV_torusPlacedRole β (fun _ _ => none (α := Fin 0))) .fastBlack := h
    simp only [dite_eq_left h, dite_eq_left h']
    let m := firstTreeRoleCount role .fastBlack
    let t := firstTreeRoleCount role .external
    let e := firstTreeBalancedRoleEnum role h
    let F := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
    let b₀ (i : Fin m) := e (Fin.castAdd t (Fin.castAdd m i))
    let w₀ (i : Fin m) := e (Fin.castAdd t (Fin.natAdd m i))
    let b := σ.symm ∘ b₀
    let w := σ.symm ∘ w₀
    let χ i := (β (b i).1 (b i).2).1
    let ψ i := (β (w i).1 (w i).2).1
    let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let probe (x : X) k := packet7C3RetainedPositionProbe c L T a
      (β (σ.symm k).1 (σ.symm k).2) (x (σ.symm k).1 (.inl (σ.symm k).2))
    let C (x : X) := Matrix.of fun b w => ∑ k,
      probe x b (phiIdx k false) * packet7C3WardShellVacuumCovariance P c L j z k *
        probe x w (phiIdx k true)
    let U := referenceUV_coefficientProduct μ
    letI restoredFinite (i : Fin n) : IsFiniteMeasure (μ i).variation :=
      isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (K i))
    letI productFinite : IsFiniteMeasure U.variation := referenceUV_coefficientProduct_finite μ
    obtain ⟨hC, B, hB⟩ : Measurable C ∧ ∃ B : ℝ, ∀ x, ‖C x‖ ≤ B :=
      wardVacuumProbeMatrix_regular P c L T j z a β
    have hb (i : Fin m) : (β (b i).1 (b i).2).2 = true := by
      have hb := firstTreeBalancedRoleEnum_black role h i
      change (if (β (b i).1 (b i).2).2 then FirstTreeFieldRole.fastBlack else .fastWhite) =
        .fastBlack at hb
      cases hβ : (β (b i).1 (b i).2).2 <;> simp_all
    have hw (i : Fin m) : (β (w i).1 (w i).2).2 = false := by
      have hw := firstTreeBalancedRoleEnum_white role h i
      change (if (β (w i).1 (w i).2).2 then FirstTreeFieldRole.fastBlack else .fastWhite) =
        .fastWhite at hw
      cases hβ : (β (w i).1 (w i).2).2 <;> simp_all
    have ht : t = 0 := by
      letI noExternal : IsEmpty {k // role k = .external} := ⟨fun k => by
        have hk := k.property
        change (if (β (σ.symm k.val).1 (σ.symm k.val).2).2
          then FirstTreeFieldRole.fastBlack else .fastWhite) = .external at hk
        split at hk <;> contradiction⟩
      exact Fintype.card_eq_zero
    have hUnit : (monomialBasis 0).coord ∅ 1 = 1 := by
      rw [← monomialBasis_empty 0]
      simp
    have hExterior : (monomialBasis 0).coord ∅
        (ExteriorAlgebra.ιMulti ℂ (firstTreeRoleCount role .external)
          (fun _ => (0 : GeneratorSpace 0))) = 1 := by
      rw [show firstTreeRoleCount role .external = 0 from ht, ExteriorAlgebra.ιMulti_zero_apply, hUnit]
    have hsum := packet7C3WardVacuum_integral_markedTree_eq_sum_of_bounded
      F b₀ w₀ (fun _ => 0) C hC B hB U
    dsimp only at hsum
    rw [hsum, ← Finset.sum_coe_sort]
    apply Fintype.sum_congr
    intro S
    rw [← Finset.sum_coe_sort]
    apply Fintype.sum_congr
    intro H
    have hMat (x : X) : (C x).submatrix b₀ w₀ =
        Matrix.of fun i k => ∑ l,
          packet7C3RetainedPositionProbe c L T a (χ i,true) (x (b i).1 (.inl (b i).2))
            (phiIdx l false) *
          packet7C3WardShellVacuumCovariance P c L j z l *
          packet7C3RetainedPositionProbe c L T a (ψ k,false) (x (w k).1 (.inl (w k).2))
            (phiIdx l true) := by
      ext i k
      simp only [Matrix.submatrix_apply, C, Matrix.of_apply, probe]
      rw [show β (σ.symm (b₀ i)).1 (σ.symm (b₀ i)).2 = (χ i,true) from Prod.ext rfl (hb i),
        show β (σ.symm (w₀ k)).1 (σ.symm (w₀ k)).2 = (ψ k,false) from Prod.ext rfl (hw k)]
      rfl
    obtain ⟨ε, hε⟩ := F.wickSign_is_unit_sign
    let u : ℝ := ((ε : ℤ) : ℝ) * (((contractionHistorySign H.val : ℤˣ) : ℤ) : ℝ)
    have hu : (u : ℂ) = F.wickSign * (contractionHistorySign H.val : ℂ) := by
      rw [hε]
      simp only [u, Complex.ofReal_mul, Complex.ofReal_intCast]
    simp only [map_smul, hExterior, smul_eq_mul, mul_one]
    rw [← hu, show (fun x => (u : ℂ) * contractionCovarianceProduct ((C x).submatrix b₀ w₀) H.val *
          (∫ t in Set.Icc (fun _ : S.val => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix S.val F.blackVertex F.whiteVertex
              ((C x).submatrix b₀ w₀) t H.val).det)) =
        fun x => u • ((∫ t in Set.Icc (fun _ : S.val => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S.val F.blackVertex F.whiteVertex
            ((C x).submatrix b₀ w₀) t H.val).det) *
          contractionCovarianceProduct ((C x).submatrix b₀ w₀) H.val) by
      funext x
      rw [Complex.real_smul]
      ac_rfl]
    rw [VectorMeasure.integral_fun_smul, Complex.real_smul]
    simp_rw [hMat]
    exact congrArg (fun x : ℂ => (u : ℂ) * x)
      (packet7C3WardVacuumHistoryIntegral_eq_of_retainedProbes P s L hs hL j z
        S.val b w χ ψ H K)
  · have h' : ¬firstTreeRoleCount (referenceUV_torusPlacedRole β (fun _ _ => none (α := Fin 0))) .fastWhite =
        firstTreeRoleCount (referenceUV_torusPlacedRole β (fun _ _ => none (α := Fin 0))) .fastBlack := h
    simp only [dite_eq_right h, dite_eq_right h', VectorMeasure.integral_zero]

end TiltedIsing.Impl.Reference
