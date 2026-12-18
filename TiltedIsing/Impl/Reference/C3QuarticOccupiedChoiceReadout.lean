-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedShellMass
public import TiltedIsing.Impl.Reference.C3QuarticOccupiedIntegrability
public import TiltedIsing.Impl.Reference.C3QuarticOccupiedBudget
import all TiltedIsing.Impl.Reference.C3WardVacuumIntegratedRows
import all TiltedIsing.Impl.Reference.C3AnnularPositiveSeries
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import Mathlib.Tactic

/-! # Bounds on a balanced choice in the signed ordinary shell readout -/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal Matrix.Norms.Elementwise

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

private theorem occupiedWedge_cast {d t u : ℕ} (h : t = u) (g : Fin t → GeneratorSpace d) :
    ExteriorAlgebra.ιMulti ℂ t g =
      ExteriorAlgebra.ιMulti ℂ u (fun i => g (Fin.cast h.symm i)) := by
  subst u
  rfl

/-- The integrated slow-field coefficient for one balanced choice is
bounded by its compatible-history count. The proof uses the original
fast and slow probes throughout the finite tree identity. -/
theorem packet7C3OccupiedChoiceReadout_integrable_and_enorm_le
    {r : ℕ} {f : Fin (r+1) → ℕ}
    (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s) (hL : 0 < L) [Fact (0 < s*L)]
    (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (K : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation]
    (u : Finset (Fin (2*irDim (2*s) L)))
    (S : Finset (Fin (Fintype.card (JetKernelOneStepInputSlots f))))
    (Γ η : ℝ)
    (hGram : P.sqrtDisc * (2 * (192*2/(Real.pi^2*P.sqrtDisc)/2^j)) ≤ Γ)
    (hEdge : ∀ w, ENNReal.ofReal P.sqrtDisc *
      (∫⁻ y, packet7C3WardVacuumEdgeMass P 2 (s*L) j z w y ∂volume) ≤ ENNReal.ofReal η) :
    let c := 2*s
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let σ := jetKernelOneStepInputEnum f
    let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let probe (x : X) k := packet7C3RetainedPositionProbe c L T a
      (β (σ.symm k).1 (σ.symm k).2) (x (σ.symm k).1 (.inl (σ.symm k).2))
    let C (x : X) := Matrix.of fun b w => ∑ l,
      probe x b (phiIdx l false) * packet7C3WardShellVacuumCovariance P c L j z l *
        probe x w (phiIdx l true)
    let role := firstTreeChoiceRole (fun k => (β (σ.symm k).1 (σ.symm k).2).2) S
    ∀ h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack,
      let m := firstTreeRoleCount role .fastBlack
      let t := firstTreeRoleCount role .external
      let e := firstTreeBalancedRoleEnum role h
      let F := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e
      let b₀ (i : Fin m) := e (Fin.castAdd t (Fin.castAdd m i))
      let w₀ (i : Fin m) := e (Fin.castAdd t (Fin.natAdd m i))
      let v₀ (i : Fin t) := e (Fin.natAdd (m+m) i)
      let E (x : X) (i : Fin t) := phiGen (shiftGen (probe x (v₀ i)))
      let B := ENNReal.ofReal ((u.card.factorial : ℝ) * (‖a⁻¹‖ * (T^2)⁻¹)^u.card) *
        (volume : Measure (ReferenceUVSquareTorus T)) Set.univ * ∏ i, (K i).variation Set.univ
      t = u.card →
      (referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (K i))).Integrable
        (fun x => gaussianMarkedTreeCoefficient F b₀ w₀ (E x) (C x) u) ∧
      ‖∫ᵛ x, gaussianMarkedTreeCoefficient F b₀ w₀ (E x) (C x) u
          ∂[ContinuousLinearMap.mul ℝ ℂ;
            referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (K i))]‖ₑ ≤
        B * ((∑ U ∈ wickSpanningTrees (V := Fin (r+1)),
          ((compatibleContractionHistories U.toList F.blackVertex F.whiteVertex).card : ℝ≥0∞)) *
          ENNReal.ofReal η^r * ENNReal.ofReal (Γ^(m-r))) := by
  classical
  intro c T a σ X probe C role h m t e F b₀ w₀ v₀ E B ht
  let b := σ.symm ∘ b₀
  let w := σ.symm ∘ w₀
  let v (i : Fin u.card) := σ.symm (v₀ (Fin.cast ht.symm i))
  let χ i := (β (b i).1 (b i).2).1
  let ψ i := (β (w i).1 (w i).2).1
  let α i := β (v i).1 (v i).2
  let μ i := referenceUV_restoreCoefficient T (K i)
  let U := referenceUV_coefficientProduct μ
  letI restoredFinite (i : Fin (r+1)) : IsFiniteMeasure (μ i).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (K i))
  letI productFinite : IsFiniteMeasure U.variation := referenceUV_coefficientProduct_finite μ
  obtain ⟨hC, R, hR⟩ : Measurable C ∧ ∃ R : ℝ, ∀ x, ‖C x‖ ≤ R :=
    wardVacuumProbeMatrix_regular P c L T j z a β
  have hProbe (i) : Continuous (fun x : X => probe x i) :=
    (retainedPositionProbe_continuous c L T a _).comp
      ((continuous_apply (Sum.inl (β := Fin 0) (σ.symm i).2)).comp (continuous_apply (σ.symm i).1))
  let Q := ((phiGen (m := irDim c L)).comp shiftGen).toContinuousLinearMap
  have hE : Measurable E := (continuous_pi fun i =>
    Q.continuous.comp (hProbe (v₀ i))).measurable
  have hProbeBound (i : Fin t) : ∃ A : ℝ, ∀ x, ‖probe x (v₀ i)‖ ≤ A := by
    let k := σ.symm (v₀ i)
    exact (retainedPositionProbe_norm_le c L T a (β k.1 k.2)).imp
      fun A hA x => hA (x k.1 (.inl k.2))
  choose M hM using hProbeBound
  have hEBound (x : X) : ‖E x‖ ≤ ∑ i, max (‖Q‖ * M i) 0 := by
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => le_max_right (‖Q‖ * M i) 0)).mpr
    intro i
    apply le_trans _ (Finset.single_le_sum (fun k _ => le_max_right (‖Q‖ * M k) 0) (Finset.mem_univ i))
    exact ((Q.le_opNorm (probe x (v₀ i))).trans
      (mul_le_mul_of_nonneg_left (hM i x) (norm_nonneg _))).trans (le_max_left _ _)
  have hsum := packet7C3_integral_markedTree_eq_sum_of_bounded
    F b₀ w₀ u C E hC hE (max R (∑ i, max (‖Q‖ * M i) 0))
    (fun x => max_le_max (hR x) (hEBound x)) U
  refine ⟨packet7C3_markedTree_integrable_of_bounded F b₀ w₀ u C E hC hE
    (max R (∑ i, max (‖Q‖ * M i) 0)) (fun x => max_le_max (hR x) (hEBound x)) U, ?_⟩
  dsimp only at hsum
  rw [hsum]
  have hb (i : Fin m) : (β (b i).1 (b i).2).2 = true := by
    have h := firstTreeBalancedRoleEnum_black role h i
    change firstTreeChoiceRole _ S (b₀ i) = .fastBlack at h
    unfold firstTreeChoiceRole at h
    split at h
    · change (if (β (b i).1 (b i).2).2 then _ else _) = _ at h
      cases hβ : (β (b i).1 (b i).2).2 <;> simp_all
    · contradiction
  have hw (i : Fin m) : (β (w i).1 (w i).2).2 = false := by
    have h := firstTreeBalancedRoleEnum_white role h i
    change firstTreeChoiceRole _ S (w₀ i) = .fastWhite at h
    unfold firstTreeChoiceRole at h
    split at h
    · change (if (β (w i).1 (w i).2).2 then _ else _) = _ at h
      cases hβ : (β (w i).1 (w i).2).2 <;> simp_all
    · contradiction
  have hMat (x : X) : (C x).submatrix b₀ w₀ =
      Matrix.of fun i k => ∑ l,
        packet7C3RetainedPositionProbe c L T a (χ i,true) (x (b i).1 (.inl (b i).2))
          (phiIdx l false) * packet7C3WardShellVacuumCovariance P c L j z l *
        packet7C3RetainedPositionProbe c L T a (ψ k,false) (x (w k).1 (.inl (w k).2))
          (phiIdx l true) := by
    ext i k
    simp only [Matrix.submatrix_apply, C, Matrix.of_apply, probe]
    rw [show β (σ.symm (b₀ i)).1 (σ.symm (b₀ i)).2 = (χ i,true) from Prod.ext rfl (hb i),
      show β (σ.symm (w₀ k)).1 (σ.symm (w₀ k)).2 = (ψ k,false) from Prod.ext rfl (hw k)]
    rfl
  have hExt (x : X) : ExteriorAlgebra.ιMulti ℂ t (E x) =
      ExteriorAlgebra.ιMulti ℂ u.card (fun i =>
        phiGen (shiftGen (packet7C3RetainedPositionProbe c L T a (α i) (x (v i).1 (.inl (v i).2))))) := by
    change _ = ExteriorAlgebra.ιMulti ℂ u.card (fun i => E x (Fin.cast ht.symm i))
    exact occupiedWedge_cast ht (E x)
  let I (D : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory m D.toList.length) :=
    ∫ᵛ x, (monomialBasis _).coord u
      (((F.wickSign * (contractionHistorySign H : ℂ)) *
        contractionCovarianceProduct ((C x).submatrix b₀ w₀) H *
        (∫ y in Set.Icc (fun _ : D => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix D F.blackVertex F.whiteVertex ((C x).submatrix b₀ w₀) y H).det)) •
        ExteriorAlgebra.ιMulti ℂ t (E x)) ∂[ContinuousLinearMap.mul ℝ ℂ; U]
  let Z := B * ENNReal.ofReal η^r * ENNReal.ofReal (Γ^(m-r))
  have hRow (D : Finset (ForestPair (Fin (r+1)))) (hD : D ∈ wickSpanningTrees)
      (H : ContractionHistory m D.toList.length)
      (hH : H ∈ compatibleContractionHistories D.toList F.blackVertex F.whiteVertex) :
      ‖I D H‖ₑ ≤ Z := by
    obtain ⟨ε,hε⟩ := F.wickSign_is_unit_sign
    let sign : ℝ := ((ε : ℤ) : ℝ) * (((contractionHistorySign H : ℤˣ) : ℤ) : ℝ)
    have hsign : (sign : ℂ) = F.wickSign * (contractionHistorySign H : ℂ) := by
      rw [hε]
      simp only [sign, Complex.ofReal_mul, Complex.ofReal_intCast]
    have hnSign : ‖(sign : ℂ)‖ = 1 := by
      rw [hsign, hε, norm_mul, firstTree_unitSign_norm, firstTree_unitSign_norm, one_mul]
    let W (x : X) := (∫ y in Set.Icc (fun _ : D => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix D F.blackVertex F.whiteVertex ((C x).submatrix b₀ w₀) y H).det) *
      contractionCovarianceProduct ((C x).submatrix b₀ w₀) H *
      (monomialBasis _).coord u (ExteriorAlgebra.ιMulti ℂ t (E x))
    have hI : I D H = sign • ∫ᵛ x, W x ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
      rw [← VectorMeasure.integral_fun_smul]
      dsimp only [I]
      apply congrArg (fun g : X → ℂ => ∫ᵛ x, g x ∂[ContinuousLinearMap.mul ℝ ℂ; U])
      funext x
      simp only [W, map_smul, smul_eq_mul, Complex.real_smul, hsign]
      ac_rfl
    rw [hI, Complex.real_smul, enorm_mul, ← ofReal_norm (sign : ℂ), hnSign, ENNReal.ofReal_one, one_mul]
    unfold W
    simp_rw [hMat, hExt]
    have hDisc := P.sqrtDisc_pos
    have hΓ : 0 ≤ Γ := (show 0 ≤ P.sqrtDisc * (2 * (192*2/(Real.pi^2*P.sqrtDisc)/2^j)) by
      positivity).trans hGram
    have hBound := packet7C3OccupiedRetainedHistory_integral_le_of_shellMass
      P s L hs hL j z hz 0 D hD b w χ ψ ⟨H,hH⟩ K u v α Γ η hGram hEdge
    unfold Z
    rw [ENNReal.ofReal_pow hΓ]
    exact hBound.trans_eq (mul_right_comm B _ _)
  change ‖∑ D ∈ wickSpanningTrees (V := Fin (r+1)),
    ∑ H ∈ compatibleContractionHistories D.toList F.blackVertex F.whiteVertex, I D H‖ₑ ≤ _
  calc
    _ ≤ ∑ D ∈ wickSpanningTrees (V := Fin (r+1)),
        ∑ H ∈ compatibleContractionHistories D.toList F.blackVertex F.whiteVertex, ‖I D H‖ₑ :=
      (enorm_sum_le _ _).trans (Finset.sum_le_sum fun D _ => enorm_sum_le _ _)
    _ ≤ ∑ D ∈ wickSpanningTrees (V := Fin (r+1)),
        ∑ _H ∈ compatibleContractionHistories D.toList F.blackVertex F.whiteVertex, Z :=
      Finset.sum_le_sum fun D hD => Finset.sum_le_sum fun H hH => hRow D hD H hH
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Z]
      rw [mul_assoc, mul_left_comm]
      simp only [mul_assoc]

end TiltedIsing.Impl.Reference
