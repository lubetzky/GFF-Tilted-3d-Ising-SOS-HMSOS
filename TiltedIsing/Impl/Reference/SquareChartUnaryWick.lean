-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SquareChartUnaryPlacement
import all TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledHistories
import TiltedIsing.Impl.RG.FirstTreesActualChoices
import Mathlib.Tactic

/-! # The signed native unary determinant on one retained subset -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

private noncomputable def unarySlotEquiv {q n : ℕ} :
    (Fin q ⊕ Fin q) ⊕ Fin n ≃ Fin (q+q+n) :=
  (finSumFinEquiv.sumCongr (Equiv.refl (Fin n))).trans finSumFinEquiv

private theorem unary_wedge_cast {f k : ℕ} {G : Type*} [AddCommGroup G] [Module ℂ G]
    (h : k = f) (u : Fin f → G) :
    ExteriorAlgebra.ιMulti ℂ f u = ExteriorAlgebra.ιMulti ℂ k (u ∘ finCongr h) := by
  subst f
  rfl

/-- A balanced unary subset has precisely one signed covariance determinant.
The retained wedge uses the same enumeration as the outgoing row, including
its derivatives. The sign is independent of the positions and input measure. -/
theorem nativeSquareUnarySubset_eq_det
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    {f q n : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (K : Finset (Fin f)) (e : (Fin q ⊕ Fin q) ⊕ Fin n ≃ Fin f)
    (hb : ∀ i, e (.inl (.inl i)) ∉ K ∧ (β (e (.inl (.inl i)))).2 = true)
    (hw : ∀ i, e (.inl (.inr i)) ∉ K ∧ (β (e (.inl (.inr i)))).2 = false)
    (hk : ∀ i, e (.inr i) ∈ K) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let B (i : Fin q) := e (.inl (.inl i))
    let W (i : Fin q) := e (.inl (.inr i))
    let keep (i : Fin n) := e (.inr i)
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    ∃ ε : ℂ, ‖ε‖ = 1 ∧ ∀ x : Fin f → ℝ × ℝ,
      let V i := nativeOrdinaryOccurrenceJet c L T a (β i) ((dirs i).map E) (x i)
      let F i := nativeOrdinaryFastJet c L T a (β i) ((dirs i).map E) (x i)
      let M := nativeOrdinaryLabelledPlacementCovariance D g j L
        (fun i => (β (B i)).1) (fun i => (β (W i)).1)
        (x ∘ B) (x ∘ W) (dirs ∘ B) (dirs ∘ W)
      gaussianCovarianceJointCumulant (Matrix.diagonal (nativeReceivingCovariance D g L j))
        (fun _ : Fin 1 => ExteriorAlgebra.ιMulti ℂ f
          (fun i => if i ∈ K then (0, phiGen (V i)) else (F i, 0))) =
        (ε * M.det) • ExteriorAlgebra.ιMulti ℂ n (fun i => phiGen (V (keep i))) := by
  classical
  intro c T a B W keep E
  let e' : Fin (q+q+n) ≃ Fin f := unarySlotEquiv.symm.trans e
  have h : q+q+n = f := by simpa using Fintype.card_congr e'
  let σ : Equiv.Perm (Fin (q+q+n)) := (finCongr h).trans e'.symm
  let ε : ℂ := (σ.sign : ℂ) * pairNormalization q
  refine ⟨ε, ?_, ?_⟩
  · have hsgn (s : ℤˣ) : ‖(s : ℂ)‖ = 1 := by
      rcases Int.isUnit_iff.mp s.isUnit with hs | hs <;> simp [hs]
    rw [show ‖ε‖ = ‖(σ.sign : ℂ)‖ * ‖pairNormalization q‖ by exact norm_mul _ _, hsgn]
    simp [pairNormalization]
  intro x V F M
  let G := GeneratorSpace (irDim c L)
  let v (i : Fin f) : G × G := if i ∈ K then (0, phiGen (V i)) else (F i, 0)
  let X i := phiGen (V (keep i))
  let U (i : Fin q) (l : Fin (irDim c L)) :=
    nativeOrdinaryOccurrenceJet c L T a ((β (B i)).1,true) ((dirs (B i)).map E)
      (x (B i)) (phiIdx l false)
  let Z (i : Fin q) (l : Fin (irDim c L)) :=
    nativeOrdinaryOccurrenceJet c L T a ((β (W i)).1,false) ((dirs (W i)).map E)
      (x (W i)) (phiIdx l true)
  let A := (firstStepGaussianLinearGeneratorMap U Z).prodMap
    (LinearMap.id : G →ₗ[ℂ] G)
  let w := gaussianPhysicalSourceVectors (m := q) id id X
  have hVec : v ∘ e' = A ∘ w := by
    funext i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) k
      · simp only [Function.comp_apply, w, gaussianPhysicalSourceVectors, Fin.append_left,
          id_eq, e', Equiv.trans_apply, unarySlotEquiv, Equiv.symm_trans,
          finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
          Sum.map_inl]
        change v (B l) = A (blackVector l, 0)
        have hl : B l ∉ K ∧ (β (B l)).2 = true := hb l
        simp [v, F, A, U, hl.1, nativeOrdinaryFastJet_black _ _ _ _ _ _ _ hl.2,
          firstStepGaussianLinearGeneratorMap_black]
      · simp only [Function.comp_apply, w, gaussianPhysicalSourceVectors, Fin.append_left,
          Fin.append_right, id_eq, e', Equiv.trans_apply, unarySlotEquiv, Equiv.symm_trans,
          finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
          Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl]
        change v (W l) = A (whiteVector l, 0)
        have hl : W l ∉ K ∧ (β (W l)).2 = false := hw l
        simp [v, F, A, Z, hl.1, nativeOrdinaryFastJet_white _ _ _ _ _ _ _ hl.2,
          firstStepGaussianLinearGeneratorMap_white]
    · simp only [Function.comp_apply, w, gaussianPhysicalSourceVectors, Fin.append_right,
        e', Equiv.trans_apply, unarySlotEquiv, Equiv.symm_trans,
        finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.refl_symm, Equiv.refl_apply]
      change v (keep k) = A (0, X k)
      have hl : keep k ∈ K := hk k
      simp [v, A, X, hl]
  have hperm : v ∘ finCongr h = (A ∘ w) ∘ σ := by
    rw [← hVec]
    funext k
    simp [σ]
  have hWord :
      ExteriorAlgebra.ιMulti ℂ f v =
        (σ.sign : ℂ) • ExteriorAlgebra.map A (ExteriorAlgebra.ιMulti ℂ (q+q+n) w) := by
    rw [unary_wedge_cast h v, hperm, (ExteriorAlgebra.ιMulti ℂ (q+q+n) (M := G × G)).map_perm,
      ExteriorAlgebra.map_apply_ιMulti]
    simp only [Units.smul_def, Int.cast_smul_eq_zsmul]
  change gaussianCovarianceJointCumulant _ (fun _ : Fin 1 => ExteriorAlgebra.ιMulti ℂ f v) = _
  rw [hWord, gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton,
    externalCovarianceFunctional_doubled]
  rw [map_smul, referenceUV_externalCovarianceFunctional_linear]
  have hM : (Matrix.of fun i k => ∑ l, ∑ l', U i l *
      Matrix.diagonal (nativeReceivingCovariance D g L j) l l' * Z k l') = M := by
    ext i k
    simp [M, nativeOrdinaryLabelledPlacementCovariance, c, T, a, B, W, E, U, Z,
      Matrix.diagonal_apply, mul_ite, ite_mul]
  rw [hM]
  have he : ExteriorAlgebra.ιMulti ℂ (q+q+n) w = gaussianExternalWord id id X := by
    simp only [w, gaussianPhysicalSourceVectors, gaussianExternalWord, gaussianColourWord,
      ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.ιMulti_mul_ιMulti]
    congr 1
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simp only [Fin.append_left, Function.comp_apply, id_eq]
        rfl
      · simp only [Fin.append_left, Fin.append_right, Function.comp_apply, id_eq]
        rfl
    · simp
  rw [he, externalCovarianceFunctional_word, gaussianCovarianceFunctional_colourWord,
    Matrix.submatrix_id_id, smul_smul]
  simp only [ε, mul_assoc, X]

/-- The unbalanced unary subsets contribute zero before projection,
at the same native covariance and with the same retained probes. -/
theorem nativeSquareUnarySubset_eq_zero_of_unbalanced
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    {f : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (K : Finset (Fin f)) (x : Fin f → ℝ × ℝ)
    (hb : firstTreeRoleCount (firstTreeChoiceRole (fun i => (β i).2) Kᶜ) .fastWhite ≠
      firstTreeRoleCount (firstTreeChoiceRole (fun i => (β i).2) Kᶜ) .fastBlack) :
    let c := packet7InitialRadius D
    let T := c/2 * L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let V i := nativeOrdinaryOccurrenceJet c L T a (β i) ((dirs i).map E) (x i)
    let F i := nativeOrdinaryFastJet c L T a (β i) ((dirs i).map E) (x i)
    gaussianCovarianceJointCumulant (Matrix.diagonal (nativeReceivingCovariance D g L j))
      (fun _ : Fin 1 => ExteriorAlgebra.ιMulti ℂ f
        (fun i => if i ∈ K then (0, phiGen (V i)) else (F i, 0))) = 0 := by
  classical
  intro c T a E V F
  let role := firstTreeChoiceRole (fun i => (β i).2) Kᶜ
  let G := GeneratorSpace (irDim c L)
  let U (i : Fin f) (l : Fin (irDim c L)) :=
    nativeOrdinaryOccurrenceJet c L T a ((β i).1,true) ((dirs i).map E) (x i) (phiIdx l false)
  let Z (i : Fin f) (l : Fin (irDim c L)) :=
    nativeOrdinaryOccurrenceJet c L T a ((β i).1,false) ((dirs i).map E) (x i) (phiIdx l true)
  let A := (firstStepGaussianLinearGeneratorMap U Z).prodMap (LinearMap.id : G →ₗ[ℂ] G)
  let e i := phiGen (V i)
  let slots : GaussianOccurrenceFamily (Fin 1) f :=
    ⟨fun _ => List.finRange f, fun _ => 0, fun _ _ _ => Subsingleton.elim .., by simp⟩
  have he (i : Fin f) : A (firstTreeRoleVectors role id id e i) =
      if i ∈ K then (0, phiGen (V i)) else (F i, 0) := by
    by_cases hi : i ∈ K
    · simp [A, e, role, firstTreeChoiceRole, firstTreeRoleVectors, hi]
    · cases hc : (β i).2
      · simp [A, Z, F, role, firstTreeChoiceRole, firstTreeRoleVectors, hi, hc,
          nativeOrdinaryFastJet_white _ _ _ _ _ _ _ hc, firstStepGaussianLinearGeneratorMap_white]
      · simp [A, U, F, role, firstTreeChoiceRole, firstTreeRoleVectors, hi, hc,
          nativeOrdinaryFastJet_black _ _ _ _ _ _ _ hc, firstStepGaussianLinearGeneratorMap_black]
  have hInsertion (i : Fin 1) : ExteriorAlgebra.map A
      (slots.insertion (firstTreeRoleVectors role id id e) i) =
      ExteriorAlgebra.ιMulti ℂ f (fun i => if i ∈ K then (0, phiGen (V i)) else (F i, 0)) := by
    rw [GaussianOccurrenceFamily.insertion_map_linear, ExteriorAlgebra.ιMulti_apply]
    simp only [slots, GaussianOccurrenceFamily.insertion, ← List.ofFn_id, List.map_ofFn,
      Function.comp_apply, Function.comp_id, he]
  rw [← funext hInsertion]
  rw [referenceUV_covarianceCumulant_linear]
  exact firstTreeUnbalancedChoice_cumulant _ slots role id id e (Ne.symm hb)

end TiltedIsing.Impl.Reference.Packet7R1
