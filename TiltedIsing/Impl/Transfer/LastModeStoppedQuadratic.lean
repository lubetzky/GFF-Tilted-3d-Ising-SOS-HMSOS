-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeSourceFormulaBase
public import TiltedIsing.Impl.RG.FirstTreesOutputRestriction
public import TiltedIsing.Impl.Transfer.WitnessMovingFirstIntegration
import TiltedIsing.Impl.RG.DiracParityBerezinChange
import TiltedIsing.Impl.Grassmann.Relabel
import TiltedIsing.Impl.RG.MovingFirstIntegrationGaussianReorganization

/-! # Quadratic form and Jacobian in the zero-source stopping coordinates -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG Grassmann

private theorem lastMode_diagonalForm {n : ℕ} (d : Fin n → ℂ) :
    bilinearForm n (Matrix.diagonal d) = ∑ i, d i • pair i i := by
  classical
  simp [bilinearForm, Matrix.diagonal_apply, ite_smul]

private theorem lastMode_map_diagonal {n : ℕ}
    (e : GeneratorSpace n ≃ₗ[ℂ] GeneratorSpace n) (perm : Equiv.Perm (Fin n))
    (a b : ℂ) (he : ∀ i, e (blackVector i) = a • blackVector (perm i) ∧
      e (whiteVector i) = b • whiteVector (perm i)) (d : Fin n → ℂ) :
    ExteriorAlgebra.map e.toLinearMap (bilinearForm n (Matrix.diagonal d)) =
      bilinearForm n (Matrix.diagonal fun i => (a * b) * d (perm.symm i)) := by
  rw [lastMode_diagonalForm, lastMode_diagonalForm, map_sum]
  rw [← Equiv.sum_comp perm (fun i => ((a * b) * d (perm.symm i)) • pair i i)]
  apply Finset.sum_congr rfl
  intro i _
  have hb : e.toLinearMap (blackVector i) = a • blackVector (perm i) := (he i).1
  have hw : e.toLinearMap (whiteVector i) = b • whiteVector (perm i) := (he i).2
  change ExteriorAlgebra.map e.toLinearMap
    (d i • (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i))) = _
  simp only [map_smul, map_mul, ExteriorAlgebra.map_apply_ι, hb, hw,
    smul_mul_smul, smul_smul, Equiv.symm_apply_apply]
  rw [mul_comm (d i)]
  rfl

/-- A common mode permutation and two colour scalings transform the diagonal
quadratic exponential by the product of the two field multipliers. -/
theorem lastMode_map_diagonalExp {n : ℕ}
    (e : GeneratorSpace n ≃ₗ[ℂ] GeneratorSpace n) (perm : Equiv.Perm (Fin n))
    (a b : ℂ) (he : ∀ i, e (blackVector i) = a • blackVector (perm i) ∧
      e (whiteVector i) = b • whiteVector (perm i)) (d : Fin n → ℂ) :
    ExteriorAlgebra.map e.toLinearMap (bilinearExp n (Matrix.diagonal d)) =
      bilinearExp n (Matrix.diagonal fun i => (a * b) * d (perm.symm i)) := by
  simp only [bilinearExp, finiteExp, map_sum, map_smul, map_pow,
    lastMode_map_diagonal e perm a b he d]

/-- The same permutation acts on both colours. Its contribution to the
Berezin Jacobian cancels, leaving one factor `a * b` per pair
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_coordinateDeterminant {n : ℕ}
    (e : GeneratorSpace n ≃ₗ[ℂ] GeneratorSpace n) (perm : Equiv.Perm (Fin n))
    (a b : ℂ) (he : ∀ i, e (blackVector i) = a • blackVector (perm i) ∧
      e (whiteVector i) = b • whiteVector (perm i)) :
    (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * n)))
      (Pi.basisFun ℂ (Fin (2 * n))) e.toLinearMap).det = (a * b) ^ n := by
  have h := diracBerezin_map_linear e.toLinearMap
    (bilinearExp n (Matrix.diagonal fun _ => (1 : ℂ)))
  rw [lastMode_map_diagonalExp e perm a b he] at h
  simpa [berezin_exp_bilinear, Matrix.det_diagonal] using h.symm

private theorem lastMode_discardedVectors {m : ℕ} (j : Fin (m + 2)) :
    let restrict := firstTreeOutputRestriction (Fin.castAdd 2 : Fin m → Fin (m + 2))
    (∀ i : Fin m, j = Fin.castAdd 2 i →
      restrict (blackVector j) = blackVector i ∧ restrict (whiteVector j) = whiteVector i) ∧
    (∀ ω : Fin 2, j = Fin.natAdd m ω →
      restrict (blackVector j) = 0 ∧ restrict (whiteVector j) = 0) := by
  classical
  dsimp only
  have hblack (k : Fin m) :
      firstTreeOutputIndex (Fin.castAdd 2) (colorSumEquiv m (Sum.inl k)) =
        colorSumEquiv (m + 2) (Sum.inl (Fin.castAdd 2 k)) := by
    rw [colorSumEquiv_inl, colorSumEquiv_inl]
    apply Fin.ext
    simp [firstTreeOutputIndex, k.isLt]
  have hwhite (k : Fin m) :
      firstTreeOutputIndex (Fin.castAdd 2) (colorSumEquiv m (Sum.inr k)) =
        colorSumEquiv (m + 2) (Sum.inr (Fin.castAdd 2 k)) := by
    rw [colorSumEquiv_inr, colorSumEquiv_inr]
    apply Fin.ext
    have hk : ¬ m + k.val < m := by omega
    simp [firstTreeOutputIndex, hk]
  constructor
  · rintro i rfl
    constructor <;> funext l <;> obtain ⟨k, rfl⟩ := (colorSumEquiv m).surjective l <;>
      cases k with
      | inl k =>
        simp only [firstTreeOutputRestriction, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hblack]
        simp [blackVector, whiteVector, colorSumEquiv_inl, Pi.single_apply, Fin.ext_iff,
          show k.val ≠ m + i.val by omega, show k.val ≠ m + 2 + i.val by omega]
      | inr k =>
        simp only [firstTreeOutputRestriction, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hwhite]
        simp [blackVector, whiteVector, colorSumEquiv_inr, Pi.single_apply, Fin.ext_iff,
          show m + k.val ≠ i.val by omega, show m + 2 + k.val ≠ i.val by omega]
  · rintro ω rfl
    constructor <;> funext l <;> obtain ⟨k, rfl⟩ := (colorSumEquiv m).surjective l <;>
      cases k with
      | inl k =>
        simp only [firstTreeOutputRestriction, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        rw [hblack]
        simp [blackVector, whiteVector, colorSumEquiv_inl, Fin.ext_iff,
          show k.val ≠ m + ω.val by omega, show k.val ≠ m + 2 + (m + ω.val) by omega]
      | inr k =>
        simp only [firstTreeOutputRestriction, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        rw [hwhite]
        simp [blackVector, whiteVector, colorSumEquiv_inr, Fin.ext_iff,
          show m + 2 + k.val ≠ m + ω.val by omega, show k.val ≠ m + ω.val by omega]

private theorem lastMode_restrict_diagonal {m : ℕ} (d : Fin (m + 2) → ℂ) :
    ExteriorAlgebra.map (firstTreeOutputRestriction (Fin.castAdd 2))
      (bilinearForm (m + 2) (Matrix.diagonal d)) =
    bilinearForm m (Matrix.diagonal fun i => d (Fin.castAdd 2 i)) := by
  rw [lastMode_diagonalForm, lastMode_diagonalForm, map_sum, Fin.sum_univ_add]
  have hkeep (i : Fin m) := (lastMode_discardedVectors (Fin.castAdd 2 i)).1 i rfl
  have hdrop (i : Fin 2) := (lastMode_discardedVectors (Fin.natAdd m i)).2 i rfl
  simp only [pair, show @psiB = (fun n i => ExteriorAlgebra.ι ℂ (@blackVector n i)) from rfl,
    show @psiW = (fun n i => ExteriorAlgebra.ι ℂ (@whiteVector n i)) from rfl,
    map_smul, map_mul, ExteriorAlgebra.map_apply_ι, hkeep, hdrop, map_zero,
    zero_mul, smul_zero, Finset.sum_const_zero, add_zero]

/-- In the stopped coordinates the discarded quadratic is diagonal, with
both Fourier colours contributing the product of their scale factors
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_discardedQuadratic {n m : ℕ} (h : n = m + 2)
    (e : GeneratorSpace n ≃ₗ[ℂ] GeneratorSpace n) (perm : Equiv.Perm (Fin n))
    (a b : ℂ) (he : ∀ i, e (blackVector i) = a • blackVector (perm i) ∧
      e (whiteVector i) = b • whiteVector (perm i)) (d : Fin n → ℂ) :
    lastModeDiscardedRestriction h e (bilinearForm n (Matrix.diagonal d)) =
      bilinearForm m (Matrix.diagonal fun i =>
        (a * b) * d (perm.symm (Fin.cast h.symm (Fin.castAdd 2 i)))) := by
  subst n
  change ExteriorAlgebra.map (firstTreeOutputRestriction (Fin.castAdd 2))
    (ExteriorAlgebra.map e.toLinearMap (bilinearForm _ (Matrix.diagonal d))) = _
  rw [lastMode_map_diagonal e perm a b he, lastMode_restrict_diagonal]
  rfl

/-- The index of a discarded mode before reordering the actual slow carrier. -/
noncomputable def LastModeStoppedCoordinates.discardedIndex
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeStoppedCoordinates T y)
    (perm : Equiv.Perm (Fin (Fintype.card (TorusFirstTreesSlowModeIndex T S.cutoff y))))
    (i : Fin S.integratedCount) : TorusFirstTreesSlowModeIndex T S.cutoff y :=
  (Fintype.equivFin _).symm (perm.symm (Fin.cast S.card_eq.symm (Fin.castAdd 2 i)))

/-- The actual first-step bare quadratic, restricted to the discarded modes
in the stopping coordinates of the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
theorem lastMode_actualDiscardedQuadratic
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeStoppedCoordinates T y)
    (perm : Equiv.Perm (Fin (Fintype.card (TorusFirstTreesSlowModeIndex T S.cutoff y))))
    (he : ∀ i, S.transform (blackVector i) =
        (lastModeFourierNormalization T * S.scale) • blackVector (perm i) ∧
      S.transform (whiteVector i) =
        (S.scale / lastModeFourierNormalization T) • whiteVector (perm i)) :
    let η (i : Fin S.integratedCount) :=
      (torusFirstStepCharacterModeIndex T).symm (S.discardedIndex perm i).val
    lastModeDiscardedRestriction S.card_eq S.transform
      (bilinearForm _ (torusFirstTreesActualSlowModeKernel S.cutoff y)) =
      bilinearForm S.integratedCount (movingSlowQuadraticKernel
        (fun i => S.scale ^ 2 * rgBerezinModeSymbol S.cutoff.weights y (η i))
        (fun i => (torusFirstStepActualModeCutoff S.cutoff y (η i) : ℂ))) := by
  intro η
  have hvol : (0 : ℝ) < Fintype.card (Lozenge.HexCoord ⧸ torusFirstStepModePeriodLattice T) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hnorm : lastModeFourierNormalization T ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hvol).ne'
  have hscale : (lastModeFourierNormalization T * S.scale) *
      (S.scale / lastModeFourierNormalization T) = S.scale ^ 2 := by
    field_simp
  unfold torusFirstTreesActualSlowModeKernel movingSlowQuadraticKernel
  rw [lastMode_discardedQuadratic S.card_eq S.transform perm _ _ he, hscale]
  simp only [η, LastModeStoppedCoordinates.discardedIndex, singularTwistSlowKernel,
    Matrix.of_apply, mul_div_assoc]

/-- After the discarded Gaussian determinant has contributed the field
scale at every discarded pair, the inverse coordinate determinant leaves
only the Jacobian of the two retained pairs (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_coordinateDeterminant_inv_mul_discardedProduct {n m : ℕ}
    (h : n = m + 2) (e : GeneratorSpace n ≃ₗ[ℂ] GeneratorSpace n)
    (perm : Equiv.Perm (Fin n)) (a b : ℂ) (hab : a * b ≠ 0)
    (he : ∀ i, e (blackVector i) = a • blackVector (perm i) ∧
      e (whiteVector i) = b • whiteVector (perm i)) (d : Fin m → ℂ) :
    (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * n)))
      (Pi.basisFun ℂ (Fin (2 * n))) e.toLinearMap).det⁻¹ *
        (∏ i, (a * b) * d i) = ((a * b) ^ 2)⁻¹ * ∏ i, d i := by
  rw [lastMode_coordinateDeterminant e perm a b he, Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h, pow_add]
  rw [← mul_assoc]
  congr 1
  field_simp

/-- The discarded coordinate order enumerates the positive-cutoff grid
with the two physical retained indices deleted (Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_prod_discardedIndex
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeStoppedCoordinates T y)
    (perm : Equiv.Perm (Fin (Fintype.card (TorusFirstTreesSlowModeIndex T S.cutoff y))))
    (hperm : ∀ ω : Fin 2, perm (Fintype.equivFin _ (S.selected ω)) =
      Fin.cast S.card_eq.symm (Fin.natAdd S.integratedCount ω))
    (f : Fin (Fintype.card (Lozenge.HexCoord ⧸ rgPeriodLattice T.basis)) → ℂ) :
    (∏ i, f (S.discardedIndex perm i).val) =
      ∏ j ∈ Finset.univ.filter (fun j => 0 < torusFirstStepConvolutionCutoff T S.cutoff y j) \
          {(S.selected 0).val, (S.selected 1).val}, f j := by
  classical
  let index := S.discardedIndex perm
  let place := (Fintype.equivFin (TorusFirstTreesSlowModeIndex T S.cutoff y)).trans
    (perm.trans (finCongr S.card_eq))
  have hplace (i : Fin S.integratedCount) : place (index i) = Fin.castAdd 2 i := by
    change place (place.symm (Fin.castAdd 2 i)) = _
    exact place.apply_symm_apply _
  have hselected (ω : Fin 2) : place (S.selected ω) = Fin.natAdd S.integratedCount ω := by
    change Fin.cast S.card_eq (perm (Fintype.equivFin _ (S.selected ω))) = _
    rw [hperm]
    rfl
  have hne (i : Fin S.integratedCount) (ω : Fin 2) :
      (index i).val ≠ (S.selected ω).val := by
    intro he
    have h := congrArg (fun j => (place j).val) (Subtype.ext he)
    rw [hplace, hselected] at h
    change i.val = S.integratedCount + ω.val at h
    omega
  apply Finset.prod_bij (fun i _ => (index i).val)
  · intro i _
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (index i).property⟩,
      by simp [hne]⟩
  · intro i _ j _ hij
    have he : index i = index j := Subtype.ext hij
    have hcast := (hplace i).symm.trans ((congrArg place he).trans (hplace j))
    exact Fin.ext (congrArg (fun k : Fin (S.integratedCount + 2) => k.val) hcast)
  · intro j hj
    obtain ⟨hχ, hj⟩ := Finset.mem_sdiff.mp hj
    let j' : TorusFirstTreesSlowModeIndex T S.cutoff y := ⟨j, (Finset.mem_filter.mp hχ).2⟩
    have find : ∀ k : Fin (S.integratedCount + 2), place j' = k →
        ∃ i, ∃ (_ : i ∈ Finset.univ), (index i).val = j := by
      intro k
      refine Fin.addCases (fun i hk => ?_) (fun ω hk => ?_) k
      · exact ⟨i, Finset.mem_univ _, congrArg Subtype.val
          (place.injective ((hplace i).trans hk.symm))⟩
      · have he := congrArg Subtype.val (place.injective (hk.trans (hselected ω).symm))
        change j = (S.selected ω).val at he
        apply hj.elim
        fin_cases ω <;> simp_all
    exact find (place j') rfl
  · intros
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Extract the physical deleted determinant from the scalar coefficient of
the actual stopped polynomial. The remaining Gaussian moment is explicit
and contains the moving compensating quadratic on the discarded carrier.
The final retained rescaling contributes `(Z_J / N)^2`
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_stoppedScalar_eq_deletedDeterminant_mul_moment
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ D.tori)
    (y : Fin 3 → ℂ) (hy : IsUnitTwist y) (S : LastModeStoppedCoordinates T y)
    (perm : Equiv.Perm (Fin (Fintype.card (TorusFirstTreesSlowModeIndex T S.cutoff y))))
    (hperm : ∀ ω : Fin 2, perm (Fintype.equivFin _ (S.selected ω)) =
      Fin.cast S.card_eq.symm (Fin.natAdd S.integratedCount ω))
    (he : ∀ i, S.transform (blackVector i) =
        (lastModeFourierNormalization T * S.scale) • blackVector (perm i) ∧
      S.transform (whiteVector i) =
        (S.scale / lastModeFourierNormalization T) • whiteVector (perm i))
    (P : PhysicalDispersionSetup) (hμ : P.mu = kasteleynSymbol S.cutoff.weights)
    (hprofile : ∀ q, 0 ≤ P.chi q) (Z : ℂ) (hZ : Z ≠ 0)
    (hscale : S.scale ^ 2 = (T.scale : ℂ) / Z) :
    let η j := (torusFirstStepCharacterModeIndex T).symm j
    let k j := rgFourierProjection (torusFirstStepActualModeMomentum y (η j))
    let χ := torusFirstStepConvolutionCutoff T S.cutoff y
    let index (i : Fin S.integratedCount) := (S.discardedIndex perm i).val
    let symbol := rgDressedFourierDispersion P
    (∀ j, χ j = physicalDispersionCutoff P (torusFirstStepActualModeMomentum y (η j))) →
    χ (S.selected 0).val = 1 → χ (S.selected 1).val = 1 →
    deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      symbol (S.mode 0) (S.mode 1) ≠ 0 →
    let bare i := S.scale ^ 2 * torusFirstStepConvolutionSymbol T S.cutoff y (index i)
    let dressed i := S.scale ^ 2 * symbol (k (index i))
    let cutoff i := (χ (index i) : ℂ)
    let jet i := (bare i - dressed i) / cutoff i
    let K := movingSlowQuadraticKernel dressed cutoff
    let G := lastModeDiscardedRestriction S.card_eq S.transform
      (witnessZeroSourceOutput D β ξ T hT S.cutoff y) *
        bilinearExp S.integratedCount (movingSlowJetKernel jet)
    grassmannScalarPart 2 (lastModeStoppedPolynomial D β ξ T hT S.cutoff y
        S.card_eq S.transform) =
      (torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
      (Z / (T.scale : ℂ)) ^ 2 *
      deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
        symbol (S.mode 0) (S.mode 1) *
      gaussianCovarianceFunctional K⁻¹.transpose G := by
  intro η k χ index symbol hcut hp hm hdeleted bare dressed cutoff jet K G
  have hN : (T.scale : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt T.scale.pos)
  have ht : S.scale ^ 2 ≠ 0 := by rw [hscale]; exact div_ne_zero hN hZ
  have hχ (i) : cutoff i ≠ 0 := by
    change (χ (index i) : ℂ) ≠ 0
    exact_mod_cast ne_of_gt (S.discardedIndex perm i).property
  have hjet (i) : bare i - dressed i = cutoff i * jet i := by
    dsimp only [jet]
    field_simp [hχ i]
  have hvol : (0 : ℝ) < Fintype.card (HexCoord ⧸ torusFirstStepModePeriodLattice T) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hnorm : lastModeFourierNormalization T ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hvol).ne'
  let a := lastModeFourierNormalization T * S.scale
  let b := S.scale / lastModeFourierNormalization T
  have hab : a * b = S.scale ^ 2 := by dsimp only [a, b]; field_simp
  have hfactor := lastMode_coordinateDeterminant_inv_mul_discardedProduct
    S.card_eq S.transform perm a b (by rw [hab]; exact ht) he
      (fun i => symbol (k (index i)) / cutoff i)
  simp only [hab] at hfactor
  have hproduct := lastMode_prod_discardedIndex S perm hperm
    (fun j => symbol (k j) / (χ j : ℂ))
  have hfree := lastMode_actualFreeFactor_eq_deletedDeterminant_of_movingCutoff
    T y hy S.cutoff P hμ hprofile (S.selected 0).val (S.selected 1).val hcut hp hm
  have hfree' : firstStepConvolutionNormalization
        (torusFirstStepConvolutionSymbol T S.cutoff y) χ *
      (∏ j ∈ Finset.univ.filter (fun j => 0 < χ j) \
        {(S.selected 0).val, (S.selected 1).val}, symbol (k j) / (χ j : ℂ)) =
      deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
        symbol (S.mode 0) (S.mode 1) := hfree
  have hD (i : Fin S.integratedCount) : symbol (k (index i)) ≠ 0 := by
    have hprod : (∏ j, symbol (k (index j)) / cutoff j) ≠ 0 := by
      rw [show (∏ j, symbol (k (index j)) / cutoff j) =
          ∏ j ∈ Finset.univ.filter (fun j => 0 < χ j) \
            {(S.selected 0).val, (S.selected 1).val}, symbol (k j) / (χ j : ℂ) from hproduct]
      exact right_ne_zero_of_mul (hfree'.symm ▸ hdeleted)
    intro hi
    exact (Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i)) (by rw [hi, zero_div])
  have hjac : ((S.scale ^ 2) ^ 2)⁻¹ = (Z / (T.scale : ℂ)) ^ 2 := by
    rw [hscale, ← inv_pow, inv_div]
  rw [lastModeStoppedPolynomial_scalar_eq_dressedDiscardedGaussian_of_quadratic
    D β ξ T hT S.cutoff y S.card_eq S.transform bare dressed cutoff jet hχ
    (fun i => mul_ne_zero ht (hD i)) hjet (lastMode_actualDiscardedQuadratic S perm he)]
  change _ = _ * gaussianCovarianceFunctional K⁻¹.transpose G
  simp only [dressed, mul_div_assoc]
  rw [← mul_assoc, mul_assoc (_ * _) _ (∏ i, _), hfactor, hjac]
  rw [show (∏ i, symbol (k (index i)) / cutoff i) =
      ∏ j ∈ Finset.univ.filter (fun j => 0 < χ j) \
        {(S.selected 0).val, (S.selected 1).val}, symbol (k j) / (χ j : ℂ) from hproduct]
  rw [← hfree']
  ring

/-- The compensating coefficient in the exact discarded Gaussian moment is
the moving first-integration jet sampled at the actual discarded momentum,
with the same field factor as the bare and dressed quadratic forms
(Lemma 5.27 [`lem:moving-first-integration`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_discardedJet_eq_movingCompensatingJet_of_cutoff
    {T : RGTorusShape} {y : Fin 3 → ℂ} (hy : IsUnitTwist y)
    (S : LastModeStoppedCoordinates T y)
    (perm : Equiv.Perm (Fin (Fintype.card (TorusFirstTreesSlowModeIndex T S.cutoff y))))
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hμ : (sourceFastSetup F z).mu = kasteleynSymbol S.cutoff.weights) :
    let P := sourceFastSetup F z
    let i (j : Fin S.integratedCount) := (S.discardedIndex perm j).val
    let p j := torusFirstStepActualModeMomentum y ((torusFirstStepCharacterModeIndex T).symm (i j))
    let χ j := torusFirstStepConvolutionCutoff T S.cutoff y (i j)
    (∀ j, χ j = physicalDispersionCutoff P (p j)) →
    ∀ j, (S.scale ^ 2 * torusFirstStepConvolutionSymbol T S.cutoff y (i j) -
        S.scale ^ 2 * rgDressedFourierDispersion P (rgFourierProjection (p j))) / (χ j : ℂ) =
      S.scale ^ 2 * witnessMovingCompensatingJet P (p j) := by
  intro P i p χ hχ j
  have hbare : torusFirstStepConvolutionSymbol T S.cutoff y (i j) = P.mu (p j) := by
    unfold torusFirstStepConvolutionSymbol
    rw [rgBerezinModeSymbol_eq_kasteleyn S.cutoff.weights y hy.1 hy.2.1 hy.2.2]
    exact (congrFun hμ (p j)).symm
  have hne : (χ j : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (S.discardedIndex perm j).property)
  have hjet : P.mu (p j) - physicalDressedDispersion P (p j) =
      (χ j : ℂ) * witnessMovingCompensatingJet P (p j) := by
    rw [hχ j]
    exact witnessMovingCompensatingJet_factorization F z (p j)
  rw [hbare, rgDressedFourierDispersion_projection, ← mul_sub, hjet]
  exact (div_eq_iff hne).mpr (by ring)

/-- The discarded covariance can be sampled in the flavour grid for the
same boundary character. The shift uses the inverse quotient character
and the reciprocal shift fixed by the physical Fourier convention
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_discardedCovariance_eq_flavourMomentum_of_cutoff
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeStoppedCoordinates T y)
    (perm : Equiv.Perm (Fin (Fintype.card (TorusFirstTreesSlowModeIndex T S.cutoff y))))
    (P : PhysicalDispersionSetup) (p : Fin 2 → ℝ × ℝ)
    (flavour : Fin S.integratedCount → Fin 2) :
    let i (j : Fin S.integratedCount) := (S.discardedIndex perm j).val
    let η j := (torusFirstStepCharacterModeIndex T).symm (i j)
    let k j := torusFirstStepActualModeMomentum y (η j)
    let χ j := torusFirstStepConvolutionCutoff T S.cutoff y (i j)
    let D j := rgDressedFourierDispersion P (rgFourierProjection (k j))
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let k' j := p (flavour j) + finiteVolumeBBFGridMomentum Γ τ (flavour j, (η j)⁻¹)
    (∀ j, χ j = physicalDispersionCutoff P (k j)) →
    S.scale ^ 2 ≠ 0 → (∀ j, D j ≠ 0) →
    (movingSlowQuadraticKernel (fun j => S.scale ^ 2 * D j) (fun j => (χ j : ℂ)))⁻¹.transpose =
      Matrix.diagonal (fun j => (S.scale ^ 2)⁻¹ *
        ((physicalDispersionCutoff P (k' j) : ℂ) / physicalDressedDispersion P (k' j))) := by
  intro i η k χ D Γ τ k' hcut hscale hD
  let d j := S.scale ^ 2 * D j / (χ j : ℂ)
  have hd : IsUnit d := (Pi.isUnit_iff).mpr fun j =>
    (isUnit_iff_ne_zero).mpr (div_ne_zero (mul_ne_zero hscale (hD j)) (by
      exact_mod_cast (ne_of_gt (S.discardedIndex perm j).property)))
  change (Matrix.diagonal d)⁻¹.transpose = _
  rw [Matrix.inv_diagonal, Matrix.diagonal_transpose]
  congr 1
  funext j
  have hr : Ring.inverse d j = (d j)⁻¹ := by
    calc
      _ = ((hd.unit⁻¹ : (Fin S.integratedCount → ℂ)ˣ) : Fin S.integratedCount → ℂ) j :=
        congrFun (Ring.inverse_unit hd.unit) j
      _ = (↑((hd.apply j).unit⁻¹) : ℂ) := hd.val_inv_apply j
      _ = _ := by simp
  rw [hr]
  have hk : rgFourierProjection (k' j) = rgFourierProjection (k j) :=
    witnessLastMode_flavourMomentum_eq_actual T y p (flavour j) (η j)
  have h₁ := congrArg Prod.fst hk
  have h₂ := congrArg Prod.snd hk
  change ((k' j).1 : AddCircle (2 * Real.pi)) = (k j).1 at h₁
  change ((k' j).2 : AddCircle (2 * Real.pi)) = (k j).2 at h₂
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at h₁ h₂
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, hn⟩ := h₂
  have hperiod : k' j = k j + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)) := by
    rw [zsmul_eq_mul] at hm hn
    apply Prod.ext
    · change (k' j).1 = (k j).1 + 2 * Real.pi * (m : ℝ)
      linarith
    · change (k' j).2 = (k j).2 + 2 * Real.pi * (n : ℝ)
      linarith
  dsimp only [d, D]
  rw [hperiod, physicalDispersionCutoff_periodic, physicalDressedDispersion_periodic,
    hcut j, rgDressedFourierDispersion_projection]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- A positive physical slow-cutoff mode has exactly one active Fermi
flavour. On that chart its full cutoff is the local cutoff and its
compensating multiplier is the matching local Taylor jet. This is the
flavour assignment for the discarded covariance (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_existsUnique_activeFlavour_of_positiveCutoff
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (k : ℝ × ℝ) :
    let P := sourceFastSetup F z
    let q ω := physicalTorusChartDifference k (physicalDispersionPointCoordinates P ω)
    0 < physicalDispersionCutoff P k →
    ∃! ω : Fin 2, physicalDispersionCutoff P k = physicalDispersionAdaptedCutoff P (q ω) ∧
      witnessMovingCompensatingJet P k =
        if ω = 0 then physicalDispersionJetPlus P (q ω) else physicalDispersionJetMinus P (q ω) := by
  intro P q hcut
  let a := fun ω => physicalDispersionAdaptedCutoff P (q ω)
  have hsum : physicalDispersionCutoff P k = a 0 + a 1 := rfl
  have hjet : witnessMovingCompensatingJet P k =
      if a 0 = 0 then physicalDispersionJetMinus P (q 1) else physicalDispersionJetPlus P (q 0) := rfl
  have hdisj : a 0 = 0 ∨ a 1 = 0 := witnessMovingCutoff_chartDisjoint F z k
  by_cases h₀ : a 0 = 0
  · have hcut₁ : physicalDispersionCutoff P k = a 1 := by rw [hsum, h₀, zero_add]
    refine ⟨1, ⟨hcut₁, ?_⟩, ?_⟩
    · rw [hjet, ite_eq_left h₀, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    · intro ω hω
      apply Fin.eq_one_of_ne_zero
      intro h
      subst ω
      exact hcut.ne' (hω.1.trans h₀)
  · have h₁ := hdisj.resolve_left h₀
    have hcut₀ : physicalDispersionCutoff P k = a 0 := by rw [hsum, h₁, add_zero]
    refine ⟨0, ⟨hcut₀, ?_⟩, ?_⟩
    · rw [hjet, ite_eq_right h₀, ite_eq_left rfl]
    · intro ω hω
      by_contra h
      rw [Fin.eq_one_of_ne_zero ω h] at hω
      exact hcut.ne' (hω.1.trans h₁)

/-- With the common source profile, the moving first-step cutoff is the
outer cutoff of the same matched infrared shells. The chart matrix is
determined by the common linear differential and the scale is the matched
`s₀` (§5.4.3 [`sec:physical-matching`]). -/
theorem LastModeMatchedDispersion.outerCutoff_eq_physical_of_profile
    {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (hχ : M.infrared.shell.chi = M.physical.chi) (q : ℝ × ℝ) :
    adaptedInfraredCutoff M.infrared 0 q = physicalDispersionAdaptedCutoff M.physical q := by
  have hlinear : physicalDispersionLinearPlus M.physical q =
      ((M.infrared.A q).1 : ℂ) + Complex.I * (M.infrared.A q).2 :=
    (congrFun M.linear_eq.1 q).symm.trans (M.infrared.linear_plus_coordinates q)
  have hA : M.infrared.A q = physicalDispersionCoordinateMap M.physical q := by
    apply Prod.ext <;> simp [physicalDispersionCoordinateMap, hlinear, Complex.mul_re,
      Complex.mul_im]
  unfold adaptedInfraredCutoff physicalDispersionAdaptedCutoff
  rw [M.outer_scale_eq, map_smul, hA, hχ]
  congr 1
  apply Prod.ext <;> simp [div_eq_mul_inv, mul_comm]

/-- On a positive-cutoff physical mode, the active matched shell chart
has the same outer cutoff and dressed symbol as the exact moving
convolution. The centered representative is permitted to cross a torus
seam (§5.4.3 [`sec:physical-matching`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.activeOuterMode_of_movingProfile
    {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hP : sourceFastSetup F z = M.physical) (hχ : M.infrared.shell.chi = M.physical.chi)
    (k : ℝ × ℝ) (hk : 0 < physicalDispersionCutoff M.physical k) :
    ∃ ω : Fin 2,
      let q := physicalTorusChartDifference k (M.infrared.shell.p ω)
      physicalDispersionCutoff M.physical k = adaptedInfraredCutoff M.infrared 0 q ∧
        Dk (rgFourierProjection k) = localDispersion M.infrared.shell ω q := by
  have h := lastMode_existsUnique_activeFlavour_of_positiveCutoff F z k
  dsimp only at h
  rw [hP] at h
  obtain ⟨ω, ⟨hcut, _⟩, _⟩ := h hk
  have hcenter : M.infrared.shell.p ω = physicalDispersionPointCoordinates M.physical ω := by
    fin_cases ω
    · exact M.center_eq.1.trans M.plus_eq
    · exact M.center_eq.2.trans M.minus_eq
  refine ⟨ω, ?_⟩
  let q := physicalTorusChartDifference k (M.infrared.shell.p ω)
  change _ = adaptedInfraredCutoff M.infrared 0 q ∧ _ = localDispersion M.infrared.shell ω q
  refine ⟨?_, ?_⟩
  · rw [M.outerCutoff_eq_physical_of_profile hχ]
    dsimp only [q]
    rw [hcenter]
    exact hcut
  · obtain ⟨m, n, hperiod⟩ := physicalTorusChartDifference_reconstruct_shell k (M.infrared.shell.p ω)
    calc
      _ = rgDressedFourierDispersion M.physical (rgFourierProjection k) := congrFun M.symbol_eq _
      _ = physicalDressedDispersion M.physical (M.infrared.shell.p ω + q) := by
        rw [rgDressedFourierDispersion_projection, hperiod, physicalDressedDispersion_periodic]
      _ = _ := by rw [localDispersion, M.infrared_symbol_eq]

set_option backward.isDefEq.respectTransparency false in
/-- The scalar coefficient of the original stopped polynomial, with the
moving first-integration interaction and the flavour-grid covariance
inserted in the same discarded Gaussian moment. This provides the exact
input for comparison with the shell vacuum increments in the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
theorem lastMode_stoppedScalar_eq_flavourGridMoment_of_movingCutoff
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ D.tori)
    (y : Fin 3 → ℂ) (hy : IsUnitTwist y) (S : LastModeStoppedCoordinates T y)
    (perm : Equiv.Perm (Fin (Fintype.card (TorusFirstTreesSlowModeIndex T S.cutoff y))))
    (hperm : ∀ ω : Fin 2, perm (Fintype.equivFin _ (S.selected ω)) =
      Fin.cast S.card_eq.symm (Fin.natAdd S.integratedCount ω))
    (he : ∀ i, S.transform (blackVector i) =
        (lastModeFourierNormalization T * S.scale) • blackVector (perm i) ∧
      S.transform (whiteVector i) =
        (S.scale / lastModeFourierNormalization T) • whiteVector (perm i))
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hμ : (sourceFastSetup F z).mu = kasteleynSymbol S.cutoff.weights)
    (hprofile : ∀ q, 0 ≤ (sourceFastSetup F z).chi q) (Z : ℂ) (hZ : Z ≠ 0)
    (hscale : S.scale ^ 2 = (T.scale : ℂ) / Z)
    (flavour : Fin S.integratedCount → Fin 2) :
    let P := sourceFastSetup F z
    let η j := (torusFirstStepCharacterModeIndex T).symm j
    let k j := torusFirstStepActualModeMomentum y (η j)
    let χ := torusFirstStepConvolutionCutoff T S.cutoff y
    let i (j : Fin S.integratedCount) := (S.discardedIndex perm j).val
    let symbol := rgDressedFourierDispersion P
    let ΔD := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      symbol (S.mode 0) (S.mode 1)
    (∀ j, χ j = physicalDispersionCutoff P (k j)) →
    χ (S.selected 0).val = 1 → χ (S.selected 1).val = 1 → ΔD ≠ 0 →
    let Γ := torusFirstStepModePeriodLattice T
    let p := physicalDispersionPointCoordinates P
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let k' j := p (flavour j) + finiteVolumeBBFGridMomentum Γ τ (flavour j, (η (i j))⁻¹)
    let covariance := Matrix.diagonal (fun j => (S.scale ^ 2)⁻¹ *
      ((physicalDispersionCutoff P (k' j) : ℂ) / physicalDressedDispersion P (k' j)))
    let interaction := lastModeDiscardedRestriction S.card_eq S.transform
      (witnessZeroSourceOutput D β ξ T hT S.cutoff y) *
        bilinearExp S.integratedCount (movingSlowJetKernel fun j =>
          S.scale ^ 2 * witnessMovingCompensatingJet P (k (i j)))
    grassmannScalarPart 2 (lastModeStoppedPolynomial D β ξ T hT S.cutoff y
        S.card_eq S.transform) =
      (torusFirstStepConvolutionFourierJacobian T y)⁻¹ * (Z / (T.scale : ℂ)) ^ 2 *
        ΔD * gaussianCovarianceFunctional covariance interaction := by
  intro P η k χ i symbol ΔD hcut hp hm hdeleted Γ p τ k' covariance interaction
  have ht : S.scale ^ 2 ≠ 0 := by
    rw [hscale]
    exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt T.scale.pos)) hZ
  have hD (j : Fin S.integratedCount) : symbol (rgFourierProjection (k (i j))) ≠ 0 := by
    have hprod := lastMode_prod_discardedIndex S perm hperm
      (fun l => symbol (rgFourierProjection (k l)) / (χ l : ℂ))
    have hfree := lastMode_actualFreeFactor_eq_deletedDeterminant_of_movingCutoff
      T y hy S.cutoff P hμ hprofile (S.selected 0).val (S.selected 1).val hcut hp hm
    change _ * _ = ΔD at hfree
    have hnonzero := right_ne_zero_of_mul (hfree.symm ▸ hdeleted)
    have hterm := Finset.prod_ne_zero_iff.mp (hprod ▸ hnonzero) j (Finset.mem_univ j)
    exact fun hj => hterm (by rw [hj, zero_div])
  have hjet := lastMode_discardedJet_eq_movingCompensatingJet_of_cutoff hy S perm F z hμ
    (fun j => hcut (i j))
  have hcov := lastMode_discardedCovariance_eq_flavourMomentum_of_cutoff S perm P p flavour
    (fun j => hcut (i j)) ht hD
  have h := lastMode_stoppedScalar_eq_deletedDeterminant_mul_moment D β ξ T hT y hy
    S perm hperm he P hμ hprofile Z hZ hscale hcut hp hm hdeleted
  dsimp only at hjet hcov h
  rw [hcov, funext hjet] at h
  exact h

end TiltedIsing.Impl.Transfer
