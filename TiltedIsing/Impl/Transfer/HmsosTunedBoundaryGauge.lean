-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosInteractingCentralSector
import TiltedIsing.Impl.RG.CoefficientRgCanonicalPressureGauge
public import TiltedIsing.Impl.RG.TorusFirstStepSingularTwistNode
import TiltedIsing.Impl.RG.TorusFirstStepQuadraticBridge

/-! # The boundary-character gauge for the tuned canonical partition -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open UnitAddTorus
open scoped BigOperators Classical

noncomputable section

/-- Lattice phases in the orientation-zero gauge used by the Berezin integral.
The momentum point determines the two periods and the orientation-zero phase
is removed from every edge (the proof of Proposition 5.42 [`prop:interacting-central-sector`]). -/
def hmsosTunedBoundaryEdgePhases (z : Circle × Circle) (i : Fin 3) : ℂ :=
  ((z.2⁻¹ * freeSectorLatticeCharacter z (honeycombOffset i) : Circle) : ℂ)

@[simp] theorem hmsosTunedBoundaryEdgePhases_zero (z : Circle × Circle) :
    hmsosTunedBoundaryEdgePhases z 0 = 1 := by
  simp [hmsosTunedBoundaryEdgePhases, freeSectorLatticeCharacter, honeycombOffset]

theorem norm_hmsosTunedBoundaryEdgePhases (z : Circle × Circle) (i : Fin 3) :
    ‖hmsosTunedBoundaryEdgePhases z i‖ = 1 :=
  Circle.norm_coe _

private theorem latticeCharacter_winding_eq_fourier {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) (x : UnitAddTorus (Fin 2)) (z : Circle × Circle)
    (hz : z ∈ freeSectorCharacterGrid T (AddCircle.toCircle (x 0), AddCircle.toCircle (x 1))) :
    (freeSectorLatticeCharacter z (freeSectorDisplacement (rgTorusPerfectMatchingOrientationCounts M)) :
      ℂ) = mFourier (hmsosMatchingWindingFrequency M) x := by
  have hp := mem_freeSectorCharacterGrid.mp hz
  rw [← freeSectorPeriodHom_apply, freeSectorLatticeCharacter_periods] at hp
  have hp₁ : freeSectorLatticeCharacter z (T.basis.a, T.basis.c) = AddCircle.toCircle (x 0) :=
    congrArg Prod.fst hp
  have hp₂ : freeSectorLatticeCharacter z (T.basis.b, T.basis.d) = AddCircle.toCircle (x 1) :=
    congrArg Prod.snd hp
  rw [freeSectorMatchingWinding_displacement, AddChar.map_add_eq_mul,
    AddChar.map_zsmul_eq_zpow, AddChar.map_zsmul_eq_zpow, hp₁, hp₂]
  simp [mFourier, Fin.prod_univ_two, hmsosMatchingWindingFrequency, AddCircle.toCircle_zsmul]

private theorem matchingFourier_eq_phaseProduct {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) (x : UnitAddTorus (Fin 2)) (z : Circle × Circle)
    (hz : z ∈ freeSectorCharacterGrid T (AddCircle.toCircle (x 0), AddCircle.toCircle (x 1))) :
    mFourier (hmsosMatchingWindingFrequency M) x =
      (z.2 : ℂ) ^ Nat.card (HexCoord ⧸ rgPeriodLattice T.basis) *
        ∏ e ∈ M.1, hmsosTunedBoundaryEdgePhases z e.2 := by
  rw [← latticeCharacter_winding_eq_fourier M x z hz, ← rgTorusPerfectMatching_card_eq_sites M]
  simp only [hmsosTunedBoundaryEdgePhases, Circle.coe_mul, Circle.coe_inv,
    Finset.prod_mul_distrib, Finset.prod_const, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ (Circle.coe_ne_zero _), one_pow, one_mul]
  let ψ := Circle.coeHom.comp (freeSectorLatticeCharacter z).toMonoidHom
  change ψ (Multiplicative.ofAdd (freeSectorDisplacement
    (rgTorusPerfectMatchingOrientationCounts M))) =
    ∏ e ∈ M.1, ψ (Multiplicative.ofAdd (honeycombOffset e.2))
  rw [← map_prod ψ, ← ofAdd_sum, ← freeSectorDisplacement_eq_sum]

/-- Statement — the proof of Proposition 5.42 [`prop:interacting-central-sector`]. The actual
canonical matching expansion, in the orientation-zero gauge, is the
boundary-character sum times a common phase per cell. The multiplier is
independent of the matching, weights and source. The identity uses the
signed sum and therefore holds at singular twists. -/
theorem hmsosTunedSignedCharacterPartition_eq_of_berezin
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hb : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) {T : RGTorusShape} (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (x : UnitAddTorus (Fin 2)) (z : Circle × Circle)
    (hz : z ∈ freeSectorCharacterGrid T (AddCircle.toCircle (x 0), AddCircle.toCircle (x 1)))
    (A : RGTorusEdgeOrbit T → ℂ)
    {matchingFintype : Fintype (RGTorusPerfectEdgeMatching T)}
    (hexpand : rgBerezin F β hb ξ hξ T hT w
      (hmsosTunedBoundaryEdgePhases z) (hmsosTunedBoundaryEdgePhases_zero z) A =
      ∑ M ∈ @Finset.univ (RGTorusPerfectEdgeMatching T) matchingFintype,
        (rgBerezinMatchingSign M * rgBerezinMatchingEdgeWeight w
          (hmsosTunedBoundaryEdgePhases z) M) *
          ((rgTorusPatternCompletion (F.torusCoefficient β ξ T hT) M.1 : ℂ) *
            Complex.exp (∑ e ∈ M.1, A e))) :
    hmsosTunedSignedCharacterPartition hb hξ hT w
        (fun M => Complex.exp (∑ e ∈ M.1, A e)) x =
      (z.2 : ℂ) ^ Nat.card (HexCoord ⧸ rgPeriodLattice T.basis) *
        rgBerezin F β hb ξ hξ T hT w
          (hmsosTunedBoundaryEdgePhases z) (hmsosTunedBoundaryEdgePhases_zero z) A := by
  rw [hexpand]
  unfold hmsosTunedSignedCharacterPartition exactSectorCircleSum
  rw [Finset.mul_sum]
  congr 1
  · exact congrArg (@Finset.univ (RGTorusPerfectEdgeMatching T)) (Subsingleton.elim _ _)
  · funext M
    dsimp only
    rw [matchingFourier_eq_phaseProduct M x z hz, rgBerezinMatchingEdgeWeight]
    have hw : ((coefficientRgCanonicalWeight F hb hξ T hT w M).toReal : ℂ) =
        (rgTorusPatternCompletion (F.torusCoefficient β ξ T hT) M.1 : ℂ) *
          ∏ e ∈ M.1, rgBerezinLiquidEdgeWeight w e.2 := by
      rw [coefficientRgCanonicalWeight, ENNReal.toReal_mul, ENNReal.toReal_prod, Complex.ofReal_mul,
        Complex.ofReal_prod, ENNReal.toReal_ofReal (F.torusWeight_positive β hb ξ hξ T hT M).le]
      congr 1
      apply Finset.prod_congr rfl
      intro e _
      generalize e.2 = i
      fin_cases i <;> simp [coefficientRgLiquidEdgeWeight, rgBerezinLiquidEdgeWeight,
        ENNReal.toReal_ofReal, w.a_pos.le, w.b_pos.le, w.c_pos.le]
    rw [hw]
    simp only [rgBerezinEdgeCoefficient, Finset.prod_mul_distrib]
    ring

private theorem boundaryGauge_reindex_dot {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (f g : ι → ℂ) :
    dotProduct (torusFirstStepFunctionReindex e f) (torusFirstStepFunctionReindex e g) =
      dotProduct f g :=
  Equiv.sum_comp e.symm (fun i => f i * g i)

private theorem boundaryGauge_dualFourier_dot (T : RGTorusShape)
    (f g : (HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ) :
    dotProduct (torusFirstStepModeFourierDualEquiv T f)
      (torusFirstStepModeFourierEquiv T g) = dotProduct f g := by
  let F := torusFirstStepModeFourierEquiv T
  let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
  let DQ := dotProductEquiv ℂ Q
  let DX := dotProductEquiv ℂ (AddChar Q ℂ)
  have h : DX (torusFirstStepModeFourierDualEquiv T f) = F.symm.dualMap (DQ f) := by
    change DX (DX.symm (F.symm.dualMap (DQ f))) = _
    exact DX.apply_symm_apply _
  change DX (torusFirstStepModeFourierDualEquiv T f) (F g) = DQ f g
  rw [h, LinearEquiv.dualMap_apply, F.symm_apply_apply]

private theorem boundaryGauge_fourier_dot (T : RGTorusShape) (y : Fin 3 → ℂ)
    (f g : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → ℂ) :
    dotProduct (torusFirstStepBlackFourierCoordinates T f)
        (torusFirstStepWhiteFourierCoordinates T y g) =
      torusFirstStepModeGauge y * dotProduct f g := by
  have hwhite : torusFirstStepWhiteModeIndex T = torusFirstStepBlackModeIndex T := by
    ext q
    simp [torusFirstStepWhiteModeIndex, torusFirstStepBlackModeIndex,
      torusFirstStepTranslateEquiv, show honeycombOffset 2 = 0 from rfl]
  let black := torusFirstStepBlackModeIndex T
  let white := torusFirstStepWhiteModeIndex T
  let modes := torusFirstStepCharacterModeIndex T
  let F := torusFirstStepModeFourierEquiv T
  let D := torusFirstStepModeFourierDualEquiv T
  let r {α β : Type} (e : α ≃ β) := torusFirstStepFunctionReindex e
  change dotProduct (r modes (F (r black.symm f)))
    (torusFirstStepModeGauge y • r modes (D (r white.symm g))) = _
  rw [show white = black from hwhite, dotProduct_smul, boundaryGauge_reindex_dot,
    dotProduct_comm, boundaryGauge_dualFourier_dot, dotProduct_comm, boundaryGauge_reindex_dot]
  rfl

/-- The exact phase of the site-to-mode change in the proof of Proposition 5.42 [`prop:interacting-central-sector`].
The black and white coordinates use the same site ordering because the
reference edge has offset zero. The dual Fourier determinants cancel. -/
theorem hmsosTunedFourierJacobian_eq (T : RGTorusShape) (y : Fin 3 → ℂ) :
    torusFirstStepConvolutionFourierJacobian T y =
      (torusFirstStepModeGauge y) ^ Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) := by
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let basis := Pi.basisFun ℂ (Fin n)
  let black := torusFirstStepBlackFourierCoordinates T
  let white := torusFirstStepWhiteFourierCoordinates T y
  let B := LinearMap.toMatrix basis basis black.toLinearMap
  let W := LinearMap.toMatrix basis basis white.toLinearMap
  let p := torusFirstStepModeGauge y
  have hmatrix : B.transpose * W = p • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    have h := boundaryGauge_fourier_dot T y (Pi.single i 1) (Pi.single j 1)
    change dotProduct (black (Pi.single i 1)) (white (Pi.single j 1)) =
      p * dotProduct (Pi.single i 1) (Pi.single j 1) at h
    simp only [B, W, basis, Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply,
      Pi.basisFun_repr, Pi.basisFun_apply, LinearEquiv.coe_coe]
    rw [← dotProduct, h]
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  have hdet := congrArg Matrix.det hmatrix
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul,
    Matrix.det_one, mul_one, Fintype.card_fin] at hdet
  let color := torusFirstStepGeneratorColorEquiv n
  have he : (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap =
      color.symm.toLinearMap ∘ₗ
        (black.toLinearMap.prodMap white.toLinearMap) ∘ₗ color.toLinearMap := rfl
  have hcolor : LinearMap.det (color.symm.toLinearMap ∘ₗ
        (black.toLinearMap.prodMap white.toLinearMap) ∘ₗ color.toLinearMap) =
      LinearMap.det (black.toLinearMap.prodMap white.toLinearMap) :=
    LinearMap.det_conj _ color.symm
  rw [torusFirstStepConvolutionFourierJacobian, he, hcolor, LinearMap.det_prodMap,
    ← LinearMap.det_toMatrix basis, ← LinearMap.det_toMatrix basis]
  exact hdet

/-- In the boundary-character gauge, the exact Fourier Jacobian is the
same cell phase that multiplies the signed matching polynomial. -/
theorem hmsosTunedBoundaryFourierJacobian_eq (T : RGTorusShape) (z : Circle × Circle) :
    torusFirstStepConvolutionFourierJacobian T (hmsosTunedBoundaryEdgePhases z) =
      (z.2 : ℂ) ^ Nat.card (HexCoord ⧸ rgPeriodLattice T.basis) := by
  have hy : hmsosTunedBoundaryEdgePhases z 2 = (z.2 : ℂ)⁻¹ := by
    simp [hmsosTunedBoundaryEdgePhases, show honeycombOffset 2 = 0 from rfl]
  have hn := norm_hmsosTunedBoundaryEdgePhases z 2
  have he := Complex.norm_mul_exp_arg_mul_I (hmsosTunedBoundaryEdgePhases z 2)
  rw [hn, Complex.ofReal_one, one_mul] at he
  have hg : torusFirstStepModeGauge (hmsosTunedBoundaryEdgePhases z) = (z.2 : ℂ) := by
    rw [torusFirstStepModeGauge, mul_neg, Complex.exp_neg,
      mul_comm Complex.I, he, hy, inv_inv]
  rw [hmsosTunedFourierJacobian_eq, hg, Nat.card_eq_fintype_card]

/-- The bare Fourier gauge cancels from the relative phase of the two
unnormalized terms, including when either term vanishes (the proof of Proposition 5.42 [`prop:interacting-central-sector`]). -/
theorem hmsosTunedBoundaryGauge_norm_sub (T : RGTorusShape) (z : Circle × Circle) (Z A : ℂ) :
    let J := torusFirstStepConvolutionFourierJacobian T (hmsosTunedBoundaryEdgePhases z)
    ‖J * Z - A‖ = ‖Z - J⁻¹ * A‖ := by
  intro J
  have hnorm : ‖J‖ = 1 := by
    dsimp only [J]
    rw [hmsosTunedBoundaryFourierJacobian_eq, norm_pow, Circle.norm_coe, one_pow]
  have hne : J ≠ 0 := fun h => by simp [h] at hnorm
  calc
    _ = ‖J * (Z - J⁻¹ * A)‖ := by rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    _ = _ := by rw [norm_mul, hnorm, one_mul]

end

end TiltedIsing.Impl.Transfer

end
