-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeTerminal
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
public import Mathlib.Analysis.Normed.Operator.Basic
import all TiltedIsing.Impl.Transfer.LastModeMovingF54CanonicalStop
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldAbsorbedReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import Mathlib.Tactic

/-! # Selected kinetic factor of the native stopped interaction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

local instance nativeActionExternalRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

local instance nativeActionExternalSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

local instance nativeActionExternalSpace (n : ℕ) : NormedSpace ℂ (Algebra n) :=
  (FirstSourceGaussianBanach.externalAlgebra n).toNormedSpace

local instance nativeActionCoordinateNorm : Norm (Algebra 2 →L[ℂ] ℂ) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℂ)

/-- The interaction polynomial at the native stop, in the two ordered
retained pairs, before multiplication by their bare quadratic (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). The terminal contraction and field maps
are the ones of the native stopped integral. -/
@[expose] def physicalT3NativeStoppedInteraction
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (J : ℕ) (selected : Fin 2 → Fin G.modes) (UV : Algebra G.modes) : Algebra 2 :=
  let h := (u J).1
  let z := KernelChart.z h
  let q := physicalT3NativeMomentum G A
  let a i := -z * linearDispersion A.shell (G.grid i).1 (q i)
  let R := ExteriorAlgebra.map (diracScalarGeneratorMap ((1+z)^(-(1/2 : ℂ))) id id)
    (physicalT3RegularMoment G A u UV J * bilinearExp G.modes (Matrix.diagonal a))
  let label (i : Fin G.modes) : Fin 2 := if i = selected 0 then 0 else 1
  let keep := (gaussianGeneratorMap label label).comp
    (finiteVolumeActiveModeProjection (Finset.univ.image selected))
  ExteriorAlgebra.map (diracScalarGeneratorMap (Real.sqrt (T.scale : ℝ) : ℂ) id id)
    (finiteVolumeShellMoment (physicalT3TerminalCovariance G A J h selected) LinearMap.id keep R)

/-- Every regular native contraction preserves the parity of an even
UV polynomial, including the field map and the kinetic term. -/
theorem physicalT3_regularMoment_even_of_uvEven
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (UV : Algebra G.modes) (hUV : GrassmannEven UV) (j : ℕ) :
    GrassmannEven (physicalT3RegularMoment G A u UV j) := by
  induction j with
  | zero => exact hUV
  | succ j ih =>
    cases j with
    | zero =>
      rw [physicalT3RegularMoment, physicalTorusFirstShellMoment]
      exact shellMoment_even _ _ _ hUV
    | succ j =>
      rw [physicalT3RegularMoment]
      exact shellMoment_even _ _ _ (map_even _ (ih.mul (quadraticExp_even _)))

/-- The terminal contraction, ordered projection, and final field
conversion preserve evenness on the exact native pre-kinetic polynomial. -/
theorem physicalT3_nativeStoppedInteraction_even_of_uvEven
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (J : ℕ) (selected : Fin 2 → Fin G.modes) (UV : Algebra G.modes) (hUV : GrassmannEven UV) :
    GrassmannEven (physicalT3NativeStoppedInteraction G A u J selected UV) := by
  unfold physicalT3NativeStoppedInteraction
  exact map_even _ (shellMoment_even _ _ _ (map_even _
    ((physicalT3_regularMoment_even_of_uvEven G A u UV hUV J).mul (quadraticExp_even _))))

private theorem nativeTerminal_map_diagonal (t : ℂ) (a : Fin 2 → ℂ) :
    ExteriorAlgebra.map (diracScalarGeneratorMap t id id) (bilinearForm 2 (Matrix.diagonal a)) =
      bilinearForm 2 (Matrix.diagonal fun i => t^2 * a i) := by
  classical
  have hdiag (b : Fin 2 → ℂ) : bilinearForm 2 (Matrix.diagonal b) = ∑ i, b i • pair i i := by
    simp [bilinearForm, Matrix.diagonal_apply, ite_smul]
  rw [hdiag, hdiag, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ExteriorAlgebra.map (diracScalarGeneratorMap t id id)
    (a i • (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i))) =
      (t ^ 2 * a i) • (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i))
  simp only [map_smul, map_mul, ExteriorAlgebra.map_apply_ι, diracScalarGeneratorMap,
    LinearMap.smul_apply, gaussianGeneratorMap_black, gaussianGeneratorMap_white, id_eq,
    smul_mul_smul, smul_smul, pow_two, mul_comm (a i)]

/-- The native `√N` field map acts on the selected bare quadratic
by multiplication by `N`. The selected diagonal is a polynomial
factor of the exact native stopped action at every twist. -/
theorem physicalT3NativeStoppedPolynomial_eq_interaction_mul_bare
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (J : ℕ) (selected : Fin 2 → Fin G.modes) (UV : Algebra G.modes) :
    let bare w := (T.scale : ℂ) *
      (physicalT3TerminalDenominator G A J (u J).1 (selected w) / (1 + KernelChart.z (u J).1))
    physicalT3NativeStoppedPolynomial G A u J selected UV =
      physicalT3NativeStoppedInteraction G A u J selected UV *
        IsNilpotent.exp (bilinearForm 2 (Matrix.diagonal bare)) := by
  intro bare
  let t := (Real.sqrt (T.scale : ℝ) : ℂ)
  have ht : t^2 = (T.scale : ℂ) := by
    dsimp only [t]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  unfold physicalT3NativeStoppedPolynomial physicalT3TerminalPolynomial
  rw [map_mul, map_bilinearExp_eq_nilpotentExp]
  change _ * IsNilpotent.exp (ExteriorAlgebra.map (diracScalarGeneratorMap t id id)
    (bilinearForm 2 (Matrix.diagonal _))) = _
  rw [nativeTerminal_map_diagonal, ht]
  rfl

/-- Once the actual native stopped interaction has its balanced
four-generator shape and connected bound, the unnormalized polynomial
has the required last-mode exponential with the same bare coefficients.
The corrections are paid by the connected interaction alone. -/
theorem physicalT3_nativeTerminalAction_of_connectedBound
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (J : ℕ) (selected : Fin 2 → Fin G.modes) (UV : Algebra G.modes) (M : ℝ) :
    let Q := physicalT3NativeStoppedInteraction G A u J selected UV
    let W := physicalT3NativeStoppedPolynomial G A u J selected UV
    let aug := grassmannScalarPart 2 Q
    let bare w := (T.scale : ℂ) *
      (physicalT3TerminalDenominator G A J (u J).1 (selected w) / (1 + KernelChart.z (u J).1))
    let C := ‖((monomialBasis 2).coord {0, 2}).toContinuousLinearMap‖ +
      ‖((monomialBasis 2).coord {1, 3}).toContinuousLinearMap‖ +
      ‖((monomialBasis 2).coord Finset.univ).toContinuousLinearMap‖
    Q = aug • 1 + (monomialBasis 2).coord {0, 2} Q • pair 0 0 +
      (monomialBasis 2).coord {1, 3} Q • pair 1 1 -
        (monomialBasis 2).coord Finset.univ Q • (pair 0 0 * pair 1 1) →
    aug ≠ 0 →
    ‖finiteVolumeConnectedInteraction (aug⁻¹ • Q)‖ ≤ M →
    grassmannScalarPart 2 W = aug ∧
    ∃ up um v : ℂ,
      aug⁻¹ • W = NormedSpace.exp
        ((bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 + v • (pair 0 0 * pair 1 1)) ∧
      ‖up‖ + ‖um‖ + ‖v‖ ≤ C * M := by
  intro Q W aug bare C hshape haug hM
  let U := bilinearForm 2 (Matrix.diagonal bare)
  have hU : IsNilpotent U := ⟨_, bilinearForm_pow_eq_zero _⟩
  have hW : W = Q * IsNilpotent.exp U :=
    physicalT3NativeStoppedPolynomial_eq_interaction_mul_bare G A u J selected UV
  have hScalar : grassmannScalarPart 2 W = aug := by
    rw [hW, grassmannScalarPart_eq_augmentation]
    let f : Algebra 2 →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
    have hf : f (IsNilpotent.exp U) = 1 := by
      rw [IsNilpotent.map_exp hU, isNilpotent_iff_eq_zero.mp (hU.map f), IsNilpotent.exp_zero]
    change f (Q * IsNilpotent.exp U) = aug
    rw [map_mul, hf, mul_one]
    exact (DFunLike.congr_fun (grassmannScalarPart_eq_augmentation 2) Q).symm
  obtain ⟨up, um, v, hExp, hSmall⟩ := terminal_normalized_exp_of_shape Q hshape haug bare
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact add_nonneg
      (add_nonneg (ContinuousLinearMap.opNorm_nonneg (σ₁₂ := RingHom.id ℂ) _)
        (ContinuousLinearMap.opNorm_nonneg (σ₁₂ := RingHom.id ℂ) _))
      (ContinuousLinearMap.opNorm_nonneg (σ₁₂ := RingHom.id ℂ) _)
  refine ⟨hScalar, up, um, v, ?_, hSmall.trans (mul_le_mul_of_nonneg_left hM hC)⟩
  rw [hW, ← smul_mul_assoc]
  exact hExp

end

end TiltedIsing.Impl.RG.Packet3
