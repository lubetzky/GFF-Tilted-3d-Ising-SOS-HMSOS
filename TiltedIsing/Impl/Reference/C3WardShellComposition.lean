-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3MarkedGaussianComposition
public import TiltedIsing.Impl.Reference.C3WardAbsorbed
import TiltedIsing.Impl.Reference.C3FixedStopGaussian
import all TiltedIsing.Impl.Reference.C3WardNativeAddition
public import TiltedIsing.Impl.Reference.GMT20UVTreeComparison
import all TiltedIsing.Impl.Reference.GMT20UVTreeComparison
import all TiltedIsing.Impl.Reference.GMT20UVRealVacuum
import all TiltedIsing.Impl.RG.ReferenceLatticeTerminalShellSplit

/-! # Two labelled moments under consecutive native Gaussian integrations

The intermediate Wick integral retains the external variables. Their
second integration gives the covariance sum on the same carrier.
-/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

private theorem ward_substitute_bareColour {m : ℕ} (X : Alg m) :
    substitute (ExteriorAlgebra.map (gmt20NativeUVExternalGen m)
      (gmt20NativeUVBareColourMap m X)) = substitute X := by
  let A := gmt20NativeUVExternalGen m
  let B : Gen m →ₗ[ℂ] GeneratorSpace m := xiGen.comp shiftGen
  have hBA : B.comp A = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact congrArg Prod.fst (LinearMap.congr_fun nativeUVExternal_split_add x)
  have he : shiftGen.comp (A.comp B) = shiftGen := by
    apply (Pi.basisFun ℂ (Fin (4*m))).ext
    intro i
    rw [Pi.basisFun_apply]
    by_cases hi : i.val < 2*m
    · let a : Fin m := ⟨i.val / 2, by omega⟩
      let p : Bool := i.val % 2 == 1
      have hidx : phiIdx a p = i := by
        apply Fin.ext
        by_cases hc : i.val % 2 = 1
        · simp only [a, p, phiIdx, beq_iff_eq.mpr hc, ite_true]
          omega
        · have hc' : (i.val % 2 == 1) = false := by simp [hc]
          simp only [a, p, phiIdx, hc', Bool.false_eq_true, ite_false]
          omega
      let x := if !p then blackVector a else whiteVector a
      have hx : A x = Pi.single i 1 := by
        cases hp : p <;> simp [x, hp, A, nativeUVExternalGen_black, nativeUVExternalGen_white, ← hidx]
      rw [← hx]
      simp only [LinearMap.comp_apply, ← LinearMap.comp_apply B A, hBA, LinearMap.id_apply]
    · have hz : shiftGen (Pi.single i 1 : Gen m) = 0 := by
        rw [← Pi.basisFun_apply, shiftGen, Module.Basis.constr_basis, dite_eq_right hi]
      simp only [LinearMap.comp_apply, B, hz, map_zero]
  simp only [substitute, gmt20NativeUVBareColourMap, ← AlgHom.comp_apply,
    ExteriorAlgebra.map_comp_map, A, B, he]

/-- The two consecutive integrations combine by convolution on the same
carrier. The argument is the polynomial in the unsplit field variables. -/
theorem packet7C3WardGaussian_convolution {m : ℕ} (C D : Fin m → ℂ) (X : Algebra m) :
    let E := ExteriorAlgebra.map (gmt20NativeUVExternalGen m)
    scalarPart (partialWick D (substitute (partialWick C (substitute (E X))))) =
      gaussianCovarianceFunctional (Matrix.diagonal (C + D)) X := by
  intro E
  change scalarPart (partialWick D
    (substitute (partialWick C (substitute (ExteriorAlgebra.map (gmt20NativeUVExternalGen m) X))))) = _
  rw [nativePartialWick_after_substitute, nativeVacuum_after_substitute]
  classical
  let I (i j : Fin m) : ℂ := if j = i then 1 else 0
  have hI : firstBulkColourLinearMap I I = LinearMap.id := by
    apply colourGen_ext
    · intro i
      simp [I, firstBulkColourLinearMap_black, ite_smul]
    · intro i
      simp [I, firstBulkColourLinearMap_white, ite_smul]
  have hmap : diracFieldDiagonal m = firstBulkFastSlowMap I I := by
    rw [firstBulkFastSlowMap, hI]
    rfl
  rw [hmap, firstBulkGaussian_fastSlow_convolution, referenceLattice_identityColourPullback,
    Matrix.diagonal_add]
  rfl

/-- Consecutive integrations on one carrier preserve the final scalar of
every insertion, including all four terms in the two labelled log. -/
theorem packet7C3WardPartialWick_convolution_scalar {m : ℕ} (C D : Fin m → ℂ) (X : Alg m) :
    scalarPart (partialWick D (substitute (partialWick C (substitute X)))) =
      scalarPart (partialWick (C + D) (substitute X)) := by
  have h := packet7C3WardGaussian_convolution C D (gmt20NativeUVBareColourMap m X)
  dsimp only at h
  rw [ward_substitute_bareColour] at h
  have hr := partialWick_vacuum_moment (C + D) X 1
  exact h.trans (by simpa only [pow_one] using hr.symm)

/-- The retained two-source log splits into the signed shell scalar
and the next retained scalar after the exact Gaussian convolution and
two-label normalization. -/
theorem packet7C3WardIntegrateMarks_mixedLog_add_of_guards {m : ℕ} (C D : Fin m → ℂ)
    (V : Alg m) (A : Alg m × Alg m × Alg m) :
    let W := packet7C3IntegrateMarks C V A
    let T := packet7C3IntegrateMarks D (logNormalized W.ordinary) W.normalizedMarks
    let Q := packet7C3IntegrateMarks (C + D) V A
    scalarPart W.ordinary ≠ 0 → scalarPart T.ordinary ≠ 0 → scalarPart Q.ordinary ≠ 0 →
      scalarPart Q.mixedLog = scalarPart W.mixedLog + scalarPart T.mixedLog := by
  intro W T Q hW hT hQ
  let E := (partialWick D).comp (substitute (m := m)).toLinearMap
  let U : Packet7C3MarkedWeight m := ⟨E W.ordinary, E W.left, E W.right, E W.mixed⟩
  have hExp : substitute (expTrunc V) = expTrunc (substitute V) := by
    simp only [expTrunc, map_sum, map_smul, map_pow]
  have hEval (X : Alg m) : scalarPart (E (partialWick C (substitute X))) =
      scalarPart (partialWick (C + D) (substitute X)) :=
    packet7C3WardPartialWick_convolution_scalar C D X
  have h₀ : scalarPart U.ordinary = scalarPart Q.ordinary := by
    simpa only [U, Q, W, packet7C3IntegrateMarks, hExp] using hEval (expTrunc V)
  have h₁ : scalarPart U.left = scalarPart Q.left := by
    simpa only [U, Q, W, packet7C3IntegrateMarks, map_mul, hExp] using hEval (expTrunc V * A.1)
  have h₂ : scalarPart U.right = scalarPart Q.right := by
    simpa only [U, Q, W, packet7C3IntegrateMarks, map_mul, hExp] using hEval (expTrunc V * A.2.1)
  have h₁₂ : scalarPart U.mixed = scalarPart Q.mixed := by
    simpa only [U, Q, W, packet7C3IntegrateMarks, map_mul, map_add, hExp] using
      hEval (expTrunc V * (A.2.2 + A.1 * A.2.1))
  have he := U.scalarPart_mixedLog_eq_of_sharedFactor Q 1 one_ne_zero hQ
    (by simpa using h₀) (by simpa using h₁) (by simpa using h₂) (by simpa using h₁₂)
  exact he.symm.trans (packet7C3MixedLog_eq_weightScalar_add_integrateNormalized D W hW hT)

private theorem ward_rescaleEven_one (m : ℕ) : rescaleEven (m := m) 1 = LinearMap.id := by
  apply (basis m).ext
  intro S
  simp [rescaleEven]

/-- If the kinetic ratio at this stop is zero, the split holds on the
actual selected C.3 history with its two labelled Fourier profiles. -/
theorem packet7C3WardTestedTerminal_step_of_zeroRatio
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (ω₁ ω₂ : ℤˣ)
    (a₁ a₂ : (ℤ × ℤ) → ℂ) (j : ℕ) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let A := packet7C3WardAbsorbedMarks G g L ω₁ ω₂ a₁ a₂
    let W := packet7C3WardAbsorbedWeight G g L j (A j)
    let T k := packet7C3IntegrateMarks (packet7C3RetainedCovariance G L k) (V k L) (A k)
    P.scalarRatio (limitLocalValues c (V j)) = 0 →
      scalarPart W.ordinary ≠ 0 → scalarPart (T j).ordinary ≠ 0 →
      scalarPart (T (j+1)).ordinary ≠ 0 →
      packet7C3WardTestedTerminalScalar G g L ω₁ ω₂ a₁ a₂ j =
        packet7C3WardTestedShellScalar G g L ω₁ ω₂ a₁ a₂ j +
          packet7C3WardTestedTerminalScalar G g L ω₁ ω₂ a₁ a₂ (j+1) := by
  intro P c V A W T hz hW hT hT'
  let C := P.shellCovariance c L j 0
  let D := packet7C3RetainedCovariance G L (j+1)
  have hW' : W = packet7C3IntegrateMarks C (V j L) (A j) := by
    change packet7C3IntegrateMarks (P.shellCovariance c L j (P.scalarRatio (limitLocalValues c (V j))))
      (gmt20NativeShellInput P c L (P.scalarRatio (limitLocalValues c (V j))) (V j L))
      (rescaleEven (1 + P.scalarRatio (limitLocalValues c (V j)))⁻¹ (A j).1,
        rescaleEven (1 + P.scalarRatio (limitLocalValues c (V j)))⁻¹ (A j).2.1,
        rescaleEven (1 + P.scalarRatio (limitLocalValues c (V j)))⁻¹ (A j).2.2) = _
    have hzero : localQuadratic c L (fun _ => 0) (fun _ => (0, 0)) = 0 := by
      simp [localQuadratic]
    simp only [hz, gmt20NativeShellInput, zero_mul, neg_zero, hzero, sub_zero,
      add_zero, inv_one, ward_rescaleEven_one, LinearMap.id_apply, C]
  have hTNext : T (j+1) = packet7C3IntegrateMarks D (logNormalized W.ordinary) W.normalizedMarks := by
    change packet7C3IntegrateMarks D (V (j+1) L) (A (j+1)) =
      packet7C3IntegrateMarks D (logNormalized W.ordinary) W.normalizedMarks
    rw [packet7C3WardAbsorbedWeight_ordinary G g L j (A j)]
    rfl
  have hC : C + D = packet7C3RetainedCovariance G L j := by
    funext i
    let a := (irEquiv c L).symm i
    let q := adaptedMode L a.1.val
    let d := P.dispersion a.2 (P.modeMomentum L a.1.val)
    change (L : ℂ)^2 * P.absorbedShell c j 0 q / d +
      (L : ℂ)^2 * (P.irCutoff c (j+1) q : ℂ) / d =
        (L : ℂ)^2 * (P.irCutoff c j q : ℂ) / d
    have h := packet7C3AbsorbedShell_add_retained P c j 0 q (by simp)
    simp only [zero_mul, add_zero, mul_one, div_one] at h
    rw [← add_div, ← mul_add, h]
  change scalarPart (T j).mixedLog = scalarPart W.mixedLog + scalarPart (T (j+1)).mixedLog
  rw [hTNext, hW'] at hT' ⊢
  rw [hW'] at hW
  have h := packet7C3WardIntegrateMarks_mixedLog_add_of_guards C D (V j L) (A j) hW hT'
  rw [hC] at h
  exact h hT

end TiltedIsing.Impl.Reference
