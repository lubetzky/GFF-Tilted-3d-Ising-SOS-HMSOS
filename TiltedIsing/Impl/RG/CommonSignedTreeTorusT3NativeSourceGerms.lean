-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceScalar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVAnalytic
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVAnalytic

/-! # Finite-source analytic germs on the actual native stop -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach Topology

noncomputable section

local instance nativeSourceGermRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

local instance nativeSourceGermSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

private theorem exteriorMap_analyticAt {E : Finset CoefficientRgEdge} {n d : ℕ}
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    {f : CoefficientRgFiniteSource E → Algebra n} {X : CoefficientRgFiniteSource E}
    (hf : AnalyticAt ℂ f X) :
    AnalyticAt ℂ (fun Y => ExteriorAlgebra.map ψ (f Y)) X :=
  ((ExteriorAlgebra.map ψ).toLinearMap.toContinuousLinearMap.analyticAt _).comp hf

private theorem shellMoment_analyticAt {E : Finset CoefficientRgEdge} {n m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ)
    (ξ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    {f : CoefficientRgFiniteSource E → Algebra n} {X : CoefficientRgFiniteSource E}
    (hf : AnalyticAt ℂ f X) :
    AnalyticAt ℂ (fun Y => finiteVolumeShellMoment C ξ ψ (f Y)) X := by
  let L : Algebra n →L[ℂ] Algebra d :=
    ((externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (ξ.prod ψ)).toLinearMap).toContinuousLinearMap
  exact (L.analyticAt _).comp hf

/-- The native regular moment is analytic in the sources at every fixed
depth. All covariances and changes of field units use the zero-source
history, so no vacuum division enters this statement. -/
theorem physicalT3_regularMoment_analyticAt
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    {E : Finset CoefficientRgEdge} {UV : CoefficientRgFiniteSource E → Algebra G.modes}
    {X : CoefficientRgFiniteSource E} (hUV : AnalyticAt ℂ UV X) (j : ℕ) :
    AnalyticAt ℂ (fun Y => physicalT3RegularMoment G A u (UV Y) j) X := by
  induction j with
  | zero => exact hUV
  | succ j ih =>
    cases j with
    | zero => exact physicalTorusFirstShellMoment_analyticAt G A ((u 0).1 0).1 hUV
    | succ j =>
      simp only [physicalT3RegularMoment.eq_3]
      exact shellMoment_analyticAt _ _ _ (exteriorMap_analyticAt _ (ih.fun_mul analyticAt_const))

/-- The stopped polynomial is analytic even when a retained eigenvalue
vanishes, since the terminal map only multiplies by its bare bilinear. -/
theorem physicalT3_nativeStoppedPolynomial_analyticAt
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (J : ℕ) (selected : Fin 2 → Fin G.modes)
    {E : Finset CoefficientRgEdge} {UV : CoefficientRgFiniteSource E → Algebra G.modes}
    {X : CoefficientRgFiniteSource E} (hUV : AnalyticAt ℂ UV X) :
    AnalyticAt ℂ (fun Y => physicalT3NativeStoppedPolynomial G A u J selected (UV Y)) X := by
  unfold physicalT3NativeStoppedPolynomial physicalT3TerminalPolynomial
  dsimp only
  exact exteriorMap_analyticAt _
    ((shellMoment_analyticAt _ _ _
      (exteriorMap_analyticAt _
        ((physicalT3_regularMoment_analyticAt G A u hUV J).fun_mul analyticAt_const))).fun_mul
      analyticAt_const)

private theorem nativeSourceScalarIncrement_analyticAt
    {E : Finset CoefficientRgEdge} {a b : CoefficientRgFiniteSource E → ℂ}
    (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    (ha₀ : a 0 ≠ 0) (hb₀ : b 0 ≠ 0) :
    AnalyticAt ℂ (fun X => physicalT3NativeSourceScalarIncrement (a 0) (a X) (b 0) (b X)) 0 := by
  have hd := div_ne_zero hb₀ ha₀
  exact ((hb.div ha ha₀).div_const (c := b 0 / a 0)).clog (by simp [div_self hd])

/-- The actual finite-source UV logarithm and all incremental scalar
logarithms have analytic germs at zero, on the same native stop as the
signed Berezin identity. The finitely many augmentations stay nonzero on
a common neighborhood for this particular grid and prefix.
This supplies the analytic germs for the Taylor readouts of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalT3_nativeSourceScalarGerms_of_zeroVacua
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (J : ℕ) (selected : Fin 2 → Fin G.modes)
    {E : Finset CoefficientRgEdge} {UV : CoefficientRgFiniteSource E → Algebra G.modes}
    (hUV : AnalyticAt ℂ UV 0) :
    let a j X := grassmannScalarPart G.modes (physicalT3RegularMoment G A u (UV X) j)
    let b X := grassmannScalarPart 2 (physicalT3NativeStoppedPolynomial G A u J selected (UV X))
    (∀ j ≤ J, a j 0 ≠ 0) → b 0 ≠ 0 →
    (∀ᶠ X in 𝓝 0, (∀ j ≤ J, a j X ≠ 0) ∧ b X ≠ 0) ∧
    AnalyticAt ℂ (fun X => Complex.log (a 0 X / a 0 0)) 0 ∧
    (∀ j < J, AnalyticAt ℂ (fun X =>
      physicalT3NativeSourceScalarIncrement (a j 0) (a j X) (a (j+1) 0) (a (j+1) X)) 0) ∧
    AnalyticAt ℂ (fun X =>
      physicalT3NativeSourceScalarIncrement (a J 0) (a J X) (b 0) (b X)) 0 := by
  intro a b ha₀ hb₀
  have ha (j : ℕ) : AnalyticAt ℂ (a j) 0 :=
    ((grassmannScalarPart G.modes).toContinuousLinearMap.analyticAt _).comp
      (physicalT3_regularMoment_analyticAt G A u hUV j)
  have hb : AnalyticAt ℂ b 0 :=
    ((grassmannScalarPart 2).toContinuousLinearMap.analyticAt _).comp
      (physicalT3_nativeStoppedPolynomial_analyticAt G A u J selected hUV)
  have hgood (j : Fin (J + 1)) : ∀ᶠ X in 𝓝 0, a j X ≠ 0 :=
    (ha j).continuousAt.eventually_ne (ha₀ j (Nat.le_of_lt_succ j.isLt))
  have ha' : ∀ᶠ X in 𝓝 0, ∀ j ≤ J, a j X ≠ 0 := by
    filter_upwards [Filter.eventually_all.mpr hgood] with X hX j hj
    exact hX ⟨j, Nat.lt_succ_of_le hj⟩
  have ha00 := ha₀ 0 (Nat.zero_le J)
  refine ⟨ha'.and (hb.continuousAt.eventually_ne hb₀), ?_, ?_, ?_⟩
  · exact ((ha 0).div_const (c := a 0 0)).clog (by simp [div_self ha00])
  · exact fun j hj => nativeSourceScalarIncrement_analyticAt (ha j) (ha (j+1))
      (ha₀ j hj.le) (ha₀ (j+1) (Nat.succ_le_of_lt hj))
  · exact nativeSourceScalarIncrement_analyticAt (ha J) hb (ha₀ J le_rfl) hb₀

/-- The connected terminal difference has analytic source Taylor coefficients
on the actual stopped polynomial whenever its zero-source augmentation
is nonzero. This assertion uses no inverse retained eigenvalue. -/
theorem physicalT3_nativeStoppedMixed_analyticAt_of_zeroVacuum
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (J : ℕ) (selected : Fin 2 → Fin G.modes)
    {E : Finset CoefficientRgEdge} {UV : CoefficientRgFiniteSource E → Algebra G.modes}
    (hUV : AnalyticAt ℂ UV 0) :
    let W X := physicalT3NativeStoppedPolynomial G A u J selected (UV X)
    let b X := grassmannScalarPart 2 (W X)
    let connected X := finiteVolumeConnectedInteraction ((b X)⁻¹ • W X)
    b 0 ≠ 0 → AnalyticAt ℂ (fun X => connected X - connected 0) 0 := by
  intro W b connected hb
  have hW : AnalyticAt ℂ W 0 := physicalT3_nativeStoppedPolynomial_analyticAt G A u J selected hUV
  have hB : AnalyticAt ℂ b 0 :=
    ((grassmannScalarPart 2).toContinuousLinearMap.analyticAt _).comp hW
  let lift := (Algebra.linearMap ℂ (Algebra 2)).toContinuousLinearMap
  have hNorm : AnalyticAt ℂ (fun X => (b X)⁻¹ • W X) 0 := by
    refine (((lift.analyticAt _).comp (hB.inv hb)).fun_mul hW).congr
      (Eventually.of_forall fun X => ?_)
    change algebraMap ℂ (Algebra 2) (b X)⁻¹ * W X = _
    exact (Algebra.smul_def _ _).symm
  exact (finiteVolumeConnectedInteraction_analyticAt hNorm).fun_sub analyticAt_const

end

end TiltedIsing.Impl.RG.Packet3
