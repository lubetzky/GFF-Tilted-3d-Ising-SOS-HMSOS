-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldSiteWave
import Mathlib.Tactic

/-! # The absorbed emitted columns for an entire finite site window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped Topology

/-- The absorbed maps on the windows share the same section inverse as
the one-site map. Each physical column therefore has the bare wave
limit with its original reciprocal colour units. -/
theorem vacuumPlanarSpatial_cutoffOneEmittedColumn_tendsto
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C)
    (hF : S.family.source.chart = kasteleynFamilyChart D.weights)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ C.scale)
    (hboundary : 2*C.scale < firstIntegrationBoundaryScale D.weights)
    (hsep : 6*C.scale < ‖liquidRootPlus D.weights - liquidRootMinus D.weights‖)
    (hprofile : ∀ k, D.externalMultiplier S.member k =
      firstStepFamilyPeriodicExternal D.weights firstParametersProfile.toFun (2*C.scale) k)
    {M κ Ci Cg Cp Ci' Cg' Cp' : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    (hShell : VacuumPlanarSelectedShellBudgets O κ Ci Cg Cp Ci' Cg' Cp')
    (n : Finset Pt → ℕ) (ix : (V : Finset Pt) → Fin (n V) ≃ JetLeg × V)
    {d : ℕ} (sites : Fin d → HexCoord) (j : Fin d) (colour : Bool) :
    let P := sourceFastSetup S.family S.member
    let A := physicalNativeShellChart (movingNativeChart O)
    let s (i : Fin d) := torusFirstStepModeCoordinates (sites i)
    let a : ℂ := Real.sqrt C.scale
    let N : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let f := lastModeFourierNormalization T
    let g := torusFirstStepModeGauge G.twist
    let r := a*N⁻¹ / (-(f⁻¹*g))
    let b V := vacuumPlanarSpatial_sectionLiftWeights V (ix V) O.shell.p 0
      (fun i y => a * D.externalKernel S.member (s i-y.val))
    let w V := vacuumPlanarSpatial_sectionLiftWeights V (ix V) O.shell.p 1
      (fun i y => a⁻¹ * D.externalKernel S.member (y.val-s i))
    let L V := firstStepGaussianLinearGeneratorMap (b V) (w V)
    let J V := vacuumPlanarSpatial_windowCompensator P V (ix V)
    let H V := vacuumPlanarSpatial_sectionCutoffMatrix O 1 V (ix V)
    let U V := 1 + (J V).transpose * H V
    let B V := 1 + H V * (J V).transpose
    let R V := firstStepGaussianLinearGeneratorMap
      ((B V)⁻¹ : Matrix (Fin (n V)) (Fin (n V)) ℂ)
      ((U V).transpose⁻¹ : Matrix (Fin (n V)) (Fin (n V)) ℂ)
    let emit V := (G.projection A 1).comp (vacuumPlanarSpatial_gridEmit G O V (ix V))
    Tendsto (fun V : Finset Pt =>
      ((emit V).comp ((R V).comp (L V)))
        (if colour then whiteVector j else blackVector j))
      atTop (𝓝 ((if colour then r⁻¹ else r) • physicalFieldBarePlanarRetainedWave G S O 1 (sites j,colour))) := by
  intro P A s a N f g r b w L J H U B R emit
  let x : HexVertex := (sites j,colour)
  have h := vacuumPlanarSpatial_cutoffOneEmittedSiteWave_tendsto G S O hO D
    hF hscale hboundary hsep hprofile hM hShell n ix x
  let b₁ V := vacuumPlanarSpatial_sectionLiftWeights V (ix V) O.shell.p 0
    (fun (_ : Fin 1) y => a * D.externalKernel S.member (s j-y.val))
  let w₁ V := vacuumPlanarSpatial_sectionLiftWeights V (ix V) O.shell.p 1
    (fun (_ : Fin 1) y => a⁻¹ * D.externalKernel S.member (y.val-s j))
  let L₁ V := firstStepGaussianLinearGeneratorMap (b₁ V) (w₁ V)
  change Tendsto (fun V : Finset Pt => ((emit V).comp ((R V).comp (L₁ V)))
    (if colour then whiteVector (0 : Fin 1) else blackVector (0 : Fin 1))) atTop
    (𝓝 ((if colour then r⁻¹ else r) • physicalFieldBarePlanarRetainedWave G S O 1 x)) at h
  refine h.congr' (Eventually.of_forall (fun V => ?_))
  simp only [LinearMap.comp_apply]
  apply congrArg (fun y => emit V (R V y))
  cases colour
  · simp only [Bool.false_eq_true, ite_false, L₁, L, firstStepGaussianLinearGeneratorMap_black]
    exact Finset.sum_congr rfl (fun _ _ => rfl)
  · simp only [ite_true, L₁, L, firstStepGaussianLinearGeneratorMap_white]
    exact Finset.sum_congr rfl (fun _ _ => rfl)

/-- Convergence on the black and white coordinate vectors determines the
emitted generator map on the entire fixed finite site algebra. -/
theorem vacuumPlanarSpatial_emittedMap_tendsto_of_columns
    {J : Type*} {l : Filter J} {n d : ℕ}
    (emit : J → GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (b w : Fin n → GeneratorSpace d)
    (hb : ∀ i, Tendsto (fun j => emit j (blackVector i)) l (𝓝 (b i)))
    (hw : ∀ i, Tendsto (fun j => emit j (whiteVector i)) l (𝓝 (w i))) :
    ∃ E : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d,
      (∀ i, E (blackVector i) = b i) ∧ (∀ i, E (whiteVector i) = w i) ∧
      ∀ a, Tendsto (fun j => emit j a) l (𝓝 (E a)) := by
  let B := Pi.basisFun ℂ (Fin (2*n))
  let value (i : Fin (2*n)) := if h : i.val < n then b ⟨i.val,h⟩ else w ⟨i.val-n,by omega⟩
  let E : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d := B.constr ℂ value
  have hBasis (i : Fin (2*n)) : E (B i) = value i := Module.Basis.constr_basis ..
  have hbasis (i : Fin n) : B ⟨i.val, by omega⟩ = blackVector i := by
    rw [Pi.basisFun_apply]
    rfl
  have hwbasis (i : Fin n) : B ⟨n+i.val, by omega⟩ = whiteVector i := by
    rw [Pi.basisFun_apply]
    rfl
  have eb (i : Fin n) : E (blackVector i) = b i := by
    rw [← hbasis, hBasis]
    simp [value, i.isLt]
  have ew (i : Fin n) : E (whiteVector i) = w i := by
    rw [← hwbasis, hBasis]
    simp [value]
  have hColumns (i : Fin (2*n)) : Tendsto (fun j => emit j (B i)) l (𝓝 (E (B i))) := by
    by_cases hi : i.val < n
    · let v : Fin n := ⟨i.val,hi⟩
      have he : B i = blackVector v := hbasis v
      rw [he,eb]
      exact hb v
    · let v : Fin n := ⟨i.val-n,by omega⟩
      have hi' : (⟨n+v.val, by omega⟩ : Fin (2*n)) = i := Fin.ext (by dsimp [v]; omega)
      have he : B i = whiteVector v := hi' ▸ hwbasis v
      rw [he, ew]
      exact hw v
  refine ⟨E, eb, ew, fun a => ?_⟩
  have hEval (U : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) :
      U a = ∑ i, B.repr a i • U (B i) := by
    conv_lhs => rw [← B.sum_repr a]
    simp only [map_sum,map_smul]
  simp only [hEval]
  exact tendsto_finsetSum Finset.univ (fun i _ => (hColumns i).const_smul _)

end TiltedIsing.Impl.RG.Packet3

