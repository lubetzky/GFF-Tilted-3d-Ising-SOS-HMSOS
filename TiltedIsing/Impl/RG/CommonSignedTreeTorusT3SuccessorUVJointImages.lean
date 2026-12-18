-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorMaskedGaussianUVSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVImageWords
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterAllocations
import Mathlib.Tactic

/-! # Finite joint windows for the outgoing UV images -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T))
local notation "J[" T "," E "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- Evaluate one outgoing image through the signed lift and physical
transport at its original site. This singleton window concerns only
the outgoing convolution. -/
theorem uvRetainedImageMap_single_image
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (j : Fin 2)
    (o : Q[T] → HexCoord) {F : Fin (2 * d) → Finset Γ[T]}
    (p : Fin (Fintype.card Q[T]) × Fin 2) (u : Fin (2 * G.modes))
    (a : UVOutgoingImageAddress F) :
    uvRetainedImageMap G S O cut r out j o
        (fun l => if l = a.1 then {a.2.val} else ∅)
        (physicalTorusOuterWordVector p) u =
      uvRetainedImageEntry G S O cut r out j o p u a := by
  let z := physicalTorusOuterOutgoingImage cut G.twist r p.2
    (o (rgBerezinCoordinateIndex T p.1)) (o (out a.1).1, (out a.1).2) a.2.val
  have hLift : uvOutgoingImageLift cut G.twist r out o
      (fun l => if l = a.1 then {a.2.val} else ∅) (physicalTorusOuterWordVector p) =
      z • Pi.single a.1 1 := by
    funext l
    rw [uvOutgoingImageLift_wordVector]
    by_cases hl : l = a.1
    · subst l
      simp [z]
    · simp [hl]
  simp only [uvRetainedImageMap, LinearMap.comp_apply, hLift, map_smul, Pi.smul_apply,
    smul_eq_mul, uvRetainedImageEntry, z]

/-- The ordered outgoing test with a joint window on the original
site and image assignments. The window can couple different slots.
The test applies the physical linear map at each selected image
before multiplying the slot coordinates. -/
@[expose] noncomputable def uvJointOutgoingTest
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (j : Fin 2)
    (o : Q[T] → HexCoord) {F : Fin (2 * d) → Finset Γ[T]}
    {n : ℕ} (p : Fin n → Fin (Fintype.card Q[T]) × Fin 2)
    (u : Fin n → Fin (2 * G.modes))
    (window : Finset (Fin n → UVOutgoingImageAddress F)) : ℂ :=
  ∑ a ∈ window, ∏ i, uvRetainedImageMap G S O cut r out j o
    (fun l => if l = (a i).1 then {(a i).2.val} else ∅) (physicalTorusOuterWordVector (p i)) (u i)

/-- At a fixed assignment the actual projected generator gives the
original outgoing entry, with the same phase and colour. -/
theorem uvJointOutgoingTest_eq_sum_entries
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (j : Fin 2)
    (o : Q[T] → HexCoord) {F : Fin (2 * d) → Finset Γ[T]}
    {n : ℕ} (p : Fin n → Fin (Fintype.card Q[T]) × Fin 2)
    (u : Fin n → Fin (2 * G.modes))
    (window : Finset (Fin n → UVOutgoingImageAddress F)) :
    uvJointOutgoingTest G S O cut r out j o p u window =
      ∑ a ∈ window, ∏ i, uvRetainedImageEntry G S O cut r out j o (p i) (u i) (a i) := by
  simp only [uvJointOutgoingTest, uvRetainedImageMap_single_image G S O cut r out j o]

/-- A full assignment window recovers the product of finite outgoing
convolutions. This compares the two evaluators before exterior collection. -/
theorem uvJointOutgoingTest_univ
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (j : Fin 2)
    (o : Q[T] → HexCoord) (F : Fin (2 * d) → Finset Γ[T])
    {n : ℕ} (p : Fin n → Fin (Fintype.card Q[T]) × Fin 2)
    (u : Fin n → Fin (2 * G.modes)) :
    uvJointOutgoingTest G S O cut r out j o p u
        (Finset.univ : Finset (Fin n → UVOutgoingImageAddress F)) =
      ∏ i, uvRetainedImageMap G S O cut r out j o F (physicalTorusOuterWordVector (p i)) (u i) := by
  rw [uvJointOutgoingTest_eq_sum_entries]
  simp only [uvRetainedImageMap_wordVector, Fintype.prod_sum]

/-- The unit outgoing test isolates the source and Gaussian parts of
the same UV history. Both colours give one at each test coordinate. -/
@[expose] noncomputable def uvUnitOutgoingMap (n m : ℕ) :
    GeneratorSpace n →ₗ[ℂ] GeneratorSpace m :=
  (Pi.basisFun ℂ (Fin (2 * n))).constr ℂ (fun _ => fun _ => 1)

theorem uvUnitOutgoingMap_wordVector {n m : ℕ}
    (p : Fin n × Fin 2) (u : Fin (2 * m)) :
    uvUnitOutgoingMap n m (physicalTorusOuterWordVector p) u = 1 := by
  rcases p with ⟨i, c⟩
  by_cases hc : c = 0
  · subst c
    have h : whiteVector i = (Pi.basisFun ℂ (Fin (2 * n))) ⟨n + i.val, by omega⟩ := by
      rw [Pi.basisFun_apply]
      rfl
    rw [show physicalTorusOuterWordVector (i, 0) = whiteVector i by
      simp [physicalTorusOuterWordVector], h, uvUnitOutgoingMap, Module.Basis.constr_basis]
  · have hc' : c = 1 := by
      apply Fin.ext
      have hp : c.val ≠ 0 := fun hzero => hc (Fin.ext hzero)
      have hb := c.isLt
      change c.val = 1
      omega
    subst c
    have h : blackVector i = (Pi.basisFun ℂ (Fin (2 * n))) (i.castLE (by omega)) := by
      rw [Pi.basisFun_apply]
      rfl
    rw [show physicalTorusOuterWordVector (i, 1) = blackVector i by
      simp [physicalTorusOuterWordVector], h, uvUnitOutgoingMap, Module.Basis.constr_basis]

section UVHistory

variable {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
variable {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
variable (G : CoefficientRgSampledPhysicalGrid T)
variable (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
variable {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
variable (o : Q[T] → HexCoord) {images : Fin (2 * d) → Finset Γ[T]}
variable (C : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ)
variable {E : Finset CoefficientRgEdge} {k : ℕ}
variable (h : PhysicalTorusOuterHistory J[T,E] k G.modes)

/-- Pointwise UV emission with a joint finite image window. The source
factors and the selected and residual covariance channels are evaluated
on the same primitive history as in the formal Gaussian logarithm. -/
@[expose] noncomputable def uvJointEmission
    (window : Finset (Fin (physicalT3OuterEmittedDegree h) → UVOutgoingImageAddress images))
    (X : CoefficientRgFiniteSource E) : ℂ :=
  physicalT3OuterEmissionAmplitude D β ξ hT cut G.twist (torusFirstStepProjectSources T E X) C
      (uvUnitOutgoingMap _ _) h *
    uvJointOutgoingTest G S O cut r out 0 o (uvEmittingLabel h) h.2.2.2.2 window

/-- At a full joint window the pointwise UV history agrees with its
emission through the single finite convolution map. -/
theorem uvJointEmission_univ (X : CoefficientRgFiniteSource E) :
    uvJointEmission D β ξ hT cut G S O r out o C h (images := images) Finset.univ X =
      physicalT3OuterEmissionAmplitude D β ξ hT cut G.twist (torusFirstStepProjectSources T E X)
        C (uvRetainedImageMap G S O cut r out 0 o images) h := by
  rw [uvJointEmission, uvJointOutgoingTest_univ G S O cut r out 0 o images
    (uvEmittingLabel h) h.2.2.2.2]
  unfold physicalT3OuterEmissionAmplitude uvEmittingLabel outerBBFProduct
  simp only [Function.comp_apply, uvUnitOutgoingMap_wordVector, Finset.prod_const_one, mul_one]
  ac_rfl

/-- At a fixed history the joint image test is a constant multiplier
of the original analytic endpoint factors. -/
theorem uvJointEmission_analytic
    (window : Finset (Fin (physicalT3OuterEmittedDegree h) → UVOutgoingImageAddress images)) :
    AnalyticAt ℂ (uvJointEmission D β ξ hT cut G S O r out o C h window) 0 := by
  unfold uvJointEmission physicalT3OuterEmissionAmplitude outerBBFProduct
  dsimp only
  refine (((analyticAt_const.mul ?_).mul analyticAt_const).mul analyticAt_const).mul analyticAt_const
  exact Finset.univ.analyticAt_fun_prod (fun i _ =>
    outerSourceAmplitude_analyticAt D β ξ hT cut G.twist E (h.1 i) 0)

/-- The joint test commutes with source allocation at a fixed history.
In particular the connected and source factorials and the grouped
residual determinant stay in the signed native amplitude. -/
theorem uvJointEmission_readout_eq_allocatedSum
    (window : Finset (Fin (physicalT3OuterEmittedDegree h) → UVOutgoingImageAddress images))
    {m : ℕ} (w : Fin m → E) :
    coefficientRgSourceTaylorReadout (uvJointEmission D β ξ hT cut G S O r out o C h window) w =
      ∑ owner : Fin m → Fin k, ∑ a ∈ window,
        uvAllocatedImageWeight D β ξ hT G S O cut r out 0 o images C w h owner a := by
  let f (X : CoefficientRgFiniteSource E) :=
    physicalT3OuterEmissionAmplitude D β ξ hT cut G.twist
      (torusFirstStepProjectSources T E X) C (uvUnitOutgoingMap _ _) h
  let c := uvJointOutgoingTest G S O cut r out 0 o (uvEmittingLabel h) h.2.2.2.2 window
  have hf : AnalyticAt ℂ f 0 := by
    unfold f physicalT3OuterEmissionAmplitude outerBBFProduct
    dsimp only
    refine ((analyticAt_const.mul ?_).mul analyticAt_const).mul analyticAt_const
    exact Finset.univ.analyticAt_fun_prod (fun i _ =>
      outerSourceAmplitude_analyticAt D β ξ hT cut G.twist E (h.1 i) 0)
  have hRead :
      coefficientRgSourceTaylorReadout (fun X => f X * c) w =
        coefficientRgSourceTaylorReadout f w * c := by
    unfold coefficientRgSourceTaylorReadout
    rw [show (fun X => f X * c) = c • f by
      funext X; exact mul_comm _ _]
    rw [iteratedFDeriv_const_smul_apply hf.contDiffAt]
    simp only [smul_apply, smul_eq_mul]
    ring
  change coefficientRgSourceTaylorReadout (fun X => f X * c) w = _
  rw [hRead, show coefficientRgSourceTaylorReadout f w = _ from
    physicalT3OuterEmissionAmplitude_eq_allocatedSum D β ξ hT cut G.twist w C
      (uvUnitOutgoingMap _ _) h, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro owner _
  have hFactor : physicalT3OuterAllocatedAmplitude D β ξ hT cut G.twist C w
      (uvUnitOutgoingMap _ _) h owner = uvAllocatedFactor D β ξ hT cut G.twist C w h owner := by
    unfold physicalT3OuterAllocatedAmplitude uvAllocatedFactor
    simp only [Function.comp_apply, uvUnitOutgoingMap_wordVector, Finset.prod_const_one, mul_one]
  rw [hFactor, show c = _ from uvJointOutgoingTest_eq_sum_entries G S O cut r out 0 o _ _ window,
    Finset.mul_sum]
  rfl

end UVHistory

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

