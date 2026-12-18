-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldMaskedAbsorbedWord
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSelectedCumulant

/-! # Pullback of the finite section Gaussian on the native mask -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge PowerSeries Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- If the finite section lift maps the masked primitive activity to
the selected plane activity, the principal covariance is the pullback
of the absorbed plane covariance, and the receiving map is its
composition with the same lift. This equality uses the formal log,
so it holds in each order, before any receiving test or projection. -/
theorem physicalT3_uvMaskedAbsorbedLog_eq_plane_of_activityLift
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (U : Finset (UVNativeFieldEndpoint T))
    {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (B W : Fin (Fintype.card X[T]) → Fin n → ℂ)
    (L : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m) (Y : Algebra n) (k : ℕ) :
    let f := firstStepGaussianLinearGeneratorMap B W
    let A := torusFirstStepProjectSources T (∅ : Finset CoefficientRgEdge) 0
    let V := ∑ p : U, physicalTorusOuterSiteInput F β ξ hT cut y A p.val
    let principal := Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * W j b
    ExteriorAlgebra.map f V = Y →
    physicalT3OuterLogOrderAtInputs F β ξ hT cut y
        (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) U principal (L.comp f) k =
      firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries ((externalCovarianceFunctional C).comp
          (ExteriorAlgebra.map (LinearMap.id.prod L)).toLinearMap) Y) k := by
  intro f A V principal hY
  have hComm :
      (f.prodMap (LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m)).comp
          (LinearMap.id.prod (L.comp f)) = (LinearMap.id.prod L).comp f := by
    apply LinearMap.ext
    intro x
    rfl
  have hMoment : firstSourceExternalMomentSeries ((externalCovarianceFunctional principal).comp
          (ExteriorAlgebra.map (LinearMap.id.prod (L.comp f))).toLinearMap) V =
      firstSourceExternalMomentSeries ((externalCovarianceFunctional C).comp
          (ExteriorAlgebra.map (LinearMap.id.prod L)).toLinearMap) Y := by
    apply PowerSeries.ext
    intro j
    simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply]
    congr 1
    have h := externalCovarianceFunctional_colourLinear_naturality C B W
      (LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m)
      (ExteriorAlgebra.map (LinearMap.id.prod (L.comp f)) (V^j))
    change externalCovarianceFunctional C
      (ExteriorAlgebra.map (f.prodMap LinearMap.id)
        (ExteriorAlgebra.map (LinearMap.id.prod (L.comp f)) (V^j))) =
      ExteriorAlgebra.map LinearMap.id
        (externalCovarianceFunctional principal
          (ExteriorAlgebra.map (LinearMap.id.prod (L.comp f)) (V^j))) at h
    rw [ExteriorAlgebra.map_id, AlgHom.id_apply, ← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map, hComm, ← ExteriorAlgebra.map_comp_map,
      AlgHom.comp_apply, map_pow, hY] at h
    exact h.symm
  exact congrArg (fun M => firstSourceOrdinaryLogCoefficient M k) hMoment

/-- A matched planar section reads as a sum on the original native
owner mask at every positive order and at the supplied ordered receiving
word. The principal covariance and each receiving column use the same
colour-linear lift. -/
theorem physicalT3_uvPlaneSection_word_eq_maskedPrincipal_of_activityLift
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (U : Finset (UVNativeFieldEndpoint T))
    {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (B W : Fin (Fintype.card X[T]) → Fin n → ℂ)
    {V : Finset Pt} {m d : ℕ} (ix : Fin m ≃ JetLeg × V)
    (L : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m) (Y : Algebra n)
    (slot : Fin (2*m)) (k : ℕ) (word : Fin d → JetLeg × V) :
    let f := firstStepGaussianLinearGeneratorMap B W
    let A := torusFirstStepProjectSources T (∅ : Finset CoefficientRgEdge) 0
    let X := ∑ p : U, physicalTorusOuterSiteInput F β ξ hT cut y A p.val
    let principal := Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * W j b
    let H := UVNativeFieldHistory T k
    let : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
    let test := (uvFieldSectionCoefficientTest word).comp
      (ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (uvResidualSectionSlot ix))).toLinearMap
    let b (h : H) := physicalT3OuterAllocatedBBFFactor F β ξ hT cut y principal
      (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0
    let receive (h : H) (j : Fin (physicalT3OuterEmittedDegree h.val)) (u : JetLeg × V) :=
      L (f (physicalTorusOuterWordVector (physicalT3OuterEmittingLabel h.val j)))
        (uvResidualSectionSlot ix u)
    ExteriorAlgebra.map f X = Y →
    test (firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries ((externalCovarianceFunctional C).comp
          (ExteriorAlgebra.map (LinearMap.id.prod L)).toLinearMap) Y) (k+1)) =
      ∑ h ∈ Finset.univ.filter (fun h : H => ∀ v, h.val.1 v ∈ U),
        if e : d = physicalT3OuterEmittedDegree h.val then
          ∑ σ : Equiv.Perm (Fin d), (b h * (σ.sign : ℂ)) *
            ∏ j, receive h (Fin.cast e (σ j)) (word j)
        else 0 := by
  intro f A X principal H hFintype test b receive hLift
  let : Fintype H := hFintype
  have hLog := physicalT3_uvMaskedAbsorbedLog_eq_plane_of_activityLift
    F β ξ hT cut y U C B W L Y (k+1) hLift
  have hWord := physicalT3_uvMaskedAbsorbedLog_word_eq_historySum
    F β ξ hT cut y U ix principal (L.comp f) slot k word
  exact (congrArg test hLog.symm).trans hWord

end TiltedIsing.Impl.RG.Packet3
