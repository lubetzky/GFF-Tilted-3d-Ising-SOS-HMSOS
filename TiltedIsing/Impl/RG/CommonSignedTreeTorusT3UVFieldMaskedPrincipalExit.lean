-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldMaskedPlaneTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarPrimitiveExit

/-! # The principal readback with its signed independent-plane exit -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The masked principal log on the original native owners equals the
full independent planar log plus the signed plane exit. An omitted
planar tuple enters the exit with a minus sign. The equality on
primitive insertions is stated before Gaussian contraction and is
sufficient for all positive orders and receiving degrees on this
section. -/
theorem physicalT3_uvMaskedPrincipal_log_eq_plane_add_exit_of_primitiveLift
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (U : Finset (UVNativeFieldEndpoint T))
    (w : LiquidHoneycombWeights) (e : Fin 2 → CoefficientRgEdge)
    (patch : Finset HexVertex) (keep : TorusFirstTreesPlanarInput → Prop) [DecidablePred keep]
    {n m : ℕ} (loc : HexVertex → Fin n) (C : Matrix (Fin n) (Fin n) ℂ)
    (B W : Fin (Fintype.card X[T]) → Fin n → ℂ)
    (L : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m) (k : ℕ) :
    let I := ↥(vacuumPlanarWindowInputs patch)
    let M := ExteriorAlgebra.map (LinearMap.id.prod L)
    let Y (p : I) := vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude F β ξ w e 0) p.val
    let log (Z : Algebra n) := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries ((externalCovarianceFunctional C).comp M.toLinearMap) Z) k
    let f := firstStepGaussianLinearGeneratorMap B W
    let A := torusFirstStepProjectSources T (∅ : Finset CoefficientRgEdge) 0
    let principal := Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * W j b
    let exit := -(∑ p ∈ Finset.univ.filter (fun p : Fin k → I => ¬ ∀ v, keep (p v).val),
        ((k.factorial : ℂ)⁻¹) • gaussianCovarianceJointCumulant C (fun v => M (Y (p v))))
    ∀ matchOwner : ↥U ≃ {p : I // keep p.val},
      (∀ p : U, ExteriorAlgebra.map f (physicalTorusOuterSiteInput F β ξ hT cut y A p.val) =
        Y (matchOwner p).val) →
      physicalT3OuterLogOrderAtInputs F β ξ hT cut y
        (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) U principal (L.comp f) k =
      log (∑ p : I, Y p) + exit := by
  intro I M Y log f A principal exit matchOwner hPrimitive
  let Z := ∑ p : {p : I // keep p.val}, Y p.val
  let V (p : U) := physicalTorusOuterSiteInput F β ξ hT cut y A p.val
  have hLift : ExteriorAlgebra.map f (∑ p : U, V p) = Z := by
    rw [map_sum]
    calc
      _ = ∑ p : U, Y (matchOwner p).val := Finset.sum_congr rfl (fun p _ => hPrimitive p)
      _ = Z := matchOwner.sum_comp (fun p : {p : I // keep p.val} => Y p.val)
  have hPrincipal :=
    physicalT3_uvMaskedAbsorbedLog_eq_plane_of_activityLift F β ξ hT cut y U C B W L Z k hLift
  have hExit : log (∑ p : I, Y p) - log Z = -exit := by
    dsimp only [exit]
    rw [neg_neg]
    exact physicalT3_uvPlanarPrimitiveMask_log_sub_eq_exit F β ξ w e patch keep loc C L k
  refine hPrincipal.trans (show log Z = log (∑ p : I, Y p) + exit from ?_)
  rw [sub_eq_iff_eq_add.mp hExit]
  abel

end TiltedIsing.Impl.RG.Packet3
