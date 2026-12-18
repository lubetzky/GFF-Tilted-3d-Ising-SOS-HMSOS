-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarSectionAbsorbedImages
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterPrincipal
import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm

/-! # The zero-source primitive activity and its planar mask complement -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- On the selected member the lifted torus primitive scalar is the
independent planar primitive scalar at zero source. Free endpoints
vanish in both conventions. -/
theorem physicalT3_uvPlanarPrimitiveAmplitude_eq_on_member
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (T : RGTorusShape) (e : Fin 2 → CoefficientRgEdge)
    (p : TorusFirstTreesPlanarInput) :
    physicalTorusOuterPlanarAmplitude F β ξ T (P.cut i)
        (torusFirstStepProjectSources T (∅ : Finset CoefficientRgEdge) 0) p =
      vacuumPlanarWindowAmplitude F β ξ (P.K i).weights e 0 p := by
  classical
  have hw : (P.cut i).cutoff.weights = (P.K i).weights := by
    rw [P.cut_eq i, P.weight_eq i]
    rfl
  have hz : torusFirstStepProjectSources T (∅ : Finset CoefficientRgEdge) 0 = 0 := by
    funext edge
    simp [torusFirstStepProjectSources]
  rw [hz]
  cases p <;>
    simp [physicalTorusOuterPlanarAmplitude, hw, physicalTorusOuterLiftedSourceFactor,
      rgPlanarPatternSourceMultiplier, vacuumPlanarWindowAmplitude]

private theorem uvField_sum_primitiveTuples_eq_filter
    {I A : Type*} [Fintype I] [AddCommMonoid A]
    (keep : I → Prop) [DecidablePred keep] (k : ℕ) (f : (Fin k → I) → A) :
    (∑ p : Fin k → {i // keep i}, f (Subtype.val ∘ p)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin k → I => ∀ v, keep (p v)), f p := by
  classical
  apply Finset.sum_bij (fun p _ => Subtype.val ∘ p)
  · intro p _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => (p v).property⟩
  · intro p _ q _ h
    exact funext fun v => Subtype.ext (congrFun h v)
  · intro p hp
    exact ⟨fun v => ⟨p v, (Finset.mem_filter.mp hp).2 v⟩, Finset.mem_univ _, rfl⟩
  · intro p _
    rfl

private theorem uvField_gaussianLog_sub_eq_tupleExit
    {I : Type*} [Fintype I] {n m : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (Y : I → GaussianExternalAlgebra n m)
    (keep : I → Prop) [DecidablePred keep] (k : ℕ) :
    let log (Z : GaussianExternalAlgebra n m) := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (externalCovarianceFunctional C) Z) k
    let row (p : Fin k → I) :=
      ((k.factorial : ℂ)⁻¹) • gaussianCovarianceJointCumulant C (fun v => Y (p v))
    log (∑ p : I, Y p) - log (∑ p : {p : I // keep p}, Y p.val) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin k → I => ¬ ∀ v, keep (p v)), row p := by
  intro log row
  have hFull : log (∑ p : I, Y p) = ∑ p : Fin k → I, row p :=
    (firstSourceGaussianTupleCumulant_log_coefficient C Y).symm
  have hKeep : log (∑ p : {p : I // keep p}, Y p.val) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin k → I => ∀ v, keep (p v)), row p := by
    calc
      _ = ∑ p : Fin k → {p : I // keep p}, row (Subtype.val ∘ p) :=
        (firstSourceGaussianTupleCumulant_log_coefficient C (Y ∘ Subtype.val)).symm
      _ = _ := uvField_sum_primitiveTuples_eq_filter keep k row
  rw [hFull, hKeep]
  apply sub_eq_of_eq_add
  rw [add_comm]
  exact (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun p : Fin k → I => ∀ v, keep (p v)) row).symm

private theorem uvField_absorbedMoment_map {n m : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ)
    (M : Algebra n →ₐ[ℂ] GaussianExternalAlgebra n m) (Y : Algebra n) :
    firstSourceExternalMomentSeries ((externalCovarianceFunctional C).comp M.toLinearMap) Y =
      firstSourceExternalMomentSeries (externalCovarianceFunctional C) (M Y) := by
  apply PowerSeries.ext
  intro j
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, map_pow]

/-- On the actual independent planar endpoint window the full absorbed
logarithm minus the matched primitive mask sums exactly the tuples
with an omitted owner. The covariance and receiving map are common to
both sums, and repeated owners retain the single connected factorial. -/
theorem physicalT3_uvPlanarPrimitiveMask_log_sub_eq_exit
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (e : Fin 2 → CoefficientRgEdge)
    (patch : Finset HexVertex) (keep : TorusFirstTreesPlanarInput → Prop) [DecidablePred keep]
    {n m : ℕ} (loc : HexVertex → Fin n) (C : Matrix (Fin n) (Fin n) ℂ)
    (L : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m) (k : ℕ) :
    let I := ↥(vacuumPlanarWindowInputs patch)
    let M := ExteriorAlgebra.map (LinearMap.id.prod L)
    let X (p : I) := vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude F β ξ w e 0) p.val
    let E := (externalCovarianceFunctional C).comp M.toLinearMap
    let log (Y : Algebra n) := firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries E Y) k
    log (∑ p : I, X p) - log (∑ p : {p : I // keep p.val}, X p.val) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin k → I => ¬ ∀ v, keep (p v).val),
        ((k.factorial : ℂ)⁻¹) • gaussianCovarianceJointCumulant C (fun v => M (X (p v))) := by
  intro I M X E log
  have hLog (Y : Algebra n) : log Y = firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (externalCovarianceFunctional C) (M Y)) k :=
    congrArg (firstSourceOrdinaryLogCoefficient · k) (uvField_absorbedMoment_map C M Y)
  rw [hLog, hLog, map_sum, map_sum]
  exact uvField_gaussianLog_sub_eq_tupleExit C (fun p : I => M (X p)) (fun p => keep p.val) k

end TiltedIsing.Impl.RG.Packet3
