-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorOrdered
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PhysicalWordReadout
import all TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridRetainedHistory
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeClassRecursion

/-! # The forward word identity at physical shell preparation -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Dimers Grassmann Lozenge Transfer Weak51

variable {T : RGTorusShape} {E : Finset CoefficientRgEdge}
variable (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
variable (V : JetKernel A.shell.p) (Z : CoefficientRgFiniteSource E → Algebra G.modes)

private theorem shellMoment_fixedByProjection {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n) (hP : P.comp P = P) (Y : Algebra n) :
    ExteriorAlgebra.map P (finiteVolumeShellMoment C LinearMap.id P Y) =
      finiteVolumeShellMoment C LinearMap.id P Y := by
  rw [← finiteVolumeShellMoment_comp_retained, hP]

/-- The positive-depth unnormalized moment is fixed by the actual
remaining-cutoff projector. -/
theorem moment_succ_fixedByProjection (k : ℕ) (X : CoefficientRgFiniteSource E) :
    ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) (k+1))
      (moment G A V Z (k+1) X) = moment G A V Z (k+1) X := by
  let P := G.projection (physicalNativeShellChart A) (k+1)
  have hP : P.comp P = P := finiteVolumeActiveModeProjection_comp _ _ (Finset.Subset.refl _)
  rw [moment]
  change ExteriorAlgebra.map P (finiteVolumeShellMoment _ LinearMap.id P _) =
    finiteVolumeShellMoment _ LinearMap.id P _
  exact shellMoment_fixedByProjection _ P hP _

/-- The compensated physical UV seed is fixed by the same incoming
native projector as the positive-depth moment. -/
theorem compensatedUVPolynomial_fixedByProjection
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (E : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource E) :
    let P := G.projection (physicalNativeShellChart (movingNativeChart O)) 0
    let Y := physicalTorusCompensatedUVPolynomial D β ξ hT G S O cut r out E X
    ExteriorAlgebra.map P Y = Y
    := by
  intro P Y
  have hP : P.comp P = P := finiteVolumeActiveModeProjection_comp _ _ (Finset.Subset.refl _)
  unfold Y physicalTorusCompensatedUVPolynomial
  exact shellMoment_fixedByProjection _ P hP _

private theorem preparedInteraction_eq_affineFieldMap
    (k : ℕ) (X : CoefficientRgFiniteSource E) :
    let z := KernelChart.z (PhysicalT2BulkHistory.state A V k).1
    let F := ExteriorAlgebra.map (physicalT3PreparationFieldMap G k z)
    preparedInteraction G A V Z k X =
      F (connected G (moment G A V Z k X)) +
        if k = 0 then 0 else F (bilinearForm G.modes (kineticSubtraction G A V k)) := by
  intro z F
  by_cases hk : k = 0
  · simp [preparedInteraction, F, physicalT3PreparationFieldMap, hk, ExteriorAlgebra.map_id]
  · simp [preparedInteraction, F, physicalT3PreparationFieldMap, hk, fieldMap, z, map_add]

/-- Transport a finite forward connected-word identity to the actual
prepared interaction's ordered Taylor observable. The kinetic term is
included as a separate polynomial in the same field coordinates. -/
theorem preparedInteractionReadout_of_forwardWordSum
    (k : ℕ) {I : Type*} [Fintype I] (degree : I → ℕ)
    (v : (i : I) → Fin (degree i) → GeneratorSpace G.modes)
    (c : CoefficientRgFiniteSource E → I → ℂ)
    (hUV : k = 0 → ∀ X, ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) 0)
      (Z X) = Z X)
    (hRows : ∀ X, connected G (moment G A V Z k X) =
      ∑ i, (c X i) • ExteriorAlgebra.ιMulti ℂ (degree i) (v i))
    {m : ℕ} (w : Fin m → E) (J : Finset (Fin (2*G.modes))) :
    let z := KernelChart.z (PhysicalT2BulkHistory.state A V k).1
    let F := ExteriorAlgebra.map (physicalT3PreparationFieldMap G k z)
    let C := if k = 0 then (0 : Algebra G.modes) else
      F (bilinearForm G.modes (kineticSubtraction G A V k))
    physicalT3PreparedInteractionReadout (preparedInteraction G A V Z k) w J =
      coefficientRgSourceTaylorReadout (fun X =>
        (∑ i, c X i * physicalT3PreparedWordReadout G A k z J (v i)) +
          (monomialBasis G.modes).coord J C) w := by
  intro z F C
  let P := G.projection (physicalNativeShellChart A) k
  have hRetained (X : CoefficientRgFiniteSource E) :
      ExteriorAlgebra.map P (moment G A V Z k X) = moment G A V Z k X := by
    cases k with
    | zero => exact hUV rfl X
    | succ j => exact moment_succ_fixedByProjection G A V Z j X
  unfold physicalT3PreparedInteractionReadout
  congr 1
  funext X
  have hConn : ExteriorAlgebra.map P (connected G (moment G A V Z k X)) =
      connected G (moment G A V Z k X) := by
    unfold connected
    rw [finiteVolumeConnectedInteraction_map, map_smul, hRetained X]
  rw [preparedInteraction_eq_affineFieldMap G A V Z k X]
  change (monomialBasis G.modes).coord J (F (connected G (moment G A V Z k X)) + C) = _
  rw [map_add, ← hConn, hRows, map_sum, map_sum, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul, map_smul, map_smul, smul_eq_mul,
    physicalT3PreparedWordReadout_eq_map]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
