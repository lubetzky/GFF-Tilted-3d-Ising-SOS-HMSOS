-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2FirstSource
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2GridAbsorption
import TiltedIsing.Impl.Dimers.PatternAlgebraNormalized
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFConnectedHistory

/-! # Ordered coordinates and vacuum transport through the second shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Weak51
open scoped Topology

/-- Transport the first finite defect through the retained projection and
the incoming field change. The second correction is the response to that
transported defect plus the finite-grid discrepancy of the bulk input.
The comparison uses the independently contracted unnormalized polynomial. -/
theorem physicalT2_secondOrderedCoordinate_of_vacua {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (R : PosWord → Raw) {E : Finset CoefficientRgEdge}
    (Z : CoefficientRgFiniteSource E → Algebra G.modes)
    {m : ℕ} (word : Fin m → E) (I : Finset (Fin (2*G.modes))) :
    let C := physicalKernelChart A false
    let D := physicalNativeShellChart A
    let F := physicalKernelGrid G A
    let v := jetFlowLocalEncode (V.localReadout (infraredScale C.shell 0))
    let u := PhysicalT2BulkHistory.state A V
    let carry := C.measuredSource u R (fun _ _ _ => 0)
    let U j := C.sourceInput (u j) (carry j).1 (carry j).2
    let B j X := F.bulk (j+1) (PhysicalT2BulkHistory.raw A V j) +
      F.sourceValue m (j+1) E X (orderedField (C.pair (u j).1) (U j))
    let P := ExteriorAlgebra.map (G.projection D 1)
    let aug := grassmannScalarPart G.modes
    let conn Y := finiteVolumeConnectedInteraction ((aug Y)⁻¹ • Y)
    let δ X := F.defects C m V (fun _ => v) R (fun _ _ _ _ => 0) X (conn (Z X)) 1
    let Y X := physicalTorusFirstShellMoment G A v (Z X)
    let z := KernelChart.z (u 1).1
    let t := (1+z)^(-(1/2 : ℂ))
    let a i := -z * linearDispersion A.shell (G.grid i).1
      (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
        (G.flavorTwist D) (G.grid i))
    let S := ExteriorAlgebra.map (diracScalarGeneratorMap t id id)
    let J := bilinearForm G.modes (Matrix.diagonal a)
    let K := physicalTorusGridMatrix G A 1 (u 1).1
    let Bpre X := S (P (B 0 X) + J)
    let ρ X := S (P (δ X))
    let step W := finiteOutput K LinearMap.id (G.projection D 2) W
    let Δ X := ((step (Bpre X + ρ X)).1 - (step (Bpre X)).1) +
      ((step (Bpre X)).1 - B 1 X)
    let M X := finiteVolumeShellMoment K LinearMap.id (G.projection D 2)
      (S (Y X * bilinearExp G.modes (Matrix.diagonal a)))
    (∀ᶠ X in 𝓝 0, GrassmannEven (Z X) ∧ aug (Z X) ≠ 0 ∧ aug (Y X) ≠ 0) →
    (∀ᶠ X in 𝓝 0, (step (Bpre X + ρ X)).2 = aug (M X) / aug (Y X)) ∧
    coefficientRgSourceTaylorReadout (fun X => (monomialBasis G.modes).coord I (B 1 X + Δ X)) word =
    coefficientRgSourceTaylorReadout (fun X => (monomialBasis G.modes).coord I (conn (M X))) word
    := by
  intro C D F v u carry U B P aug conn δ Y z t a S J K Bpre ρ step Δ M hZ
  have h : ∀ᶠ X in 𝓝 0, (step (Bpre X + ρ X)).1 = conn (M X) ∧
      (step (Bpre X + ρ X)).2 = aug (M X) / aug (Y X) := by
    filter_upwards [hZ] with X hX
    have hFirst : P (B 0 X + δ X) = conn (Y X) :=
      (physicalTorusRegularShell_of_uvVacuum G A V (fun _ => v)
        R (fun _ _ _ _ => 0) X (Z X) hX.1 hX.2.1 m).1
    have hY : GrassmannEven (Y X) := shellMoment_even _ _ _ hX.1
    have hY₀ : aug ((aug (Y X))⁻¹ • Y X) = 1 := by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hX.2.2]
    obtain ⟨hNil, hExp⟩ :=
      finiteVolume_exp_connectedInteraction _ (hY.smul _) hY₀
    have hJ : IsNilpotent J := ⟨_, bilinearForm_pow_eq_zero _⟩
    have hcomm : Commute (conn (Y X)) J := ((bilinearForm_even _).commute _).symm
    have hInp : Bpre X + ρ X = S (conn (Y X) + J) := by
      dsimp only [Bpre, ρ]
      rw [← hFirst]
      simp only [map_add]
      abel
    have hScaled : IsNilpotent.exp (Bpre X + ρ X) =
        (aug (Y X))⁻¹ • S (Y X * bilinearExp G.modes (Matrix.diagonal a)) := by
      rw [hInp, ← IsNilpotent.map_exp (hcomm.isNilpotent_add hNil hJ),
        IsNilpotent.exp_add_of_commute hcomm hNil hJ, hExp,
        ← bipartiteBilinearExp_eq_nilpotent_exp, smul_mul_assoc, map_smul]
    let N := finiteVolumeShellMoment K LinearMap.id (G.projection D 2)
      (IsNilpotent.exp (Bpre X + ρ X))
    have hN : N = (aug (Y X))⁻¹ • M X := by
      dsimp only [N,M]
      rw [hScaled]
      simp only [finiteVolumeShellMoment, map_smul]
    have hScalar : aug N = aug (M X) / aug (Y X) := by
      rw [hN, map_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]
    refine ⟨?_, hScalar⟩
    change finiteVolumeConnectedInteraction ((aug N)⁻¹ • N) =
      finiteVolumeConnectedInteraction ((aug (M X))⁻¹ • M X)
    rw [hScalar, hN, div_eq_mul_inv, mul_inv_rev, smul_smul, inv_inv]
    rw [mul_comm (aug (Y X)) _, mul_assoc, mul_inv_cancel₀ hX.2.2, mul_one]
  refine ⟨h.mono (fun _ hx => hx.2), ?_⟩
  have hReadout : (fun X => (monomialBasis G.modes).coord I (B 1 X + Δ X)) =ᶠ[𝓝 0]
      fun X => (monomialBasis G.modes).coord I (conn (M X)) := by
    filter_upwards [h] with X hx
    apply congrArg ((monomialBasis G.modes).coord I)
    rw [← hx.1]
    dsimp only [Δ]
    abel
  unfold coefficientRgSourceTaylorReadout
  rw [(hReadout.iteratedFDeriv ℂ m).eq_of_nhds]

end TiltedIsing.Impl.RG.Packet3
