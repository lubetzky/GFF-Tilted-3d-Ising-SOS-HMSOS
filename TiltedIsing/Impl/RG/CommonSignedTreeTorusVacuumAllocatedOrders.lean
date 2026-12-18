-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVVacuumRowSum
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVVacuumRows
import Mathlib.Tactic

/-! # The original physical vacuum orders with each source allocation retained -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

/-- Before expanding either native covariance into images, the physical
log-order derivative is the signed sum over the original histories, all
labelled source allocations, and one changed selected line or residual
entry. Every source order uses the actual two covariance matrices.
Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalTorusNativeVacuumOrder_readout_eq_allocatedChanges
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin m → E) (k : ℕ) :
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out
    let a (i : PhysicalTorusOuterHistory J (k+1) 0) v (X : CoefficientRgFiniteSource E) :=
      physicalTorusOuterAmplitude D β ξ hT cut G.twist
        (torusFirstStepProjectSources T E X) (i.1 v)
    let u (j : Fin m) : CoefficientRgFiniteSource E := Pi.single (e j) 1
    let delta (X : CoefficientRgFiniteSource E) :=
      physicalTorusUVSiteLogOrder D β ξ hT G S O cut r out X 1 (k+1) -
        physicalTorusUVSiteLogOrder D β ξ hT G S O cut r out X 0 (k+1)
    coefficientRgSourceTaylorReadout delta e =
      ∑ i : PhysicalTorusOuterHistory J (k+1) 0, ∑ owner : Fin m → Fin (k+1),
        ∑ changeAt : PhysicalVacuumCovarianceChange i,
          (m.factorial : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ *
            physicalVacuumChangedContraction (C 1) (C 0) i changeAt *
            ∏ v, sourceDirectionalDerivative (sourceAllocatedDirections owner u v) (a i v) 0 := by
  intro J C a u delta
  let I := Σ i : PhysicalTorusOuterHistory J (k+1) 0, PhysicalVacuumCovarianceChange i
  let row (i : I) := physicalTorusNativeVacuumRow D β ξ hT G S O cut r out (E := E) ⟨k,i⟩
  have hDelta : delta = fun X => ∑ i : I, row i X := by
    funext X
    rw [Fintype.sum_sigma]
    exact physicalTorusNativeVacuumOrder_eq_covarianceChangeSum D β ξ hT G S O cut r out X k
  have hDiff (i : I) : ContDiffAt ℂ m (row i) 0 :=
    (physicalTorusNativeVacuumRow_analyticAt D β ξ hT G S O cut r out ⟨k,i⟩ 0).contDiffAt
  unfold coefficientRgSourceTaylorReadout
  rw [hDelta, iteratedFDeriv_fun_sum_apply (fun i _ => hDiff i)]
  simp only [sum_apply, Finset.mul_sum]
  change (∑ i : I, coefficientRgSourceTaylorReadout (row i) e) = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  have hEq (j : PhysicalVacuumCovarianceChange i) :=
    physicalTorusNativeVacuumRow_readout_eq_allocations D β ξ hT G S O cut r out ⟨k,i,j⟩ e
  simp only [row, hEq, Finset.mul_sum]
  rw [Finset.sum_comm]

end TiltedIsing.Impl.RG.Packet3

