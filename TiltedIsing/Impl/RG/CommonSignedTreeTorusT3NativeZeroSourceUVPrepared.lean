-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceRegularReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSiteOrders
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldAbsorbedReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldFirstShellCoordinates
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteVacuum
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSiteCircleMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSiteResummation

/-! # The prepared native ultraviolet interaction at zero source -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

attribute [local instance] siteVacuumRing siteVacuumExternalSMul

private theorem nativeUVCentered_hasSum {n : ℕ} (order : ℕ → Algebra n) (vac : ℕ → ℂ)
    (hOrders : Summable (fun k => ‖order k‖)) (hVac : Summable (fun k => ‖vac k‖))
    (hCoord : ∀ k, grassmannScalarPart n (order k) = vac k) :
    let centered k := order k - vac k • (1 : Algebra n)
    let A := ∑' k, order k
    Summable (fun k => ‖centered k‖) ∧ HasSum centered (A - grassmannScalarPart n A • 1) := by
  intro centered A
  have hNorm (k : ℕ) : ‖centered k‖ ≤ ‖order k‖ + ‖vac k‖ * ‖(1 : Algebra n)‖ := by
    have hs := (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le (vac k) (1 : Algebra n)
    change ‖order k - vac k • (1 : Algebra n)‖ ≤ _
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hs)
  refine ⟨(hOrders.add (hVac.mul_right _)).of_nonneg_of_le (fun _ => norm_nonneg _) hNorm, ?_⟩
  let a := grassmannScalarPart n
  have h := hOrders.of_norm.hasSum.map a a.continuous_of_finiteDimensional
  have hVacSum : HasSum vac (a A) := h.congr_fun fun k => (hCoord k).symm
  exact hOrders.of_norm.hasSum.sub (hVacSum.smul_const (1 : Algebra n))

/-- The residual quadratic on the native cutoff-zero retained modes after
absorbing the compensating jet. Its denominator is the UV jet factor. -/
@[expose] def physicalT3NativeUVResidualForm {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) : Algebra G.modes :=
  let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) ∘ G.grid
  let I := coefficientRgRetainedCutoffModes O 0 q
  let a (i : Fin G.modes) := if i ∈ I then
    witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹) else 0
  ExteriorAlgebra.map (G.projection (physicalNativeShellChart (movingNativeChart O)) 0)
    (bilinearForm G.modes (Matrix.diagonal fun i => a i / physicalTorusUVJetFactor G S O 0 i))

/-- At a fixed native grid, absolute convergence of the scalar UV orders
suffices to identify the prepared interaction with the signed, centered
field orders and the explicit residual quadratic. Finite-grid convergence
is used here to identify the preparation. The weighted quotient estimate
of the prepared interaction requires additional control of the rows. -/
theorem physicalT3_nativeUVPrepared_hasSum_of_scalarOrders
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j) :
    let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
    let vac := physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites X 0
    let order := physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r G.sites X 0
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r G.sites ∅ X
    let centered k := order k - vac k • (1 : Algebra G.modes)
    (∀ i, physicalTorusUVJetFactor G S O 0 i ≠ 0) →
    Summable (fun k => ‖vac k‖) →
    Summable (fun k => ‖centered k‖) ∧
      HasSum centered (physicalT3NativeRegularPrepared G (movingNativeChart O) u UV 0 -
        physicalT3NativeUVResidualForm G S O) := by
  intro X vac order UV centered hFactor hVac
  let B := ∑' k, ‖vac k‖
  obtain ⟨_, hField⟩ := physicalTorusUVSiteFieldLogOrder_circleMass_of_scalar
    F β ξ hT G S O cut r G.sites (E := (∅ : Finset CoefficientRgEdge)) 0
    (R := 1) one_pos B (tsum_nonneg fun _ => norm_nonneg _) (by
      intro Y _
      have hY : Y = X := by
        ext e
        exact (Finset.notMem_empty e.val e.property).elim
      subst Y
      exact ⟨hVac, le_rfl⟩)
  have hOrders : Summable (fun k => ‖order k‖) := (hField X (by simp [X])).1
  let a := grassmannScalarPart G.modes
  let Y := physicalTorusUVAbsorbedSiteField F β ξ hT G S O cut r G.sites X 0
  let J := physicalT3NativeUVResidualForm G S O
  let d := ∏ i, physicalTorusUVJetFactor G S O 0 i
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hFactor i
  have hSplit : UV = d • (IsNilpotent.exp J * Y) := by
    have h := physicalTorusUVFields_eq_absorbedSite_of_jetFactors
      F β ξ hT G S O cut r G.sites 0 ∅ X 0 hFactor
    simp only [ite_true] at h
    exact h.trans (congrArg (fun U : Algebra G.modes => d • (U * Y))
      (map_bilinearExp_eq_nilpotentExp _ _))
  have hNil : IsNilpotent J :=
    IsNilpotent.map ⟨_, bilinearForm_pow_eq_zero _⟩ (ExteriorAlgebra.map _)
  have hEven : GrassmannEven J := map_even _ (bilinearForm_even _)
  have hUV : GrassmannEven UV :=
    physicalTorusCompensatedUVPolynomial_even F β ξ hT G S O cut r G.sites ∅ X
  have hYEven : GrassmannEven Y := by
    have h := hUV.smul d⁻¹
    rw [hSplit, smul_smul, inv_mul_cancel₀ hd, one_smul] at h
    exact even_of_nilpotentExp_mul J Y hNil hEven h
  obtain ⟨hAugY, hReadY⟩ := physicalTorusUVAbsorbedSiteField_connected_eq_orders_of_summable
    F β ξ hT G S O cut r G.sites X 0 hOrders
  have hYne : a Y ≠ 0 := hAugY.trans_ne (Complex.exp_ne_zero _)
  let Z := IsNilpotent.exp J * Y
  have hScale : (a UV)⁻¹ • UV = (a Z)⁻¹ • Z := by
    change UV = d • Z at hSplit
    rw [hSplit, map_smul, smul_eq_mul, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hd, mul_one]
  have hPrepared : physicalT3NativeRegularPrepared G (movingNativeChart O) u UV 0 - J =
      (∑' k, order k) - a (∑' k, order k) • 1 := by
    change finiteVolumeConnectedInteraction ((a UV)⁻¹ • UV) - J = _
    rw [hScale, vacuumNormalizedConnected_exp_mul J Y hNil hEven hYEven hYne, hReadY]
    exact add_sub_cancel_left _ _
  exact hPrepared ▸ nativeUVCentered_hasSum order vac hOrders hVac
    (physicalTorusUVSiteFieldLogOrder_scalar_eq_vacuumOrder F β ξ hT G S O cut r G.sites X 0)

end

end TiltedIsing.Impl.RG.Packet3
