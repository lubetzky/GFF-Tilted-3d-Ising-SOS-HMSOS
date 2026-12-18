-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPrepared
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPrepared
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldAbsorbedReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldFirstShellCoordinates
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteVacuum
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSiteResummation

/-! # The prepared native ultraviolet interaction on the source disc -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

attribute [local instance] siteVacuumRing siteVacuumExternalSMul

/-- For a sourced native UV polynomial, the vacuum-normalized retained interaction
is the sum of the centered signed field orders and the source-independent residual
quadratic. Absolute convergence here concerns one fixed finite grid. -/
theorem physicalT3_nativeSourcedUVPrepared_hasSum_of_fieldOrders
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E) :
    let vac := physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites X 0
    let order := physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r G.sites X 0
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r G.sites E X
    let centered k := order k - vac k • (1 : Algebra G.modes)
    (∀ i, physicalTorusUVJetFactor G S O 0 i ≠ 0) →
    Summable (fun k => ‖vac k‖) →
    Summable (fun k => ‖order k‖) →
    Summable (fun k => ‖centered k‖) ∧
      HasSum centered (physicalT3NativeRegularPrepared G (movingNativeChart O) u UV 0 -
        physicalT3NativeUVResidualForm G S O) := by
  intro vac order UV centered hFactor hVac hOrders
  let a := grassmannScalarPart G.modes
  let Y := physicalTorusUVAbsorbedSiteField F β ξ hT G S O cut r G.sites X 0
  let J := physicalT3NativeUVResidualForm G S O
  let d := ∏ i, physicalTorusUVJetFactor G S O 0 i
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hFactor i
  have hSplit : UV = d • (IsNilpotent.exp J * Y) := by
    have h := physicalTorusUVFields_eq_absorbedSite_of_jetFactors
      F β ξ hT G S O cut r G.sites 0 E X 0 hFactor
    simp only [ite_true] at h
    exact h.trans (congrArg (fun U : Algebra G.modes => d • (U * Y))
      (map_bilinearExp_eq_nilpotentExp _ _))
  have hNil : IsNilpotent J :=
    IsNilpotent.map ⟨_, bilinearForm_pow_eq_zero _⟩ (ExteriorAlgebra.map _)
  have hEven : GrassmannEven J := map_even _ (bilinearForm_even _)
  have hUV : GrassmannEven UV :=
    physicalTorusCompensatedUVPolynomial_even F β ξ hT G S O cut r G.sites E X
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
