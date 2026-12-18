-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVPrepared
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteVacuum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVConnectedScalar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSiteOrders
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSiteCircleMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTaylorTransport

/-! # Centered ultraviolet seed of the stopped sourced history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

local instance sourcedUVSeedRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

/-- Both actual UV preparations use the same residual quadratic. It cancels
in the based source difference of the signed vacuum-centered UV field
orders, in the units of regular shell zero. -/
theorem physicalT3_nativeSourcedUVPrepared_sub_hasSum_of_fieldOrders
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E) :
    let vac Y := physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites Y 0
    let order Y := physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r G.sites Y 0
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r G.sites E
    let centered Y k := order Y k - vac Y k • (1 : Algebra G.modes)
    (∀ i, physicalTorusUVJetFactor G S O 0 i ≠ 0) →
    Summable (fun k => ‖vac X k‖) → Summable (fun k => ‖vac 0 k‖) →
    Summable (fun k => ‖order X k‖) → Summable (fun k => ‖order 0 k‖) →
    Summable (fun k => ‖centered X k - centered 0 k‖) ∧
      HasSum (fun k => centered X k - centered 0 k)
        (physicalT3NativeRegularPrepared G (movingNativeChart O) u (UV X) 0 -
          physicalT3NativeRegularPrepared G (movingNativeChart O) u (UV 0) 0) := by
  intro vac order UV centered hFactor hVacX hVac₀ hOrderX hOrder₀
  obtain ⟨hSumX, hX⟩ := physicalT3_nativeSourcedUVPrepared_hasSum_of_fieldOrders
    F β ξ hT G S O cut r u X hFactor hVacX hOrderX
  obtain ⟨hSum₀, h₀⟩ := physicalT3_nativeSourcedUVPrepared_hasSum_of_fieldOrders
    F β ξ hT G S O cut r u (0 : CoefficientRgFiniteSource E) hFactor hVac₀ hOrder₀
  refine ⟨(hSumX.add hSum₀).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_sub_le _ _), ?_⟩
  simpa only [sub_sub_sub_cancel_right] using hX.sub h₀

/-- The common UV vacuum disc supplies the actual centered seed series
with nonzero scalar factors at the chosen amplitude and its baseline. -/
theorem physicalT3_nativeSourcedUVPrepared_sub_hasSum_of_scalarDiscMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j)
    {E : Finset CoefficientRgEdge} (R B : ℝ) (hR : 0 < R) (hB : 0 ≤ B)
    (hFactor : ∀ i, physicalTorusUVJetFactor G S O 0 i ≠ 0) :
    let vac Y := physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites Y 0
    let order Y := physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r G.sites Y 0
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r G.sites E
    let centered Y k := order Y k - vac Y k • (1 : Algebra G.modes)
    (∀ Y : CoefficientRgFiniteSource E, ‖Y‖ ≤ R →
      Summable (fun k => ‖vac Y k‖) ∧ (∑' k, ‖vac Y k‖) ≤ B) →
    ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ R →
    GrassmannEven (UV 0) ∧ GrassmannEven (UV X) ∧
    grassmannScalarPart G.modes (UV 0) ≠ 0 ∧ grassmannScalarPart G.modes (UV X) ≠ 0 ∧
    Summable (fun k => ‖centered X k - centered 0 k‖) ∧
      HasSum (fun k => centered X k - centered 0 k)
        (physicalT3NativeRegularPrepared G (movingNativeChart O) u (UV X) 0 -
          physicalT3NativeRegularPrepared G (movingNativeChart O) u (UV 0) 0) := by
  intro vac order UV centered hDisc X hX
  have hz : ‖(0 : CoefficientRgFiniteSource E)‖ ≤ R := by simpa only [norm_zero] using hR.le
  obtain ⟨_, hField⟩ := physicalTorusUVSiteFieldLogOrder_circleMass_of_scalar
    F β ξ hT G S O cut r G.sites 0 hR B hB hDisc
  obtain ⟨hd, hSeed⟩ := physicalT3_nativeSourceUVSeed_of_summableOrders F β ξ hT G S O cut r R
    hFactor (fun Y hY => (hDisc Y hY).1)
  obtain ⟨hEven₀, hScalar₀⟩ := hSeed 0 hz
  obtain ⟨hEven, hScalar⟩ := hSeed X hX
  refine ⟨hEven₀, hEven, hScalar₀.trans_ne (mul_ne_zero hd (Complex.exp_ne_zero _)),
    hScalar.trans_ne (mul_ne_zero hd (Complex.exp_ne_zero _)), ?_⟩
  exact physicalT3_nativeSourcedUVPrepared_sub_hasSum_of_fieldOrders F β ξ hT G S O cut r u X
    hFactor (hDisc X hX).1 (hDisc 0 hz).1 (hField X hX).1 (hField 0 hz).1

end

end TiltedIsing.Impl.RG.Packet3
