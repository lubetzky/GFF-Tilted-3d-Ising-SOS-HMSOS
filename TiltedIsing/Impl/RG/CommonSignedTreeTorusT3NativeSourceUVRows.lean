-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceScalar
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledScalar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVConnectedScalar
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceVacuumOrders

/-! # Positive-source scalar rows at the two cutoffs of the native restart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

noncomputable section

/-- The free determinant of the native ultraviolet moment is common to
both source amplitudes and cancels before taking the relative logarithm.
The only branch bound is on the centered signed site-order sum. -/
theorem physicalT3_nativeUVSourceScalar_of_summableOrders
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {E : Finset CoefficientRgEdge}
    (X : CoefficientRgFiniteSource E)
    (hfactor : ∀ i, physicalTorusUVJetFactor G S O 0 i ≠ 0) :
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r G.sites E
    let aug Y := grassmannScalarPart G.modes (UV Y)
    let ord (Y : CoefficientRgFiniteSource E) :=
      physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites Y 0
    let diff := ∑' k, (ord X k - ord 0 k)
    Summable (fun k => ‖ord 0 k‖) → Summable (fun k => ‖ord X k‖) →
    ‖diff‖ < Real.pi →
    aug 0 ≠ 0 ∧ aug X ≠ 0 ∧ Complex.log (aug X / aug 0) = diff := by
  intro UV aug ord diff h₀ hX hdisc
  let d := ∏ i, physicalTorusUVJetFactor G S O 0 i
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hfactor i
  have hexp (Y : CoefficientRgFiniteSource E) (hs : Summable (fun k => ‖ord Y k‖)) :
      aug Y = d * Complex.exp (∑' k, ord Y k) := by
    simpa only [ite_true] using physicalTorusUVVacuum_eq_exp_siteOrders_of_summable
      F β ξ hT G S O cut r G.sites 0 Y 0 hfactor hs
  have he₀ := hexp 0 h₀
  have heX := hexp X hX
  refine ⟨he₀.symm ▸ mul_ne_zero hd (Complex.exp_ne_zero _),
    heX.symm ▸ mul_ne_zero hd (Complex.exp_ne_zero _), ?_⟩
  rw [heX, he₀, mul_div_mul_left _ _ hd, ← Complex.exp_sub,
    ← hX.of_norm.tsum_sub h₀.of_norm]
  exact log_exp_of_norm_lt_pi hdisc

/-- Read the ultraviolet Taylor defect of eq. (5.40) [`eq:finite-source-shell-difference`] on the native
moment from the signed ordered source expansion, on the same source disc.
The Taylor mass here is for the centered cutoff-zero site orders minus
the corresponding bulk ultraviolet scalar. -/
def physicalT3_nativeUVSourceTaylorRows_of_signedMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {E : Finset CoefficientRgEdge}
    (bulkUV : CoefficientRgFiniteSource E → ℂ) (R B rate s₀ : ℝ)
    (hfactor : ∀ i, physicalTorusUVJetFactor G S O 0 i ≠ 0) :
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r G.sites E
    let aug Y := grassmannScalarPart G.modes (UV Y)
    let ord (Y : CoefficientRgFiniteSource E) :=
      physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites Y 0
    let diff Y := ∑' k, (ord Y k - ord 0 k)
    let decay := Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * s₀))
    Summable (fun k => ‖ord 0 k‖) →
    (∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ R →
      Summable (fun k => ‖ord X k‖) ∧ ‖diff X‖ < Real.pi) →
    HmsosSampledScalarTaylorRows E R B decay (fun X => diff X - bulkUV X) →
    HmsosSampledScalarTaylorRows E R B decay (fun X => Complex.log (aug X / aug 0) - bulkUV X) := by
  intro UV aug ord diff decay h₀ hdisc row
  refine ⟨row.coefficient, row.bound, ?_⟩
  intro X hX
  have h := physicalT3_nativeUVSourceScalar_of_summableOrders F β ξ hT G S O cut r X hfactor
    h₀ (hdisc X hX).1 (hdisc X hX).2
  have hlog : Complex.log (aug X / aug 0) = diff X := h.2.2
  rw [hlog]
  exact row.expansion X hX

/-- At the first regular shell the signed positive-source increment is
the centered difference of the two cutoff order sums. The sign of the
lower cutoff is negative, and the ratio of free determinants cancels.
Both moments belong to the native regular prefix. -/
theorem physicalT3_nativeFirstRegularSourceScalar_of_summableOrders
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    (hfactor : ∀ j i, physicalTorusUVJetFactor G S O j i ≠ 0) :
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r G.sites E
    let aug j Y := grassmannScalarPart G.modes (physicalT3RegularMoment G (movingNativeChart O) u (UV Y) j)
    let ord (Y : CoefficientRgFiniteSource E) j :=
      physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites Y j
    let σ Y := ∑' k, (ord Y 1 k - ord Y 0 k)
    (∀ j, Summable (fun k => ‖ord 0 j k‖)) → (∀ j, Summable (fun k => ‖ord X j k‖)) →
    ‖σ X - σ 0‖ < Real.pi →
    physicalT3NativeSourceScalarIncrement (aug 0 0) (aug 0 X) (aug 1 0) (aug 1 X) =
      σ X - σ 0 := by
  intro UV aug ord σ h₀ hX hdisc
  let d j := ∏ i, physicalTorusUVJetFactor G S O j i
  have hd (j : Fin 2) : d j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hfactor j i
  have hratio (Y : CoefficientRgFiniteSource E) (hY : ∀ j, Summable (fun k => ‖ord Y j k‖)) :
      aug 1 Y / aug 0 Y = (d 1 / d 0) * Complex.exp (σ Y) :=
    (physicalTorusNativeVacuumRatio_eq_siteOrderDifference_of_summable
      F β ξ hT G S O cut r G.sites ((u 0).1 0).1 Y hfactor hY).2
  rw [physicalT3NativeSourceScalarIncrement, hratio X hX, hratio 0 h₀,
    mul_div_mul_left _ _ (div_ne_zero (hd 1) (hd 0)), ← Complex.exp_sub]
  exact log_exp_of_norm_lt_pi hdisc

end

end TiltedIsing.Impl.RG.Packet3
