-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVConnectedScalar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

/-! # Signed ultraviolet scalar on the native zero-source carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51

noncomputable section

/-- Match the original ultraviolet site orders with the independent bulk
orders before summing. The free compensating determinant contributes the
sum of the complex small-disc logs of its actual mode factors.
The comparison keeps both contributions to the bulk scalar. -/
theorem physicalT3_nativeUVVacuum_of_orderComparison
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    (bulk : ℕ → ℂ) (Δjet : ℂ) (Bjet Bsite : ℝ) :
    let order := physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites
      (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) 0
    let factor := physicalTorusUVJetFactor G S O 0
    let jet := ∑ i, Complex.log (factor i)
    let volume : ℂ := rgTorusVolume T
    (∀ i, ‖factor i - 1‖ ≤ 1 / 2) →
    ‖jet - volume * Δjet‖ ≤ Bjet →
    Summable (fun k => ‖bulk k‖) →
    Summable (fun k => ‖order k - volume * bulk k‖) →
    (∑' k, ‖order k - volume * bulk k‖) ≤ Bsite →
    let uv := jet + ∑' k, order k
    let Δuv := Δjet + ∑' k, bulk k
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r G.sites
      (∅ : Finset CoefficientRgEdge) 0
    Summable (fun k => ‖order k‖) ∧
      grassmannScalarPart G.modes UV = Complex.exp uv ∧
      ‖uv - volume * Δuv‖ ≤ Bjet + Bsite := by
  intro order factor jet volume hFactor hJet hBulk hDiff hBound uv Δuv UV
  have hne (i : Fin G.modes) : factor i ≠ 0 := by
    intro hz
    have hi := hFactor i
    rw [hz] at hi
    norm_num at hi
  have hscaled : Summable (fun k => ‖volume * bulk k‖) := by
    simpa only [norm_mul] using hBulk.mul_left ‖volume‖
  have hOrder : Summable (fun k => ‖order k‖) :=
    (hDiff.add hscaled).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      simpa only [sub_add_cancel] using norm_add_le (order k - volume * bulk k) (volume * bulk k))
  have hExpJet : Complex.exp jet = ∏ i, factor i := by
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ => Complex.exp_log (hne i)
  have hUV : grassmannScalarPart G.modes UV = Complex.exp uv := by
    have h := physicalTorusUVVacuum_eq_exp_siteOrders_of_summable F β ξ hT G S O cut r
      G.sites 0 (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) 0 hne hOrder
    simp only [ite_true] at h
    rw [show grassmannScalarPart G.modes UV = (∏ i, factor i) *
      Complex.exp (∑' k, order k) from h, ← hExpJet]
    exact (Complex.exp_add jet _).symm
  have hsplit : (∑' k, (order k - volume * bulk k)) =
      (∑' k, order k) - volume * (∑' k, bulk k) := by
    rw [hOrder.of_norm.tsum_sub hscaled.of_norm, tsum_mul_left]
  refine ⟨hOrder, hUV, ?_⟩
  have he : uv - volume * Δuv = (jet - volume * Δjet) + ∑' k, (order k - volume * bulk k) := by
    rw [hsplit]
    dsimp only [uv, Δuv]
    ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hJet ((norm_tsum_le_tsum_norm hDiff).trans hBound))

end

end TiltedIsing.Impl.RG.Packet3
