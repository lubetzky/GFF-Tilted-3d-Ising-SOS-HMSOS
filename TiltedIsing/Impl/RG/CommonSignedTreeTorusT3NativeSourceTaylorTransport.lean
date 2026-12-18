-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceScalar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceVacuumOrders
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledScalar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumPositiveFieldOrderSums
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSiteCircleMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVConnectedScalar

/-! # Positive-source Taylor rows on the actual native prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

noncomputable section

/-- At either primitive cutoff, the scalar Taylor coefficient of one
positive connected order is the sum of the signed source allocations with
empty retained support. In particular this identifies the cutoff-zero
orders themselves, before forming a difference of cutoffs. -/
theorem physicalTorusUVSiteLogOrder_positiveSource_hasSum_allocated
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {E : Finset CoefficientRgEdge} {n : ℕ} (edges : Fin (n+1) → E)
    (j : Fin 2) (k : ℕ) :
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j
    let L := physicalTorusUVRetainedSiteMap G S O cut r G.sites j
    let I := PhysicalTorusOuterHistory J (k+1) G.modes
    HasSum (fun i : I × (Fin (n+1) → Fin (k+1)) =>
        physicalTorusFieldAllocatedCutoffRow F β ξ hT cut G.twist C edges L ∅ i.1 i.2)
      (coefficientRgSourceTaylorReadout
        (fun X => physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites X j (k+1)) edges) := by
  have h := physicalTorusUVSiteFieldLogOrder_positiveSource_hasSum_allocated
    F β ξ hT G S O cut r G.sites edges j k ∅
  dsimp only at h ⊢
  have he : (fun X : CoefficientRgFiniteSource E =>
      (monomialBasis G.modes).coord ∅
        (physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r G.sites X j (k+1))) =
      (fun X => physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites X j (k+1)) :=
    funext (fun X => physicalTorusUVSiteFieldLogOrder_scalar_eq_vacuumOrder
      F β ξ hT G S O cut r G.sites X j (k+1))
  rw [he] at h
  exact h

/-- The cutoff-zero site expansion supplies the common determinant and
the signed UV scalar of the regular-prefix transport on the same disc. -/
theorem physicalT3_nativeSourceUVSeed_of_summableOrders
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {E : Finset CoefficientRgEdge} (R : ℝ)
    (hFactor : ∀ i, physicalTorusUVJetFactor G S O 0 i ≠ 0) :
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r G.sites E
    let d := ∏ i, physicalTorusUVJetFactor G S O 0 i
    let order X := physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites X 0
    (∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ R → Summable (fun k => ‖order X k‖)) →
    d ≠ 0 ∧ ∀ X, ‖X‖ ≤ R →
      GrassmannEven (UV X) ∧ grassmannScalarPart G.modes (UV X) =
        d * Complex.exp (∑' k, order X k) := by
  intro UV d order hsum
  refine ⟨Finset.prod_ne_zero_iff.mpr fun i _ => hFactor i, ?_⟩
  intro X hX
  refine ⟨physicalTorusCompensatedUVPolynomial_even F β ξ hT G S O cut r G.sites E X, ?_⟩
  simpa only [ite_true] using physicalTorusUVVacuum_eq_exp_siteOrders_of_summable
    F β ξ hT G S O cut r G.sites 0 X 0 hFactor (hsum X hX)

/-- A common nonzero ultraviolet factor cancels on the entire regular prefix
on the same source disc. Signed connected-order Taylor rows therefore give
the winding bounds on the actual scalar increments (eq. (5.40) [`eq:finite-source-shell-difference`]).
The regular connected orders are those of the sourced native moments. -/
theorem physicalT3_nativeRegularSourceTaylorRows_of_signedOrders
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (J : ℕ) {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (seed : CoefficientRgFiniteSource E → ℂ) {d : ℂ} (hd : d ≠ 0)
    (bulkUV : CoefficientRgFiniteSource E → ℂ)
    (bulkShell : ℕ → CoefficientRgFiniteSource E → ℂ)
    {r B c : ℝ} (hr : 0 ≤ r) :
    let a j X := grassmannScalarPart G.modes (physicalT3RegularMoment G A u (UV X) j)
    let order j X := physicalT3NativeRegularVacuumOrder G A u (UV X) j
    let signed j X := ∑' k, (order j X k - order j 0 k)
    let σ j X := physicalT3NativeSourceScalarIncrement (a j 0) (a j X) (a (j+1) 0) (a (j+1) X)
    let winding := Real.exp (-c * Real.sqrt ((T.scale : ℝ) * A.shell.dStar.val))
    let rate j := dyadicSourceTerm (1 / 2) c ((T.scale : ℝ) * A.shell.dStar.val) j
    (∀ X, ‖X‖ ≤ r → GrassmannEven (UV X) ∧ a 0 X = d * Complex.exp (seed X)) →
    (∀ X, ‖X‖ ≤ r → ‖seed X - seed 0‖ < Real.pi ∧
      ∀ j < J, Summable (fun k => ‖order j X k‖) ∧ ‖signed j X‖ < Real.pi) →
    HmsosSampledScalarTaylorRows E r B winding (fun X => seed X - seed 0 - bulkUV X) →
    (∀ j < J, HmsosSampledScalarTaylorRows E r B (rate j) (fun X => signed j X - bulkShell j X)) →
    (∀ X, ‖X‖ ≤ r → ∀ j ≤ J, a j X ≠ 0) ∧
    Nonempty (HmsosSampledScalarTaylorRows E r B winding
      (fun X => Complex.log (a 0 X / a 0 0) - bulkUV X)) ∧
    ∀ j < J, Nonempty (HmsosSampledScalarTaylorRows E r B (rate j)
      (fun X => σ j X - bulkShell j X)) := by
  intro a order signed σ winding rate hseed horder huv hshell
  have hzero : ‖(0 : CoefficientRgFiniteSource E)‖ ≤ r := by simpa using hr
  have hprefix (X) (hX : ‖X‖ ≤ r) (j) (hj : j ≤ J) :
      a j X = Complex.exp (Complex.log d + seed X +
        ∑ l ∈ Finset.range j, ∑' k, order l X k) ∧ a j X ≠ 0 := by
    obtain ⟨he, h₀⟩ := hseed X hX
    have hUV : grassmannScalarPart G.modes (UV X) = Complex.exp (Complex.log d + seed X) := by
      rw [Complex.exp_add, Complex.exp_log hd]
      exact h₀
    exact physicalT3_nativeRegularVacuum_of_summableOrders G A u (UV X) he J
      (Complex.log d + seed X) hUV (fun l hl => ((horder X hX).2 l hl).1) j hj
  have logExp {v : ℂ} (hv : ‖v‖ < Real.pi) : Complex.log (Complex.exp v) = v := by
    obtain ⟨hl, hu⟩ := abs_lt.mp ((Complex.abs_im_le_norm v).trans_lt hv)
    exact Complex.log_exp hl hu.le
  have hUV (X) (hX : ‖X‖ ≤ r) : Complex.log (a 0 X / a 0 0) = seed X - seed 0 := by
    rw [(hseed X hX).2, (hseed 0 hzero).2, mul_div_mul_left _ _ hd, ← Complex.exp_sub]
    exact logExp (horder X hX).1
  refine ⟨fun X hX j hj => (hprefix X hX j hj).2, ⟨⟨huv.coefficient, huv.bound, ?_⟩⟩, ?_⟩
  · intro X hX
    rw [hUV X hX]
    exact huv.expansion X hX
  intro j hj
  have hstep (X) (hX : ‖X‖ ≤ r) : a (j+1) X = a j X * Complex.exp (∑' k, order j X k) := by
    rw [(hprefix X hX (j+1) (Nat.succ_le_of_lt hj)).1, (hprefix X hX j hj.le).1,
      Finset.sum_range_succ, ← add_assoc, Complex.exp_add]
  refine ⟨⟨(hshell j hj).coefficient, (hshell j hj).bound, ?_⟩⟩
  intro X hX
  have hsum := (((horder X hX).2 j hj).1.of_norm).tsum_sub (((horder 0 hzero).2 j hj).1.of_norm)
  have hσ : σ j X = signed j X := by
    unfold σ
    rw [show signed j X = (∑' k, order j X k) - (∑' k, order j 0 k) from hsum]
    rw [physicalT3NativeSourceScalarIncrement, hstep 0 hzero, hstep X hX,
      mul_div_cancel_left₀ _ (hprefix 0 hzero j hj.le).2,
      mul_div_cancel_left₀ _ (hprefix X hX j hj.le).2, ← Complex.exp_sub, ← hsum]
    exact logExp ((horder X hX).2 j hj).2
  rw [hσ]
  exact (hshell j hj).expansion X hX

end

end TiltedIsing.Impl.RG.Packet3
