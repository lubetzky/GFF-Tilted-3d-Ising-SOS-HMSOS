-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8RegularScalar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridCauchy

import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceGerms

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51
open scoped FirstSourceGaussianBanach

local instance stoppedScalarDiscRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

local instance stoppedScalarDiscSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- Apply Cauchy estimates to the actual regular scalar defect. The same
centered order mass controls the logarithm branch throughout the outer ball. -/
theorem physicalT3_nativeRegularSourceTaylorRows_of_orderArea_and_winding
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (j : ℕ) (bulk : CoefficientRgFiniteSource E → ℂ) (hb₀ : bulk 0 = 0)
    {R r mass M factor : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hM : 0 ≤ M) (hfactor : 0 ≤ factor) (hsmall : 2 * mass < Real.pi) :
    let a k X := grassmannScalarPart G.modes (physicalT3RegularMoment G A u (UV X) k)
    let H := physicalT3HybridSampledShells G A u
    let P X := physicalT3NativeRegularPrepared G A u (UV X) j
    let row X k := grassmannScalarPart G.modes (H.logOrder j (P X) (k+1) - H.logOrder j (P 0) (k+1))
    let scalar X := physicalT3NativeSourceScalarIncrement (a j 0) (a j X) (a (j+1) 0) (a (j+1) X)
    (∀ X, ‖X‖ < R → AnalyticAt ℂ UV X ∧ AnalyticAt ℂ bulk X ∧ GrassmannEven (UV X) ∧
      a 0 X ≠ 0 ∧ (∀ k ≤ j, Summable fun d =>
        ‖physicalT3NativeRegularVacuumOrder G A u (UV X) k d‖)) →
    (∀ X, ‖X‖ < R → (∀ k : ℕ, ‖row X k‖ ≤ mass * (1 / 2 : ℝ) ^ k) ∧
      ‖(∑' k : ℕ, row X k) - bulk X‖ ≤ M * factor) →
    Nonempty (HmsosSampledScalarTaylorRows E r (2 * Real.exp 1 * max M 1 / R) factor
      (fun X => scalar X - bulk X)) := by
  intro a H P row scalar hPrefix hOrders
  have h0 : ‖(0 : CoefficientRgFiniteSource E)‖ < R := by
    simpa only [norm_zero] using hr.trans_lt hrR
  have hAug (X) (hX : ‖X‖ < R) (k) (hk : k ≤ j+1) : a k X ≠ 0 := by
    obtain ⟨_, _, hEven, hVac, hSum⟩ := hPrefix X hX
    exact (physicalT3_nativeRegularVacuum_of_summableOrders G A u (UV X) hEven (j+1)
      (Complex.log (a 0 X)) (Complex.exp_log hVac).symm
      (fun l hl => hSum l (Nat.lt_succ_iff.mp hl)) k hk).2
  let U (X : CoefficientRgFiniteSource E) (b : Bool) := UV (if b then X else 0)
  have hData (X) (hX : ‖X‖ < R) :
      (∀ b, GrassmannEven (U X b)) ∧ (∀ b, grassmannScalarPart G.modes (U X b) ≠ 0) ∧
      (∀ b k, k ≤ j → Summable fun d => ‖physicalT3NativeRegularVacuumOrder G A u (U X b) k d‖) := by
    have hUse (b : Bool) : ‖(if b then X else 0)‖ < R := by
      cases b
      · exact h0
      · exact hX
    have he (b : Bool) : GrassmannEven (U X b) := (hPrefix _ (hUse b)).2.2.1
    have hUV (b : Bool) : grassmannScalarPart G.modes (U X b) ≠ 0 :=
      (hPrefix _ (hUse b)).2.2.2.1
    have hSum (b : Bool) (k) (hk : k ≤ j) :
        Summable fun d => ‖physicalT3NativeRegularVacuumOrder G A u (U X b) k d‖ :=
      (hPrefix _ (hUse b)).2.2.2.2 k hk
    exact ⟨he, hUV, hSum⟩
  apply sourceCauchyTaylorRowsStatement_holds E _ R M factor r hM hfactor hr hrR
  · simp only [scalar, physicalT3NativeSourceScalarIncrement, hb₀,
      div_self (div_ne_zero (hAug 0 h0 (j+1) le_rfl) (hAug 0 h0 j (Nat.le_succ j))),
      Complex.log_one, sub_zero]
  · intro X hX
    obtain ⟨he, hUV, hSum⟩ := hData X hX
    have hBound : ‖scalar X‖ < Real.pi :=
      (physicalT3_nativeRegularSourceScalar_of_orderArea G A u (U X) j hsmall he hUV hSum
        (hOrders X hX).1).2.trans_lt hsmall
    have hAn k : AnalyticAt ℂ (a k) X :=
      ((grassmannScalarPart G.modes).toContinuousLinearMap.analyticAt _).comp
        (physicalT3_regularMoment_analyticAt G A u (hPrefix X hX).1 k)
    let z := (a (j+1) X / a j X) / (a (j+1) 0 / a j 0)
    have hz : z ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff_arg.mpr ⟨ne_of_lt ?_, ?_⟩
      · rw [← Complex.log_im]
        exact (Complex.im_le_norm _).trans_lt hBound
      · exact div_ne_zero (div_ne_zero (hAug X hX _ le_rfl) (hAug X hX _ (Nat.le_succ j)))
          (div_ne_zero (hAug 0 h0 _ le_rfl) (hAug 0 h0 _ (Nat.le_succ j)))
    exact (((hAn (j+1)).div (hAn j) (hAug X hX j (Nat.le_succ j))).div_const.clog hz).sub
      (hPrefix X hX).2.1
  · intro X hX
    obtain ⟨he, hUV, hSum⟩ := hData X hX
    obtain ⟨hArea, hWind⟩ := hOrders X hX
    have h := (physicalT3_nativeRegularSourceScalar_of_orderArea
      G A u (U X) j hsmall he hUV hSum hArea).1
    change scalar X = ∑' k : ℕ, row X k at h
    rw [h]
    exact hWind

end TiltedIsing.Impl.RG.Packet3

end
