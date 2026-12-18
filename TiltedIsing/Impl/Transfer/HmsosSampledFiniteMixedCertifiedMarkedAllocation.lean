-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedCertifiedEndpointTaylor
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedRunningChildTaylor
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkWordMajorants

/-! # Signed allocated source coefficients of the actual measured endpoint -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The marked quotient endpoint of any certified member reads the
intrinsic ordered Taylor tuple on its actual physical lifts. The
support extension preserves every source label and the field
factorial. In the positive-order product the ordinary endpoint
contributes exactly its order-zero value (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosFiniteSourceCertificate.markedAllocationAt
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B)
    (β : ℝ) (hlarge : B.β₀ ≤ β) (hβ : β ∈ ((FH K hK).slice β).betaRange)
    (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
    (v : LiquidHoneycombWeights) (hv : v ∈ W.weights)
    (j : ℕ) (E : Finset CoefficientRgEdge) (Γ : AddSubgroup (ℤ × ℤ))
    (f : {n : ℕ // 2 ≤ n}) (α : Fin f.val → JetLeg) (x : Fin f.val → Q[Γ]) :
    let C := h.data
    let Q := B.bulk β hlarge hβ ξ hξ v hv
    letI := Q.ord
    let D := Q.cutoff
    let g := Q.matched.normalizedShells
    let H := Q.matched.prescribedHistory
    let V := Q.matched.initialInteraction
    let X := {z : Fin f.val → ℤ × ℤ // ∀ i, (z i : Q[Γ]) = x i}
    ∀ (φ : X → ℂ), (∀ z, ‖φ z‖ ≤ 1) →
    let mark (A : CoefficientRgFiniteSource E) := ∑' z : X,
      (φ z * (f.val.factorial : ℂ)⁻¹) *
        sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField Q.kernel D.shell.p)
          j A f.val α z.val
    (∃ p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ,
      HasFPowerSeriesOnBall mark p 0 (C.reserve.radius E)) ∧
    mark 0 = 0 ∧
    ∀ (ordinary : ℂ) (m : ℕ) (e : Fin m → E), m ≠ 0 →
      let row (z : X) := (φ z * (f.val.factorial : ℂ)⁻¹) *
        sourceRGMixedRunningChild D g H V Q.kernel j (fun _ => True) α z.val (Subtype.val ∘ e)
      Summable (fun z => ‖row z‖) ∧
      coefficientRgSourceTaylorReadout (fun u => ordinary + mark u) e = ∑' z, row z := by
  intro C Q
  let _ := Q.ord
  intro D g H V X φ hφ mark
  let δ (A : CoefficientRgFiniteSource E) :=
    sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField Q.kernel D.shell.p) j A
  let child (z : X) (A : CoefficientRgFiniteSource E) := (φ z * (f.val.factorial : ℂ)⁻¹) * δ A f.val α z.val
  let original (z : X) (A : CoefficientRgFiniteSource E) := φ z * ((f.val.factorial : ℂ)⁻¹ * δ A f.val α z.val)
  have hChild (z : X) : original z = child z := funext fun A => (mul_assoc _ _ _).symm
  have hSum (A : CoefficientRgFiniteSource E) : (∑' z, original z A) = mark A :=
    tsum_congr fun z => congrFun (hChild z) A
  obtain ⟨⟨p, hp⟩, hCoef⟩ := h.markedEndpointTaylorAt β hlarge hβ ξ hξ v hv j E Γ f α x φ hφ
  have hMark : HasFPowerSeriesOnBall mark p 0 (C.reserve.radius E) := hp.congr fun A _ => hSum A
  have hZero : δ 0 = 0 := sourceRGSourceFieldDifference_zero D g H V _
    (coefficientRgFirstStepSourceField_zero Q.kernel D.shell.p E) j
  refine ⟨⟨p, hMark⟩, ?_, ?_⟩
  · change (∑' z : X, (φ z * (f.val.factorial : ℂ)⁻¹) * δ 0 f.val α z.val) = _
    simp only [hZero, Pi.zero_apply, mul_zero, tsum_zero]
  intro ordinary m e hm row
  have hAdd (c : ℂ) (F : CoefficientRgFiniteSource E → ℂ)
      (hF : AnalyticAt ℂ F 0) :
      coefficientRgSourceTaylorReadout (fun t => c + F t) e = coefficientRgSourceTaylorReadout F e := by
    have hD : iteratedFDeriv ℂ m (fun t => c + F t) 0 =
        iteratedFDeriv ℂ m (fun _ : CoefficientRgFiniteSource E => c) 0 + iteratedFDeriv ℂ m F 0 :=
      iteratedFDeriv_add_apply contDiffAt_const hF.contDiffAt
    unfold coefficientRgSourceTaylorReadout
    rw [hD, iteratedFDeriv_const_of_ne hm, Pi.zero_apply, zero_add]
  have hF (z : X) : coefficientRgSourceTaylorReadout (original z) e = row z := by
    obtain ⟨_, _, _, _, _, ⟨_, hSeries, _⟩, _⟩ := C.point β hlarge hβ ξ hξ v hv
    obtain ⟨q, hq⟩ := hSeries j E f.val α z.val
    let c := φ z * (f.val.factorial : ℂ)⁻¹
    let O := (sourceRGSourceFreeInput D g H V j).value f.val α z.val
    have hScaled : AnalyticAt ℂ (child z) 0 := analyticAt_const.fun_mul hq.analyticAt
    have hc : (fun t : CoefficientRgFiniteSource E => c * (O + δ t f.val α z.val)) =
        fun t => c * O + child z t := funext fun t => mul_add _ _ _
    have hTuple := hmsosSampledShell_gaugedRunningChild_taylor_eq_intrinsic D g H V Q.kernel j
      (fun _ => True) α z.val c e hq
    simp only [ite_true] at hTuple
    change coefficientRgSourceTaylorReadout (fun t => c * (O + δ t f.val α z.val)) e = row z at hTuple
    rw [hc, hAdd _ _ hScaled] at hTuple
    rw [hChild z]
    exact hTuple
  refine ⟨(hCoef m e).1.congr (fun z => congrArg norm (hF z)), ?_⟩
  rw [hAdd ordinary mark hMark.analyticAt, ← show (fun u => ∑' z, original z u) = mark from funext hSum]
  exact (hCoef m e).2.trans (tsum_congr hF)

end TiltedIsing.Impl.Transfer

end
