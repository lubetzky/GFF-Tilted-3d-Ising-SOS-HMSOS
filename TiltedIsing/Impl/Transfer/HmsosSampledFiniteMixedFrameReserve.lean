-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledBulkFixedMarkReserve
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedGuardedRows
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarSuccessor
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarOrientation
import Mathlib.Tactic

/-! # Stopped mixed mass with frame-relative fixed-mark weights -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The normalized signed summand on one absolute lift of a planar
connected order. The raw contraction retains all incoming degrees. -/
@[expose] noncomputable def hmsosSampledFiniteMixed_planarOrderLift
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    {E : Finset CoefficientRgEdge} (a : CoefficientRgFiniteSource E)
    (j r : ℕ) (z : Σ f : {n : ℕ // 2 ≤ n}, Fin f.val → JetLeg × (ℤ × ℤ)) : ℂ :=
  let δ := sourceRGSourceFieldDifference D shells H V₀
    (coefficientRgFirstStepSourceField kernel D.shell.p) j a
  let O := (sourceRGSourceFreeInput D shells H V₀ j).value
  let n := z.1.val
  let α := fun i => (z.2 i).1
  let x := fun i => (z.2 i).2
  let f := hmsosSampledShell_planarRawOrder (sourceRGPairing D shells j)
  hmsosSampledFiniteMixed_liftPhase τ z * (n.factorial : ℂ)⁻¹ *
    (H.normalization j)⁻¹ ^ (n / 2) * (f (sourceRGRawAdd O δ) r n α x - f O r n α x)

/-- One connected order of the running planar increment on the numbered
quotient grid. -/
@[expose] noncomputable def hmsosSampledFiniteMixed_planarOrder
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    {E : Finset CoefficientRgEdge} (a : CoefficientRgFiniteSource E)
    {d : ℕ} (j r : ℕ) (q : HmsosSampledShellAbsoluteWord Γ d) : ℂ :=
  let F := hmsosSampledShell_projectRunningWord Γ ⁻¹' {hmsosSampledFiniteMixed_toQuotientWord Γ q}
  ∑' z : F, hmsosSampledFiniteMixed_planarOrderLift D shells H V₀ kernel τ a j r z.val

/-- The summability needed to exchange the output lifts and connected
orders. The planar endpoints converge at each lift, and the signed
increment is summable jointly in lifts and orders. -/
@[expose] def HmsosSampledFiniteMixedPlanarOrderSummabilityAt
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    {E : Finset CoefficientRgEdge} (a : CoefficientRgFiniteSource E) (d j : ℕ) : Prop :=
  let δ := sourceRGSourceFieldDifference D shells H V₀
    (coefficientRgFirstStepSourceField kernel D.shell.p) j a
  let O := (sourceRGSourceFreeInput D shells H V₀ j).value
  ∀ q : HmsosSampledShellAbsoluteWord Γ d,
    let F := hmsosSampledShell_projectRunningWord Γ ⁻¹' {hmsosSampledFiniteMixed_toQuotientWord Γ q}
    let f (r : ℕ) (V : SourceRGRawKernel) (z : F) :=
      hmsosSampledShell_planarRawOrder (sourceRGPairing D shells j) V r z.val.1.val
        (fun i => (z.val.2 i).1) (fun i => (z.val.2 i).2)
    (∀ z, Summable (fun r => f r (sourceRGRawAdd O δ) z) ∧ Summable (fun r => f r O z)) ∧
    Summable (fun p : F × ℕ =>
      ‖hmsosSampledFiniteMixed_planarOrderLift D shells H V₀ kernel τ a j p.2 p.1.val‖)

set_option backward.isDefEq.respectTransparency false in
/-- The joint lift sum justifies absolute order convergence and
identifies the signed periodized successor after exterior projection. -/
theorem hmsosSampledFiniteMixed_planarOrder_of_liftSummability
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (hKernel : ∀ S, ¬ InitialEndpointBalancedSupport S → ∀ m, kernel S m = 0)
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    {E : Finset CoefficientRgEdge} (a : CoefficientRgFiniteSource E) (d j : ℕ)
    (hSum : HmsosSampledFiniteMixedPlanarOrderSummabilityAt D shells H V₀ kernel Γ τ a d j) :
    let P (q : HmsosSampledShellAbsoluteWord Γ d) :=
      hmsosSampledFiniteMixed_planarWord D shells H V₀ kernel (j + 1) a Γ
        (hmsosSampledFiniteMixed_liftPhase τ) (hmsosSampledFiniteMixed_toQuotientWord Γ q)
    let order := hmsosSampledFiniteMixed_planarOrder D shells H V₀ kernel Γ τ a j (d := d)
    (∀ q, Summable (fun r => ‖order r q‖)) ∧
      P = hmsosSampledShell_alternatingAbsoluteRow Γ (fun q => ∑' r, order r q) := by
  intro P order
  have hOrder (q : HmsosSampledShellAbsoluteWord Γ d) :
      Summable (fun r => ‖order r q‖) ∧ P q = ∑' r, order r q := by
    let F := hmsosSampledShell_projectRunningWord Γ ⁻¹' {hmsosSampledFiniteMixed_toQuotientWord Γ q}
    let row (r : ℕ) (z : F) := hmsosSampledFiniteMixed_planarOrderLift D shells H V₀ kernel τ a j r z.val
    obtain ⟨hEndpoint, hJoint⟩ := hSum q
    change Summable (fun p : F × ℕ => ‖row p.2 p.1‖) at hJoint
    have h := (summable_prod_of_nonneg (f := fun p : ℕ × F => ‖row p.1 p.2‖)
      (fun _ => norm_nonneg _)).mp hJoint.prod_symm
    refine ⟨h.2.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_), ?_⟩
    · exact norm_tsum_le_tsum_norm (h.1 r)
    · exact hmsosSampledFiniteMixed_planarWord_succ_eq_orderSum D shells H V₀ kernel j a Γ
        (hmsosSampledFiniteMixed_liftPhase τ) (hmsosSampledFiniteMixed_toQuotientWord Γ q)
        hEndpoint hJoint
  refine ⟨fun q => (hOrder q).1, ?_⟩
  rw [← funext (fun q => (hOrder q).2)]
  exact (hmsosSampledFiniteMixed_planarWord_alternating_of_balancedKernel D shells H V₀ kernel
    hKernel (j + 1) a Γ τ d).symm

/-- The quantitative inputs to the mixed comparison at the actual
measured and periodized planar histories. The ordinary defect is measured
with the same kinetic input in the two charts. The planar order retains
the connected factorial and all incoming degrees (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] def HmsosSampledFiniteMixedFrameComparisonAt
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {d n : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (G : HmsosCanonicalSampledShells d) (κChart ρframe w : ℝ)
    (U Uplanar : ℕ → FiniteVolumeJetChart Γ)
    (K₀ : HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (N : ℝ) (J : ℕ) {E : Finset CoefficientRgEdge} (a : CoefficientRgFiniteSource E)
    (b c B₀ B₁ L η : ℝ) : Prop :=
  let s := infraredScale D.shell
  let Rsize := N * D.shell.dStar.val
  let P j (q : HmsosSampledShellAbsoluteWord Γ d) :=
    hmsosSampledFiniteMixed_planarWord D shells H V₀ kernel j a Γ
      (hmsosSampledFiniteMixed_liftPhase τ) (hmsosSampledFiniteMixed_toQuotientWord Γ q)
  let W j := hmsosSampledFiniteMixed_spatialWeight Γ w ρframe (s j) (d := d)
  let K := hmsosSampledShell_gridWordHistory Γ τ grid site G κChart ρframe s U K₀
  let row j := hmsosSampledShell_gridOrderRow Γ τ grid site G j κChart ρframe (s j) (U j)
  let finite j r (q : HmsosSampledShellAbsoluteWord Γ d) :=
    (G.fieldScale j) ^ (2 * (q.1.val + 1)) * (row j (K j) r q - row j 0 r q)
  let marked j := ∑ q, W j q * ‖K j q - P j q‖
  let vacuum j := ‖U j - Uplanar j‖
  let order j r (q : HmsosSampledShellAbsoluteWord Γ d) :=
    hmsosSampledFiniteMixed_planarOrder D shells H V₀ kernel Γ τ a j r q
  (∀ j < J, vacuum j ≤ B₀ * Real.exp (-c * Real.sqrt (dyadicScale j * Rsize))) ∧
  marked 0 ≤ B₁ * dyadicSourceTerm (3 / 4) c Rsize 0 ∧
  ∀ j < J, marked j ≤ η →
    HmsosSampledFiniteMixedPlanarOrderSummabilityAt D shells H V₀ kernel Γ τ a d j ∧
    Summable (fun r => ∑ q, W (j + 1) q * ‖finite j r q - order j r q‖) ∧
    (∑' r, ∑ q, W (j + 1) q * ‖finite j r q - order j r q‖) ≤
      Real.exp (b * Real.log 2) * marked j + L * dyadicWeight (3 / 4) (j + 1) * vacuum j +
        B₁ * dyadicSourceTerm (3 / 4) c Rsize (j + 1)

set_option backward.isDefEq.respectTransparency false in
/-- The wider fixed-mark witness gives the planar part of the stopped
row estimates at the actual receiving degree. The spatial reserve also
leaves the lift exponent available for the signed order comparison. -/
theorem hmsosSampledFiniteMixedRowsAt_of_frameReserve_and_orderComparison
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (hKernel : ∀ S, ¬ InitialEndpointBalancedSupport S → ∀ m, kernel S m = 0)
    (A : HmsosSampledFixedMarkReserve) (hA : A.At D shells H V₀ kernel)
    {ρframe w cLift : ℝ} (hρ : 0 < ρframe) (hw : 0 ≤ w) (hcLift : 0 ≤ cLift)
    (hDegree : (5 / 4 : ℝ) * ρframe ≤ A.ρ.val) (hSpatial : w + cLift ≤ A.κ.val)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ f x, ‖τ f x‖ = 1)
    {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (G : HmsosCanonicalSampledShells d) (κChart : ℝ) (U Uplanar : ℕ → FiniteVolumeJetChart Γ)
    (K₀ : HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (N : ℝ) (hN : 1 ≤ N) (hd : N ≤ d) (J : ℕ) (hs : infraredScale D.shell J ≤ 1)
    {E : Finset CoefficientRgEdge} (a : CoefficientRgFiniteSource E)
    (rClosed : ℝ) (ha : ‖a‖ ≤ rClosed) (hrClosed : rClosed < A.radius E)
    (b c B₀ B₁ L η : ℝ)
    (hComparison : HmsosSampledFiniteMixedFrameComparisonAt D shells H V₀ kernel
      Γ τ grid site G κChart ρframe w U Uplanar K₀ N J a b c B₀ B₁ L η) :
    HmsosSampledFiniteMixedRowsAt Γ τ grid site G κChart ρframe (infraredScale D.shell) U K₀
      D.shell N J b c B₀ B₁ L η (2 * (A.dmax.val * A.B.val)) := by
  let ε := ρframe / A.ρ.val
  have hε : 0 < ε := div_pos hρ A.ρ.property
  have hε' : ε ≤ 4 / 5 := by
    apply (div_le_iff₀ A.ρ.property).2
    linarith
  have hr : ε * A.ρ.val = ρframe := div_mul_cancel₀ _ A.ρ.property.ne'
  have hκ : w ≤ A.κ.val := (le_add_of_nonneg_right hcLift).trans hSpatial
  obtain ⟨hD, hAnalytic, hGrowth⟩ := hA
  have h := hmsosSampledFiniteMixedRowsAt_of_fixedMarkGrowth_and_orderComparison D shells H V₀ kernel
    (κ := w) (ηDegree := ε) hw hκ A.ρ.property hε hε' A.growth.property.le A.growth_le
    A.B.property.le A.R.property hD A.radius A.radius_pos A.packed hAnalytic hGrowth
    Γ τ hτ grid site G κChart U K₀ N hN hd J hs a rClosed ha hrClosed b c B₀ B₁ L η
    (hmsosSampledFiniteMixed_planarOrder D shells H V₀ kernel Γ τ a) (fun j => ‖U j - Uplanar j‖)
  dsimp only at h
  rw [hr] at h
  refine h hComparison.1 hComparison.2.1 ?_
  intro j hj hsmall
  obtain ⟨hSum, hDefect, hBound⟩ := hComparison.2.2 j hj hsmall
  obtain ⟨hPlanar, hReadout⟩ := hmsosSampledFiniteMixed_planarOrder_of_liftSummability
    D shells H V₀ kernel hKernel Γ τ a d j hSum
  exact ⟨hPlanar, hDefect, hReadout, hBound⟩

/-- At any guarded sampled frame with the wider witness, the mixed comparison
gives the incoming engineering mass at the stop. The size threshold and the
mass bound precede the member, twist, size and amplitude. The radius guard
will be instantiated by the common closed comparison disc (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledFiniteMixedMass_atStop_of_frameReserve_and_orderComparison
    (A : HmsosSampledFixedMarkReserve) (ρframe lo b c c' B₀ B₁ L η dmin : ℝ)
    (hρ : 0 < ρframe) (hlo : 0 < lo) (hc' : 0 < c') (hcc' : c' < c)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hL : 0 ≤ L) (hη : 0 < η) (hdmin : 0 < dmin) :
    ∃ outer Ubound : ℝ, 0 < outer ∧ 0 < Ubound ∧
    ∀ [LinearOrder FieldOccurrence]
      (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
      (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
      (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ),
      (∀ S, ¬ InitialEndpointBalancedSupport S → ∀ m, kernel S m = 0) →
      A.At D shells H V₀ kernel →
    ∀ (w cLift : ℝ), 0 ≤ w → 0 ≤ cLift →
      (5 / 4 : ℝ) * ρframe ≤ A.ρ.val → w + cLift ≤ A.κ.val →
    ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
      (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ f x, ‖τ f x‖ = 1) →
    ∀ {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
      (G : HmsosCanonicalSampledShells d) (κChart : ℝ) (U Uplanar : ℕ → FiniteVolumeJetChart Γ)
      (K₀ : HmsosSampledShellAbsoluteWord Γ d → ℂ) (N : ℝ) (J : ℕ),
      1 ≤ N → N ≤ d → infraredScale D.shell J ≤ 1 →
      dmin ≤ D.shell.dStar.val → outer ≤ N * D.shell.dStar.val →
      lo ≤ N * infraredScale D.shell (J + 1) →
    ∀ {E : Finset CoefficientRgEdge} (a : CoefficientRgFiniteSource E) (rClosed : ℝ),
      ‖a‖ ≤ rClosed → rClosed < A.radius E →
      HmsosSampledFiniteMixedFrameComparisonAt D shells H V₀ kernel Γ τ grid site G
        κChart ρframe w U Uplanar K₀ N J a b c B₀ B₁ L η →
      let s := infraredScale D.shell (J + 1)
      let K := hmsosSampledShell_gridWordHistory Γ τ grid site G κChart ρframe
        (infraredScale D.shell) U K₀
      (∑ q, hmsosSampledFiniteMixedWeight Γ s ρframe q * ‖K J q‖) ≤ Ubound * Real.sqrt s := by
  obtain ⟨outer, Ubound, hOuter, hUbound, hstop⟩ :=
    hmsosSampledFiniteMixedMass_atStop_of_outerSize_and_orderComparison lo b c c' B₀ B₁ L η
      (2 * (A.dmax.val * A.B.val)) dmin hlo hc' hcc' hB₀ hB₁ hL hη
      (mul_nonneg (by norm_num) (mul_nonneg A.dmax.property.le A.B.property.le)) hdmin
  refine ⟨outer, Ubound, hOuter, hUbound, ?_⟩
  intro _ D shells H V₀ kernel hKernel hA w cLift hw hcLift hDegree hSpatial Γ _ τ hτ
    d n grid site G κChart U Uplanar K₀ N J hN hd hs hdmin hSize hFloor E a rClosed ha hrClosed hComparison
  have hRows := hmsosSampledFiniteMixedRowsAt_of_frameReserve_and_orderComparison D shells H V₀ kernel
    hKernel A hA hρ hw hcLift hDegree hSpatial Γ τ hτ grid site G κChart U Uplanar K₀ N hN hd J hs
    a rClosed ha hrClosed b c B₀ B₁ L η hComparison
  exact hstop D.shell N J (zero_le_one.trans hN) hdmin hSize hFloor Γ τ grid site G κChart ρframe
    (infraredScale D.shell) U K₀ hRows

end TiltedIsing.Impl.Transfer

end
