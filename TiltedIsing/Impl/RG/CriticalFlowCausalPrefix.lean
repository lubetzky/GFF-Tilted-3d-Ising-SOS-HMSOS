-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCausalNormalizationComparison
public import TiltedIsing.Impl.RG.CriticalFlowFixedDispersionStatement
import TiltedIsing.Impl.RG.JetKernelTrimScalar
import Mathlib.Tactic

/-! # Causal dependence of the fixed-dispersion recursion, §5.4.2 [`sec:critical-flow`] -/

public section
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- Absorption at scale `j+1` needs only the prescribed quartics through
`j`. The initial normalized factor is independent of the history. -/
theorem sourceCriticalNormalization_prefix
    (D : AdaptedInfraredCutoffData) (initial : Fin 2 → (ℝ × ℝ) → ℂ)
    {l l' : CriticalQuarticHistory} (j : ℕ) (hl : ∀ k ≤ j, l k = l' k) :
    let R := sourceCriticalNormalization D initial l
    let R' := sourceCriticalNormalization D initial l'
    (∀ k ≤ j+1, R.z k = R'.z k) ∧
    (∀ k ≤ j+1, R.Z k = R'.Z k) := by
  let R := sourceCriticalNormalization D initial l
  let R' := sourceCriticalNormalization D initial l'
  have hz (k : ℕ) (hk : k ≤ j+1) : R.z k = R'.z k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => exact R.z_zero.trans R'.z_zero.symm
      | succ n =>
        have hn : n ≤ j := Nat.le_of_succ_le_succ hk
        rw [(R.step n).1, (R'.step n).1]
        have hl' : (fun i : Fin (n+1) => l i.val) = (fun i : Fin (n+1) => l' i.val) :=
          funext fun i => hl i.val ((Nat.le_of_lt_succ i.isLt).trans hn)
        have hz' : (fun i : Fin (n+1) => R.z i.val) = (fun i : Fin (n+1) => R'.z i.val) :=
          funext fun i => ih i.val i.isLt (i.isLt.le.trans hk)
        exact congrArg₂ (fun a b => criticalReferenceScalarReadout D n
          (criticalReferenceUnrescaled D initial (criticalExtendPrefix a) (criticalExtendPrefix b) n))
          hl' hz'
  exact ⟨hz, fun k hk =>
    criticalCumulativeNormalization_congr_prefix k (fun i hi => hz i (hi.trans hk))⟩

/-- The beta in the authoritative fixed-dispersion statement is causal.
Step `j` uses the absorbed ratios through `j`, reads the next scalar from
the reference prefix, then updates the physical quadratic and quartic jets. -/
theorem sourceCausalCriticalBeta_congr_prefix
    (D : AdaptedInfraredCutoffData) (full reference : Fin 2 → (ℝ × ℝ) → ℂ)
    (V : JetKernel D.shell.p) {H H' : SourceCriticalHistory} (j : ℕ)
    (hq : ∀ k ≤ j, H.q k = H'.q k) (hl : ∀ k ≤ j, H.lambda k = H'.lambda k) :
    sourceCausalCriticalBeta D full reference V H j =
      sourceCausalCriticalBeta D full reference V H' j := by
  let R := sourceCriticalNormalization D reference H.lambda
  let R' := sourceCriticalNormalization D reference H'.lambda
  obtain ⟨hz, hZ⟩ := sourceCriticalNormalization_prefix D reference j hl
  change (∀ k ≤ j+1, R.z k = R'.z k) at hz
  change (∀ k ≤ j+1, R.Z k = R'.Z k) at hZ
  let g := criticalCausalShells D full R.z R.Z false
  let g' := criticalCausalShells D full R'.z R'.Z false
  let A := sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k+1) : ℂ))
  let A' := sourceCriticalPrescribedHistory H' (fun k => 1 + (R'.z (k+1) : ℂ))
  have hg (k : ℕ) (hk : k ≤ j) : g k = g' k :=
    criticalCausalShells_congr_prefix D full false k
      (fun i hi => hz i (hi.trans (hk.trans (Nat.le_succ j))))
      (fun i hi => hZ i (hi.trans (hk.trans (Nat.le_succ j))))
  have hA (k : ℕ) (hk : k ≤ j) : A.localCoefficients k = A'.localCoefficients k := by
    simp only [A, A', sourceCriticalPrescribedHistory, hq k hk, hl k hk]
  have hζ (k : ℕ) (hk : k ≤ j) : A.normalization k = A'.normalization k := by
    simp only [A, A', sourceCriticalPrescribedHistory, hz (k+1) (Nat.succ_le_succ hk)]
  have hI := sourceRGIntegratedKernel_congr_prefix D V (j+1)
    (H := A) (H' := A') (g := g) (g' := g')
    (fun k hk => hg k (Nat.le_of_lt_succ hk))
    (fun k hk => hA k (Nat.le_of_lt_succ hk))
    (fun k hk => hζ k (Nat.le_of_lt_succ hk))
  have hB : sourceRGCriticalBeta D g A V j = sourceRGCriticalBeta D g' A' V j := by
    simp only [sourceRGCriticalBeta, sourceRGIntegratedAction, hI, hA j le_rfl]
  let adjust (B : JetLocalCoefficients) (z : ℝ) : JetLocalCoefficients :=
    { B with slope := fun w a => B.slope w a - (z : ℂ) *
        linearDispersion D.shell w (jetMomentumBasis a) / (1 + (z : ℂ)) }
  change adjust (sourceRGCriticalBeta D g A V j) (R.z (j+1)) =
    adjust (sourceRGCriticalBeta D g' A' V j) (R'.z (j+1))
  rw [hB, hz (j+1) le_rfl]

/-- At the first reference prefix the initial remainder is zero in
both implementations. Signed integration therefore gives the same
unrescaled kernel, prior to scalar extraction. -/
theorem criticalReferenceUnrescaled_zero_eq_canonical
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℝ) :
    criticalReferenceUnrescaled (criticalHalfCutoff D)
      (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) true) l z 0 =
      criticalCanonicalReferenceUnrescaled D l z 0 := by
  rw [criticalReferenceUnrescaled_eq_outer]
  letI : JetSamplingKernel := jetF54SamplingKernel D
  let p := D.shell.p
  let s := infraredScale D.shell 0
  have htrim : (JetKernel.zero p).trim D.shell 0 = JetKernel.zero p := by
    have h (K : JetKernel p) : K.smul 0 = JetKernel.zero p := by
      apply JetKernel.ext_value
      funext n a x
      change 0 * K.value n a x = 0
      exact zero_mul _
    have he := (JetKernel.zero p).trim_smul 0 D.shell 0
    rw [h, h] at he
    exact he
  have hrem : sourceRGRemainder s (JetKernel.zero p) = JetKernel.zero p := by
    apply JetKernel.ext_value
    funext n a x
    simp [sourceRGRemainder, JetKernel.add, JetKernel.smul, JetKernel.zero, JetKernel.localize,
      JetKernel.localReadout, JetKernel.symbol, jetLocalQuadratic, jetLocalQuartic,
      JetKernel.finSum, JetKernel.onsite]
  dsimp only [p, s] at htrim hrem
  simp only [criticalCanonicalReferenceUnrescaled, criticalCanonicalReadoutHistory,
    criticalPureReferenceHistory, sourceRGGaussianStep, sourceRGIntegratedKernel,
    JetKernelIntegration.flowInput, JetKernelIntegration.irrelevantFlow, htrim, hrem]
  unfold criticalOuterHistory
  simp only [Pi.zero_apply, zero_div]
  rfl

/-- Coordinate uniqueness implies uniqueness of the physical history
in precisely the manuscript's ball, with its prescribed initial quartic. -/
theorem sourceCriticalHistory_existsUnique_of_coordinates
    (B : SourceCriticalHistory → ℕ → JetLocalCoefficients) {t ρ : ℝ} (hρ : 0 ≤ ρ)
    (x : SourceCriticalCoordinates) (hx : ‖x‖ ≤ ρ)
    (hreal : SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x))
    (hstep : SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t x))
    (huniq : ∀ y : SourceCriticalCoordinates, ‖y‖ ≤ ρ →
      SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t y) →
      SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t y) → y = x) :
    ∃! H : SourceCriticalHistory, H.lambda 0 = t ∧
      criticalFlowQuadraticHistoryNorm H ≤ ENNReal.ofReal ρ ∧
      criticalFlowQuarticIncrementNorm H ≤ ρ ∧
      SourceCriticalHistoryReal H ∧ SourceCriticalForwardStep B H := by
  let H₀ := sourceCriticalHistoryOfCoordinates t x
  obtain ⟨ht,hq,hquartic⟩ := (criticalFlowHistory_inBall_iff_coordinates H₀ t hρ).mpr
    ⟨x, hx, rfl, rfl⟩
  refine ⟨H₀, ⟨ht,hq,hquartic,hreal,hstep⟩, ?_⟩
  rintro H ⟨ht',hq',hquartic',hr',hs'⟩
  obtain ⟨y,hy,hqy,hquarticy⟩ :=
    (criticalFlowHistory_inBall_iff_coordinates H t hρ).mp ⟨ht',hq',hquartic'⟩
  have ext (G G' : SourceCriticalHistory) (hq : G.q = G'.q) (hquartic : G.lambda = G'.lambda) :
      G = G' := by
    cases G
    cases G'
    cases hq
    cases hquartic
    rfl
  have hy' : H = sourceCriticalHistoryOfCoordinates t y := ext _ _ hqy hquarticy
  subst H
  exact congrArg (sourceCriticalHistoryOfCoordinates t) (huniq y hy hr' hs')

end TiltedIsing.Impl.RG
