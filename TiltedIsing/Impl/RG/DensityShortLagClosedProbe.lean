-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.Input3Holds
public import TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersRemergedAtomicOnTerminalCappedMatchedReferenceComponentsNear
public import TiltedIsing.Impl.RG.AtomicDensityShortLagSupply
public import TiltedIsing.Impl.RG.WardSelectedTerminalFromRemergeCaps
public import TiltedIsing.Impl.RG.DensityWardClosure
public import TiltedIsing.Impl.RG.DensityReferenceVolume
import all TiltedIsing.Impl.RG.AtomicDensityStoppedScaleCap

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Lozenge Metric Set
open TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Reference.GMT17Printed

/-- The complex scalar columns and tested Ward data on a subdisc of
the native one-source estimate. The columns use the calibrated density
of the selected chart at every shell. -/
@[expose] def Packet8ShortLagWardDataOn {ι : Type*}
    (D : ι → AdaptedInfraredCutoffData) (rNative : ℝ) (rho : ι → ℤˣ → ℂ → ℂ) : Prop :=
  ∃ r R : ℝ, 0 < r ∧ r ≤ rNative ∧ 0 < R ∧
    ∃ (uv A : ι → ℤˣ → ℂ → (ℝ × ℝ) → ℂ) (S : ι → ℤˣ → ℂ → ℕ → (ℝ × ℝ) → ℂ),
      (∀ i w g, g ∈ ball (0 : ℂ) r → ContinuousOn (uv i w g) (ball 0 R)) ∧
      (∀ i w g, g ∈ ball (0 : ℂ) r → ∀ j, ContinuousOn (S i w g j) (ball 0 R)) ∧
      (∀ i w g, g ∈ ball (0 : ℂ) r → ‖rho i w g‖ < 1 →
        Nonempty (Packet7R1ScalarColumns (fun j => packet7C3ComplexDensity (D i) g j w)
          (S i w g) R)) ∧
      (∀ i w g, g ∈ ball (0 : ℂ) r → ContinuousOn (A i w g) (ball 0 R) ∧ A i w g 0 ≠ 0 ∧
        TestedShellWardIdentity R (((w : ℤˣ) : ℤ) : ℝ) (uv i w g) (S i w g) (A i w g))

/-- The selected volume cap supplies the native disc. The complex
scalar columns and the tested Ward identity close its exponent on
the subdisc shared by the two chiralities. -/
theorem packet8_shortLagLeaf_closed_of_wardData
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let hBulk := weightedBulkLocalStatisticsInput_holds
    let hL := freeLiquidLawExistenceInput_holds
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      packet8_shortLagSelected_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    let volume (F : Family) (hF : Admissible F) :=
      let support := (I F hF).hRun.support
      selectedNativeOneSourceComplexDisc_with_finiteDensityLimits_of_proposition10
        support.val support.property hPrinted
    let disc (F : Family) (hF : Admissible F) :=
      let P := I F hF
      let hs : P.hRun.selection.s.val ≤ (volume F hF).choose := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hScale, _⟩ :=
          (hSelected F hF).choose_spec
        have hSampled : P.hRun.selection.s.val ≤
            (packet8AtomicDensityStoppedScaleCap P.hRun.support hPrinted).val :=
          hScale.trans (min_le_left ..)
        exact (packet8AtomicDensityStoppedScaleCap_spec hSampled).2.2.2.1
      (volume F hF).choose_spec.2 P.hRun.selection.P hs
    (hWardData : ∀ F (hF : Admissible F), let hDisc := disc F hF
      Packet8ShortLagWardDataOn (packet7C3SelectedChart (I F hF).hRun.selection.P)
        hDisc.choose hDisc.choose_spec.choose) →
    ∀ F hF, let P := I F hF
      ∃ r rho, Packet7C3NativeOneSourceComplexDisc (packet7C3SelectedChart P.hRun.selection.P) r rho ∧
        ∀ i w, EqOn (rho i w) (fun _ => 1) (ball 0 r) := by
  intro hBulk hL ε hε hsmall hSelected I volume disc hWardData F hF P
  obtain ⟨r, R, hr, hle, hR, uv, A, S, hUV, hShell, hColumns, hTested⟩ := hWardData F hF
  have hR1 := (disc F hF).choose_spec.choose_spec.1
  have hRestricted := packet7C3NativeOneSourceComplexDisc_restrict hR1 hr hle
  exact ⟨r, _, hRestricted, packet7C3_rho_eq_one_of_scalar_columns_and_testedWard
    hR hRestricted uv A S hUV hShell hColumns hTested⟩

end TiltedIsing.Impl.RG.Weak51
