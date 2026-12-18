-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagRowsProbe
public import TiltedIsing.Impl.RG.DensityShortLagWardVolume
public import TiltedIsing.Impl.RG.DensityShortLagWardEndpoints
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn
import all TiltedIsing.Impl.RG.AtomicDensityStoppedScaleCap

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Finset Lozenge MeasureTheory Metric Packet3 Set
open Weak51.FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Reference.GMT17Printed
open TiltedIsing.Impl.HoneycombParity TiltedIsing.Impl.Brouwer
open scoped ContDiff Topology

/-- Signed primitive comparison with the moving native birth column. -/
@[expose] def Packet8ShortLagPrimitiveComparisonOn
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) : Prop :=
  ∃ E : ℝ, Packet8AtomicEventuallyOn P (fun {β x y} {_ hx} A J =>
      let T := A.trajectory
      let g := J.inverse T.quarticLimit
      let d := P.nativeScale β ⟨(x, y), hx⟩
      ∀ (r : Fin 3) j k, k ≤ j → 4 * (j - k) < j →
        ∀ (flavor : Fin 2) (b : Fin 2 × Fin 2),
        let w := packet7C3Chirality (referenceLatticeOrientedFlavor T.native flavor)
        let path := ∑ t ∈ Finset.range (j+1), decay (1 / 4)^(j-t) * decay (1 / 8)^t
        ∀ᶠ L : ℝ in atTop,
          ‖(packet8NativeRunYPhysical T).toPrimitive.unitMatrix j k (0, r) (flavor, flavor) b -
            (if b = (flavor, flavor) then nativeBirthColumn T.native g w L j k else 0)‖ ≤
            E * d * path * decay (1 / 4)^(j-k))

/-- Spatial continuity of the three profiles and the Ward amplitude at zero. -/
@[expose] def Packet8ShortLagWardProfiles {ι : Type*} (r R : ℝ)
    (uv A : ι → ℤˣ → ℂ → (ℝ × ℝ) → ℂ) (S : ι → ℤˣ → ℂ → ℕ → (ℝ × ℝ) → ℂ) : Prop :=
  (∀ i w g, g ∈ ball (0 : ℂ) r → ContinuousOn (uv i w g) (ball 0 R)) ∧
  (∀ i w g, g ∈ ball (0 : ℂ) r → ∀ j, ContinuousOn (S i w g j) (ball 0 R)) ∧
  (∀ i w g, g ∈ ball (0 : ℂ) r → ContinuousOn (A i w g) (ball 0 R) ∧ A i w g 0 ≠ 0)

/-- Volume limits of the signed shell identity and the two uniform column prices. -/
@[expose] def Packet8ShortLagMovingColumns {ι : Type*} (D : ι → AdaptedInfraredCutoffData)
    (rho : ι → ℤˣ → ℂ → ℂ) (r R : ℝ) (S : ι → ℤˣ → ℂ → ℕ → (ℝ × ℝ) → ℂ) : Prop :=
  ∀ i w g, g ∈ ball (0 : ℂ) r → ‖rho i w g‖ < 1 →
      ∃ B : ℝ, 0 ≤ B ∧ ∃ (SL initialL : ℝ → ℕ → (ℝ × ℝ) → ℂ)
        (columnL : ℝ → ℕ → ℕ → (ℝ × ℝ) → ℂ)
        (initial : ℕ → (ℝ × ℝ) → ℂ) (column : ℕ → ℕ → (ℝ × ℝ) → ℂ),
        (∀ j p, p ∈ ball 0 R → Tendsto (fun L => SL L j p) atTop (𝓝 (S i w g j p))) ∧
        (∀ j p, p ∈ ball 0 R → Tendsto (fun L => initialL L j p) atTop (𝓝 (initial j p))) ∧
        (∀ j t, t ≤ j → ∀ p, p ∈ ball 0 R →
          Tendsto (fun L => columnL L j t p) atTop (𝓝 (column j t p))) ∧
        (∀ j p, p ∈ ball 0 R → ∀ᶠ L in atTop, SL L j p = initialL L j p +
          ∑ t ∈ range (j+1), nativeFiniteDensity (D i) g w L t * columnL L j t p) ∧
        (∀ j p, p ∈ ball 0 R → ∀ᶠ L in atTop, ‖initialL L j p‖ ≤ B * decay (1/4)^j) ∧
        (∀ j t, t ≤ j → ∀ p, p ∈ ball 0 R → ∀ᶠ L in atTop,
          ‖columnL L j t p‖ ≤ B * decay (1/4)^(j-t))

/-- Holomorphic terminal sum of the tested shell profiles. -/
@[expose] def Packet8ShortLagTerminalTests {ι : Type*} (r R : ℝ)
    (S : ι → ℤˣ → ℂ → ℕ → (ℝ × ℝ) → ℂ) : Prop :=
  ∀ i w (φ : (ℝ × ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ ball (0 : ℝ × ℝ) R \ {0} →
    ∃ terminal : ℂ → ℂ, AnalyticOnNhd ℂ terminal (ball 0 r) ∧
      ∀ g ∈ ball (0 : ℂ) r, HasSum (fun j => ∫ p, φ p • S i w g j p) (terminal g)

/-- Identification of the two tested sides on the real overlap. -/
@[expose] def Packet8ShortLagRealWard {ι : Type*} (R s : ℝ)
    (uv A : ι → ℤˣ → ℂ → (ℝ × ℝ) → ℂ) (S : ι → ℤˣ → ℂ → ℕ → (ℝ × ℝ) → ℂ) : Prop :=
  ∀ i w (g : ℝ), |g| < s →
      TestedShellWardIdentity R (((w : ℤˣ) : ℤ) : ℝ) (uv i w g) (S i w g) (A i w g)

/-- Assemble the two leaf binders on the canonical selection. The Ward
hypotheses share the same profiles, chart, and radii. -/
theorem packet8_shortLagLeaf_rows_and_closed_of_checklist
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
    let endpoints (F : Family) (hF : Admissible F) (R : ℝ) :=
      let member := (I F hF).hRun.selection.P
      packet8_shortLagWardEndpointTests_of_selectedMember member
        (fun i => (packet7C3Parameters (packet7C3SelectedChart member i)).toWard 0)
        (disc F hF).choose_spec.choose_spec.1.1 R
    (hComparison : ∀ F hF, Packet8ShortLagPrimitiveComparisonOn (I F hF)) →
    (hWard : ∀ F hF, let hDisc := disc F hF
      let D := packet7C3SelectedChart (I F hF).hRun.selection.P
      ∃ R > 0, let hEndpoints := endpoints F hF R
        let uv := hEndpoints.choose_spec.2.2.choose
        let A := hEndpoints.choose_spec.2.2.choose_spec.choose
        ∃ r s : ℝ, 0 < r ∧ r ≤ hEndpoints.choose ∧ 0 < s ∧ s ≤ r ∧ ∃ S,
          (∀ i w g, g ∈ ball (0 : ℂ) r → ∀ j, ContinuousOn (S i w g j) (ball 0 R)) ∧
          Packet8ShortLagMovingColumns D hDisc.choose_spec.choose r R S ∧
          Packet8ShortLagTerminalTests r R S ∧
          Packet8ShortLagRealWard R s uv A S) →
    (∀ F hF, ∃ K C θ E : ℝ, 1 ≤ C ∧ 0 < θ ∧ θ < (2 : ℝ) ^ (-(3 / 4 : ℝ)) ∧
      Packet8AtomicPhysicalShortLagOn (I F hF) K C θ E) ∧
    (∀ F hF, let P := I F hF
      ∃ r rho, Packet7C3NativeOneSourceComplexDisc (packet7C3SelectedChart P.hRun.selection.P) r rho ∧
        ∀ i w, EqOn (rho i w) (fun _ => 1) (ball 0 r)) := by
  intro hBulk hL ε hε hsmall hSelected I volume disc endpoints hComparison hWard
  constructor
  · apply packet8_shortLagLeaf_rows_of_countedRows hksw hPrinted
    intro F hF
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFlow, _⟩ :=
      (hSelected F hF).choose_spec
    obtain ⟨κ, ρ, B, Q, hQ, hAlong⟩ := hFlow
    obtain ⟨E, hSigned⟩ := hComparison F hF
    exact ⟨κ, ρ, B, Q, E, hQ, hAlong, hSigned⟩
  · apply packet8_shortLagLeaf_closed_of_wardData hksw hPrinted
    intro F hF
    obtain ⟨R, hR, r, s, hr, hSub, hs, _, S, hShell, hMoving, hTerminal, hReal⟩ :=
      hWard F hF
    let hEndpoints := endpoints F hF R
    let uv := hEndpoints.choose_spec.2.2.choose
    let A := hEndpoints.choose_spec.2.2.choose_spec.choose
    obtain ⟨hUV, hAmplitude, _, hTests, _⟩ := hEndpoints.choose_spec.2.2.choose_spec.choose_spec
    have hBall : ball (0 : ℂ) r ⊆ ball 0 hEndpoints.choose := ball_subset_ball hSub
    refine Packet8ShortLagWardDataOn.of_movingColumns_and_realOverlap
      hr (hSub.trans hEndpoints.choose_spec.2.1) hR hs uv A S
      (disc F hF).choose_spec.choose_spec.2 (fun i w g hg => hUV i w g (hBall hg)) hShell
      (fun i w g hg => hAmplitude i w g (hBall hg)) hMoving ?_ hReal
    intro i w φ hφ hCompact hSupport
    obtain ⟨terminal, hHolomorphic, hSum⟩ := hTerminal i w φ hφ hCompact hSupport
    obtain ⟨hUVTest, hAmplitudeTest⟩ := hTests i w φ hφ hCompact hSupport
    exact ⟨terminal, hHolomorphic, hSum, hUVTest.mono hBall, hAmplitudeTest.mono hBall⟩

end TiltedIsing.Impl.RG.Weak51
