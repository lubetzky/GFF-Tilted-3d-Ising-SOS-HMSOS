-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardPlanePairingTransport
public import TiltedIsing.Impl.RG.WardPrefixTransport
public import TiltedIsing.External.WeightedBulkLocalStatistics
public import TiltedIsing.External.FreeLiquidLawExistence
public import TiltedIsing.Impl.Brouwer.FixedPointInput
public import TiltedIsing.Impl.HoneycombParity.SignFormula
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardReferenceBridge
public import TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersRemergedAtomicOnMarkedBudgetAndSourceShell
public import TiltedIsing.Impl.RG.SchwartzTerminalCompact
public import TiltedIsing.Impl.RG.TerminalShellAnalyticEventual
import TiltedIsing.Impl.RG.AtomicWardFromMemberDiscOn
import TiltedIsing.Impl.Reference.W4UniformChartBounds

/-! # Ward comparison from the signed anchored shell limits -/

public section

open Filter Set
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51

/-- Anchored signed shell limits identify the fixed-stop Ward terminal value
using a common limit of the tested prefix plus terminal. -/
private theorem wardPair_of_anchored_and_prefix
    (D : AdaptedInfraredCutoffData) (P : GMT20WardTorusParameters) (g r : ℝ)
    (hAnchored : ∃ μ f, Packet8AtomicAnchored D g r μ f)
    (hTestsAt : ∀ (a b : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
      Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
      let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
      let f₁ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)
      let f₂ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)
      let S L := packet7C3WardTestedShellScalar D (g : ℂ) L
        (packet8ChiralitySign a) (packet8ChiralitySign b) (f₁ L) (f₂ L)
      let T L := packet7C3WardTestedTerminalScalar D (g : ℂ) L
        (packet8ChiralitySign a) (packet8ChiralitySign b) (f₁ L) (f₂ L)
      let φ p := packet8ProfileFourier J₁ ((packet7C3Parameters D).chart (-p)) *
        packet8ProfileFourier J₂ ((packet7C3Parameters D).chart p)
      let value := packet7C3WardTestedPlaneValue D P
        (packet8ChiralitySign a) (packet8ChiralitySign b) φ (g : ℂ)
      (∀ j, packet9ShellScalarAt D g J j =ᶠ[atTop] fun L => S L j) ∧
      (∃ C q : ℝ, 0 ≤ q ∧ q < 1 ∧
        ∀ H, ∀ᶠ L : Ici (1 : ℝ) in atTop, ‖T L.val H‖ ≤ C * q ^ H) ∧
      ∃ uv : ℂ, Tendsto (packet9UVScalarAt D g J) atTop (𝓝 uv) ∧
        ∀ H, Tendsto (fun L : Ici (1 : ℝ) => (∑ j ∈ Finset.range H, S L.val j) + T L.val H)
          atTop (𝓝 (value - uv))) :
    Packet8WardMultiplierInputPair D g r := by
  obtain ⟨μ, f, _, _, hAnchored⟩ := hAnchored
  obtain ⟨κ, hPair⟩ := packet8WardTestedPlaneValue_eq_pairing D P g
  refine ⟨κ, fun a b ψ J₁ J₂ hTests => ?_⟩
  let f₁ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)
  let f₂ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)
  let φ p := packet8ProfileFourier J₁ ((packet7C3Parameters D).chart (-p)) *
    packet8ProfileFourier J₂ ((packet7C3Parameters D).chart p)
  let value := packet7C3WardTestedPlaneValue D P
    (packet8ChiralitySign a) (packet8ChiralitySign b) φ (g : ℂ)
  obtain ⟨hTransport, ⟨C, q, hq₀, hq₁, hBound⟩, uv, hUV, hFull⟩ :=
    hTestsAt a b ψ J₁ J₂ hTests
  let S L := packet7C3WardTestedShellScalar D (g : ℂ) L
    (packet8ChiralitySign a) (packet8ChiralitySign b) (f₁ L) (f₂ L)
  let T L := packet7C3WardTestedTerminalScalar D (g : ℂ) L
    (packet8ChiralitySign a) (packet8ChiralitySign b) (f₁ L) (f₂ L)
  have hVal : Tendsto (fun L : Ici (1 : ℝ) => L.val) atTop atTop :=
    (tendsto_comp_val_Ici_atTop (f := id) (a := (1 : ℝ))).mpr tendsto_id
  have hShell (j : ℕ) : ∃ s, Tendsto (fun L : Ici (1 : ℝ) => S L.val j) atTop (𝓝 s) := by
    have hSigned := hAnchored j a b ψ J₁ J₂ hTests
    change Tendsto (packet9ShellScalarAt D g
      (packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂) j) atTop _ at hSigned
    have hEq : packet9ShellScalarAt D g
        (packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂) j =ᶠ[atTop]
          (fun L => S L j) := hTransport j
    exact ⟨_, (hSigned.congr' hEq).comp hVal⟩
  choose shell hShell using hShell
  rw [← hPair a b hTests]
  exact packet8WardPlanePair_of_prefixVolumes_and_geometricTerminal D g a b J₁ J₂
    value uv shell C q hq₀ hq₁ hUV hTransport hShell hFull hBound

/-- Supply the Ward binder on the selected stopped run from the
supported transport and terminal estimates and the signed volume limits. -/
theorem packet8WardSupply_markedBudgetAndSourceShell_of_testedLimits
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let hSelected (F : Family) (hF : Admissible F) :=
      packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndSourceShell
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    let hCaps (F : Family) (hF : Admissible F) := (hSelected F hF).choose_spec.2.2.1
    (hSignedVolumeLimits : ∀ F hF, Packet8AtomicMemberAnchoredLimitsOn (I F hF)) →
    (hWardEstimates : ∀ F hF, ∃ R cap : ℝ, 0 < R ∧ 0 < cap ∧
      ∀ i, let D := packet7C3SelectedChart (I F hF).hRun.selection.P i
        ∀ (g r : ℝ), (g : ℂ) ∈ Metric.ball (0 : ℂ) R → 0 < r → r ≤ cap →
          (∀ k, ‖nativeStepRatio D (g : ℂ) k‖ < 1) →
          (∀ k, ∀ᶠ L : ℝ in atTop, nativeReceivingVacuum D (g : ℂ) L k ≠ 0) →
          ∀ (a b : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
              Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
              let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
              let f₁ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)
              let f₂ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)
              let S L := packet7C3WardTestedShellScalar D (g : ℂ) L
                (packet8ChiralitySign a) (packet8ChiralitySign b) (f₁ L) (f₂ L)
              let T L := packet7C3WardTestedTerminalScalar D (g : ℂ) L
                (packet8ChiralitySign a) (packet8ChiralitySign b) (f₁ L) (f₂ L)
              let φ p := packet8ProfileFourier J₁ ((packet7C3Parameters D).chart (-p)) *
                packet8ProfileFourier J₂ ((packet7C3Parameters D).chart p)
              let value := packet7C3WardTestedPlaneValue D ((packet7C3Parameters D).toWard g)
                (packet8ChiralitySign a) (packet8ChiralitySign b) φ (g : ℂ)
              (∀ j, packet9ShellScalarAt D g J j =ᶠ[atTop] fun L => S L j) ∧
              (∃ C q : ℝ, 0 ≤ q ∧ q < 1 ∧
                ∀ H, ∀ᶠ L : Ici (1 : ℝ) in atTop, ‖T L.val H‖ ≤ C * q ^ H) ∧
              ∃ uv : ℂ, Tendsto (packet9UVScalarAt D g J) atTop (𝓝 uv) ∧
                ∀ H, Tendsto (fun L : Ici (1 : ℝ) => (∑ j ∈ Finset.range H, S L.val j) + T L.val H)
                  atTop (𝓝 (value - uv))) →
    Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicRadius (Packet8AtomicWardOn P)) := by
  intro hSelected I hCaps hSignedVolumeLimits hWardEstimates
  apply packet8_atomicWardSupply_of_quartic_and_memberDiscOn
  · exact fun F hF _ _ => (hSelected F hF).choose_spec.2.2.2.2.1
  · exact fun F hF => (hSelected F hF).choose_spec.2.2.2.1
  · intro F hF
    obtain ⟨Rₐ, hRₐ, capₐ, hcapₐ, hA⟩ := hSignedVolumeLimits F hF
    obtain ⟨R, cap, hR, hcap, hE⟩ := hWardEstimates F hF
    refine ⟨min R Rₐ, min cap capₐ, lt_min hR hRₐ, lt_min hcap hcapₐ, ?_⟩
    intro i D g r hg hr hrc hRatio hVac
    have hgₐ : (g : ℂ) ∈ Metric.ball 0 Rₐ :=
      Metric.ball_subset_ball (min_le_right _ _) hg
    have hg' : (g : ℂ) ∈ Metric.ball 0 R :=
      Metric.ball_subset_ball (min_le_left _ _) hg
    exact wardPair_of_anchored_and_prefix D ((packet7C3Parameters D).toWard g) g r
      (hA i g hgₐ r hr (hrc.trans (min_le_right _ _)))
      (hE i g r hg' hr (hrc.trans (min_le_left _ _)) hRatio hVac)

/-- The current selected run has one disc for signed shell analyticity
across all its charts. The width and discriminant bounds come from
that selection and the receiving guards use its GMT17 Proposition 10 scale cap. -/
theorem packet8Ward_selectedShellAnalytic_on_common_disc
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (F : Family) (hF : Admissible F) :
    let hSelected :=
      packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndSourceShell
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted
    let A := hSelected.choose.hRun
    ∃ R > (0 : ℝ), ∀ i,
      Packet9TerminalShellAnalyticEventual (packet7C3SelectedChart A.selection.P i) R := by
  intro hSelected A
  let S := A.selection
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
    dsimp [ε]
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  have hlo : 0 < S.s.val / (4 * (1 + S.b * S.s.val)) :=
    div_pos S.s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg S.P.hb.le S.s.property.le)))
  obtain ⟨Rv, hRv, hVac⟩ := (selectedNativeReceivingVacua_of_proposition10
    A.support.val A.support.property hPrinted).choose_spec.2 S.P hSelected.choose_spec.2.2.2.1
  exact packet9TerminalShellAnalyticEventual_on_compact_of_receivingVacua
    (packet7C3SelectedChart S.P) hlo (pow_pos S.s.property 2)
    (fun i => (packet7C3SelectedChart_gaussianWidth_mem_compact S.P i).2)
    (packet7W4_selectedChart_discriminant_ge S.P) ε hε hsmall hRv (fun i => (hVac i).2)

#check fun (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    hSignedVolumeLimits hWardEstimates hDensity hUVRadius hUV =>
  coefficientRgTheorem_of_tracedWorkerProducers_remerged_atomicOn_p216_markedBudget_of_nativeResponse_and_signedVolumeLimits_and_lattice
    hBulk hL hksw hPrinted hDensity hUVRadius
    (packet8WardSupply_markedBudgetAndSourceShell_of_testedLimits
      hBulk hL hksw hPrinted hSignedVolumeLimits hWardEstimates)
    hUV hSignedVolumeLimits

end TiltedIsing.Impl.RG.Weak51
