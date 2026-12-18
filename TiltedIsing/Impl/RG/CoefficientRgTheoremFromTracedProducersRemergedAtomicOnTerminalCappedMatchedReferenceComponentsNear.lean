-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersRemergedAtomicOnTerminalCappedReferenceComponentsNear
public import TiltedIsing.Impl.RG.ChiralityDictionary
public import TiltedIsing.Impl.Reference.C3NativeRun

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge MeasureTheory FiniteWindow.TwoRun Set
open TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped NNReal ContDiff RealInnerProductSpace SchwartzMap Topology

local instance packet9MatchedNearNativeOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The tested reference components near zero coupling on the selected native
chart, with the matched reference coupling and transported density coefficients. -/
def Packet9AtomicMatchedReferenceComponentsNear {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (C : ℝ) : Prop :=
    Packet8AtomicEventuallyOn P
      (fun A J =>
        let D := A.trajectory.native
        let R := packet7C3ReferenceDensityHistory D J.inverse _
          (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos
        let u := R.coupling A.trajectory.quarticLimit
        ∀ hd : Nonempty (Packet8NativeSelectedDensityAt A.matched R C),
        let c := packet9ChiralityTransport D (Classical.choice hd).c
        ∃ (B₀ : HmsosCanonicalAnalyticBulkResponse)
          (hUV : ∀ E, (B₀.sourceFunctional E).ultraviolet = A.trajectory.uvSource (E := E))
          (hShell : ∀ E j,
            (B₀.sourceFunctional E).scaleTerm j = A.trajectory.shellSource (E := E) j),
          ∃ (G : GMT20WardTorusParameters) (w δ : ℝ) (χ : ReferenceLatticeProfile)
            (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
            (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (V₀ : ℝ),
            ReferenceLatticeWardHasGaussianWidth G w ∧ 0 < δ ∧ δ ≤ w ∧
            IsCompact K ∧ (∀ S ∈ K, referenceLatticeVolume S = 1) ∧
            S₀ ∈ K ∧ 1 ≤ V₀ ∧
            ∃ hB₀ : (Real.sqrt V₀ • S₀).det ≠ 0,
              ∀ᶠ g : ℂ in 𝓝 (0 : ℂ),
                let B := packet8_traced_bulk_of_nativeResponseOn A B₀ hUV hShell
                Packet9ReferenceTestedTelescope D u G χ
                  (fun _ : ℕ => Real.sqrt V₀ • S₀) (fun _ => hB₀) c g ∧
                Packet9TestedMajorant B D u c)

/-- The selected density evidence supplies the coefficients for the existential
reference interface used in the terminal-capped assembly. -/
theorem Packet9AtomicMatchedReferenceComponentsNear.toReferenceComponentsNear
    {F : Family} {hF : Admissible F}
    {P : Packet10SectorLawStoppedProducerInputsForP8On F hF} {C : ℝ}
    (h : Packet9AtomicMatchedReferenceComponentsNear P C)
    (hDensity : Packet8AtomicDensityOn P C) :
    Packet9AtomicReferenceComponentsNear P := by
  filter_upwards [h, hDensity] with β₀ hAt hDensityAt
  intro hbase β hβ hb x y hx
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
    P.toPacket10SectorLawStoppedProducerInputsOn β₀ hβ hb hx
  let J := packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx
  let D := A.trajectory.native
  let R := packet7C3ReferenceDensityHistory D J.inverse _
    (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos
  have hd : Nonempty (Packet8NativeSelectedDensityAt A.matched R C) :=
    hDensityAt hbase β hβ hb x y hx
  obtain ⟨B₀, hUV, hShell, G, w, δ, χ, K, S₀, V₀, hG, hδ, hw, hK, hvol, hS₀, hV₀,
    hB₀, hNear⟩ := hAt hbase β hβ hb x y hx hd
  exact ⟨B₀, hUV, hShell, G, w, δ, χ, K, S₀, V₀, hG, hδ, hw, hK, hvol, hS₀, hV₀,
    hB₀, D, R.coupling A.trajectory.quarticLimit,
    packet9ChiralityTransport D (Classical.choice hd).c, hNear⟩

/-- Terminal-capped assembly with the reference components matched to the
density witness on the same stopped run. -/
theorem coefficientRgTheorem_of_tracedWorkerProducers_remerged_atomicOn_p216_of_terminalCappedSelection_and_matchedReferenceComponentsNear
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistoryAndTerminalCapWithCausalFlowCaps
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    let hCaps (F : Family) (hF : Admissible F) := (hSelected F hF).choose_spec.2.2.1
    (hDensity : Packet8AtomicSupplyOn I hCaps (fun P => ∃ C, 0 < C ∧ Packet8AtomicDensityOn P C)) →
    (hAnchoredShell : ∀ F hF, ∃ R : ℝ≥0, 0 < R ∧ ∃ cap : ℝ, 0 < cap ∧
      ∀ i (g : ℝ), ‖(g : ℂ)‖₊ < R →
        let D := packet7C3SelectedChart (I F hF).hRun.selection.P i
        ∃ μ f, ∀ r : ℝ, 0 < r → r ≤ cap → Packet8AtomicAnchored D g r μ f) →
    let hS : ∀ F hF, SelectedTwoSourcePlane (I F hF) :=
      fun F hF => selectedTwoSourcePlane_of_anchoredShell (I F hF) (hAnchoredShell F hF)
    (hTerminalBound : ∀ F hF, ∃ R cap : ℝ, 0 < R ∧ 0 < cap ∧
      ∀ i, let D := packet7C3SelectedChart (I F hF).hRun.selection.P i
        ∀ (g r : ℝ), (g : ℂ) ∈ Metric.ball (0 : ℂ) R → 0 < r → r ≤ cap →
          (∀ k, ‖nativeStepRatio D (g : ℂ) k‖ < 1) →
          (∀ k, ∀ᶠ L : ℝ in atTop, nativeReceivingVacuum D (g : ℂ) L k ≠ 0) →
          ∀ (a b : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
              Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
              let f₁ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)
              let f₂ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)
              let T L := packet7C3WardTestedTerminalScalar D (g : ℂ) L
                (packet8ChiralitySign a) (packet8ChiralitySign b) (f₁ L) (f₂ L)
              ∃ C q : ℝ, 0 ≤ q ∧ q < 1 ∧
                ∀ H, ∀ᶠ L : Ici (1 : ℝ) in atTop, ‖T L.val H‖ ≤ C * q ^ H) →
    let hQuartic : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicQuarticOn P) :=
      fun F hF _ _ => (hSelected F hF).choose_spec.2.2.2.2.1
    let hWard := wardSupply_onSelectedFamily_of_terminalBound hPrinted I hCaps
      (fun F hF => (hSelected F hF).choose_spec.2.2.2.1) hQuartic hS hTerminalBound
    let hUV : Packet8AtomicSupplyOn I hCaps (fun P =>
      ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧ Packet8AtomicRadius (fun r => Packet8AtomicUVCommonDiscOn P r γ δ)) :=
      fun F hF _ _ => uvCommonDisc_of_twoSourcePlane (hS F hF)
    let hSignedVolumeLimits : ∀ F hF, Packet8AtomicMemberAnchoredLimitsOn (I F hF) :=
      fun F hF => (selectedLimits_of_twoSourcePlane (hS F hF)).1
    let hPlane : ∀ F hF, Packet8DerivativeFirstPlaneLimitsOn (I F hF) :=
      fun F hF =>
        let ⟨R, hR, cap, hc, hLimits⟩ := (selectedLimits_of_twoSourcePlane (hS F hF)).2
        ⟨R, hR, cap, hc, fun i g hg => (hLimits i g hg).1⟩
    let hUVRadius : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicRadius (Packet8AtomicUVRadiusOn P)) :=
      fun F hF hCap hAt => packet8_atomicUVRadiusOn_of_derivativeFirstPlaneLimits (I F hF)
        (hQuartic F hF hCap hAt) (hPlane F hF)
    let hShell := packet8_atomicShellSupply_of_quartic_and_vacuumCapOn
      hQuartic (fun F hF => (hSelected F hF).choose_spec.2.2.2.1)
    let hPlaneShell := packet8_atomicPlaneSupply_of_quartic_and_memberAnchoredLimitsOn
      hQuartic hSignedVolumeLimits
    let density (F : Family) (hF : Admissible F) := packet8AtomicSupply_atOn hDensity F hF
    let uv (F : Family) (hF : Admissible F) := packet8AtomicSupply_atOn hUV F hF
    let radiusBeforeBand (F : Family) (hF : Admissible F) :=
      min (min (packet8AtomicSupply_atOn hUVRadius F hF).choose
        (packet8AtomicSupply_atOn hShell F hF).choose)
        (min (min (packet8AtomicSupply_atOn hWard F hF).choose
          (uv F hF).choose_spec.choose_spec.2.2.choose)
          (min (packet8AtomicSupply_atOn hPlaneShell F hF).choose 1))
    (hMarkedBudget : ∀ F hF, Packet8C3OrdinaryHistoryMarkOn (I F hF) → ∃ band : ℝ, 0 < band ∧
      Packet8AtomicMarkedBudgetOn (I F hF) (density F hF).choose (min (radiusBeforeBand F hF) band)) →
    (hComponents : ∀ F hF,
      Packet9SelectedScaleBelowTerminalShellCapOn (I F hF) hPrinted ε hε hsmall →
      Packet9AtomicMatchedReferenceComponentsNear (I F hF) (density F hF).choose) →
    CoefficientRgTheorem := by
  intro ε hε hsmall hSelected I hCaps hDensity hAnchoredShell hS hTerminalBound
    hQuartic hWard hUV hSignedVolumeLimits hPlane hUVRadius hShell hPlaneShell density uv
    radiusBeforeBand hMarkedBudget hComponents
  exact coefficientRgTheorem_of_tracedWorkerProducers_remerged_atomicOn_p216_of_terminalCappedSelection_and_referenceComponentsNear_on
    hBulk hL hksw hPrinted ε hε hsmall I hCaps
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.1)
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.2.1)
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.2.2.1)
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.2.2.2.1)
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.2.2.2.2.1)
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.2.2.2.2.2.2.2.1)
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    hDensity hAnchoredShell hTerminalBound hMarkedBudget
    (fun F hF hTerminal => (hComponents F hF hTerminal).toReferenceComponentsNear
      (density F hF).choose_spec.2)

end TiltedIsing.Impl.RG.Weak51
