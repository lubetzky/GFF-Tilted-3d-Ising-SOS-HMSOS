-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersRemergedAtomicOnAnchoredShellTerminalBoundTestedComponentsNear
public import TiltedIsing.Impl.RG.NativeLatticeTelescope

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge MeasureTheory FiniteWindow.TwoRun Set
open TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped NNReal ContDiff RealInnerProductSpace SchwartzMap Topology

local instance packet9NearNativeOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The tested reference telescope and majorant on the selected stopped
law, with fixed transport coefficients and an eventual cutoff coupling. -/
def Packet9AtomicReferenceComponentsNear {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) : Prop :=
    Packet8AtomicEventuallyOn P
      (fun A _ =>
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
              ∃ (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ),
                ∀ᶠ g : ℂ in 𝓝 (0 : ℂ),
                  let B := packet8_traced_bulk_of_nativeResponseOn A B₀ hUV hShell
                  Packet9ReferenceTestedTelescope D u G χ
                    (fun _ : ℕ => Real.sqrt V₀ • S₀) (fun _ => hB₀) c g ∧
                  Packet9TestedMajorant B D u c)

/-- The native Taylor contract supplies the lattice telescope for the prepared
response used by both remaining annular components. -/
theorem Packet9AtomicReferenceComponentsNear.toTestedComponentsNear
    {F : Family} {hF : Admissible F} {P : Packet10SectorLawStoppedProducerInputsForP8On F hF}
    (h : Packet9AtomicReferenceComponentsNear P)
    (hNative : Packet9SelectedNativeSourceShellByEdgeSetOn P) :
    Packet9AtomicTestedComponentsNear P := by
  filter_upwards [h, hNative] with β₀ hAt hNativeAt
  intro hbase β hβ hb x y hxy
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
    P.toPacket10SectorLawStoppedProducerInputsOn β₀ hβ hb hxy
  obtain ⟨B₀, hUV, hShell, G, w, δ, χ, K, S₀, V₀, hG, hδ, hw, hK, hvol, hS₀, hV₀,
    hB₀, D, u, c, hComponents⟩ := hAt hbase β hβ hb x y hxy
  let B := packet8_traced_bulk_of_nativeResponseOn A B₀ hUV hShell
  have hProducer : Packet9ResponseIsProducer B
      (fun E => A.trajectory.uvSource (E := E))
      (fun E j => A.trajectory.shellSource (E := E) j) :=
    ⟨hUV, hShell⟩
  have hLattice := packet9NativeLatticeTestedTelescope_of_sourceShellByEdgeSet
    B A.trajectory (hNativeAt hbase β hβ hb x y hxy) hProducer
  refine ⟨B₀, hUV, hShell, G, w, δ, χ, K, S₀, V₀, hG, hδ, hw, hK, hvol, hS₀, hV₀,
    hB₀, D, u, c, ?_⟩
  filter_upwards [hComponents] with g hg
  exact ⟨hLattice, hg⟩

/-- Route D on the history-capped selection. The unified plane data and the
geometric retained-terminal estimate supply the Ward multiplier. The selected
UV quadratic form and anchored shell limits give the plane data, and the
native Taylor contract supplies the lattice telescope. The reference telescope
and tested majorant complete the annular comparison on the selected law.

| Premise | Content |
| --- | --- |
| `hBulk`, `hL`, `hksw`, `hPrinted` | External inputs |
| `hDensity` | hypothesis |
| `hAnchoredShell` | hypothesis |
| `hTerminalBound` | hypothesis |
| `hMarkedBudget` | hypothesis |
| `hComponents` | reference telescope and tested majorant near zero coupling |
-/
theorem coefficientRgTheorem_of_tracedWorkerProducers_remerged_atomicOn_p216_markedBudget_of_anchoredShell_terminalBound_and_referenceComponentsNear
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let hSelected (F : Family) (hF : Admissible F) :=
      packet10_stoppedProducersForP8_withNativeResponse_of_approvedInputsOnAndHistory
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted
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
    let hWard := packet8WardSupply_selectedTwoSourcePlane_of_terminalBound
      hBulk hL hksw hPrinted hS hTerminalBound
    let hUV : Packet8AtomicSupplyOn I hCaps (fun P =>
      ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧ Packet8AtomicRadius (fun r => Packet8AtomicUVCommonDiscOn P r γ δ)) :=
      fun F hF _ _ => uvCommonDisc_of_twoSourcePlane (hS F hF)
    let hSignedVolumeLimits : ∀ F hF, Packet8AtomicMemberAnchoredLimitsOn (I F hF) :=
      fun F hF => (selectedLimits_of_twoSourcePlane (hS F hF)).1
    let hPlane : ∀ F hF, Packet8DerivativeFirstPlaneLimitsOn (I F hF) :=
      fun F hF =>
        let ⟨R, hR, cap, hc, hLimits⟩ := (selectedLimits_of_twoSourcePlane (hS F hF)).2
        ⟨R, hR, cap, hc, fun i g hg => (hLimits i g hg).1⟩
    let hQuartic : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicQuarticOn P) :=
      fun F hF _ _ => (hSelected F hF).choose_spec.2.2.2.2.1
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
    (hComponents : ∀ F hF, Packet9AtomicReferenceComponentsNear (I F hF)) →
    CoefficientRgTheorem := by
  intro hSelected I hCaps hDensity hAnchoredShell hS hTerminalBound hWard hUV
    hSignedVolumeLimits hPlane hQuartic hUVRadius hShell hPlaneShell density uv
    radiusBeforeBand hMarkedBudget hComponents
  exact coefficientRgTheorem_of_tracedWorkerProducers_remerged_atomicOn_p216_markedBudget_of_selectedTwoSourcePlane_and_terminalBound
    hBulk hL hksw hPrinted hDensity hS hTerminalBound hMarkedBudget
    (packet10AtomicAnnularOn_of_selectedLawFiniteCutoffNear I fun F hF =>
      (hComponents F hF).toTestedComponentsNear
        (hSelected F hF).choose_spec.2.2.2.2.2.2.2.1)

end TiltedIsing.Impl.RG.Weak51
