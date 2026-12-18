-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceNativeCancellationCoreDFSelectedLaw
public import TiltedIsing.Impl.RG.UVPhysicalCompactBall
public import TiltedIsing.Impl.RG.SchwartzTerminalCompact
import TiltedIsing.Impl.RG.UVCompactSmoothedPairBound
import TiltedIsing.Impl.Reference.W4UniformChartBounds
import Mathlib.Tactic

/-! # Compact analytic inputs on the selected native run -/

@[expose] public section

open Filter Set TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer TiltedIsing.Impl.Reference
open scoped Topology NNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.Packet7R1

/-- The derivative-first identity and finite cumulant limit after the compact UV
germ and terminal shell analyticity have been supplied independently. -/
def Packet9ReferenceNativeCancellationCoreDFTail
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ) : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ ε R S, ∃ k₁ : ℕ+,
    ∀ a : Fin m → TiltedIsing.Impl.Height.EdgeSourceProfiles,
      Packet10UniformAnnularEdgeProfiles ε R S a →
    ∀ k : ℕ+, k₁ ≤ k →
      let J := fun i ω => packet9TransportedSourceR c (a i) k ω
      Packet9InfraredSumDFAt D u J ∧
        ∀ᶠ L : ℝ in atTop, Tendsto (packet9FiniteCumulant D u J L) atTop (𝓝 0)

/-- Common selected-run data with a theorem-valued final analysis input. -/
def Packet9AtomicSelectedCoreDataOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (C : ℝ)
    (Q : AdaptedInfraredCutoffData → ℝ → (Fin 3 → Bool → ℂ) → Prop) : Prop :=
  Packet8AtomicEventuallyOn P fun A J =>
    let D := A.trajectory.native
    let R := packet7C3ReferenceDensityHistory D J.inverse _
      (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos
    let u := R.coupling A.trajectory.quarticLimit
    let G := R.wardParameters A.trajectory.quarticLimit
    let χ := D.shell.referenceLatticeProfile
    ∃ densityAt : Packet8NativeSelectedDensityAt A.matched R C,
      let c := packet9ChiralityTransport D densityAt.c
      ∃ (B₀ : HmsosCanonicalAnalyticBulkResponse)
        (hUV : ∀ E, (B₀.sourceFunctional E).ultraviolet = A.trajectory.uvSource (E := E))
        (hShell : ∀ E j,
          (B₀.sourceFunctional E).scaleTerm j = A.trajectory.shellSource (E := E) j),
        let B := packet8_traced_bulk_of_nativeResponseOn A B₀ hUV hShell
        ∃ (w δ : ℝ) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
          (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (V₀ : ℝ)
          (hG : ReferenceLatticeWardHasGaussianWidth G w) (hδ : 0 < δ) (hw : δ ≤ w)
          (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1)
          (hS₀ : S₀ ∈ K) (hV₀ : 1 ≤ V₀) (hB₀ : (Real.sqrt V₀ • S₀).det ≠ 0),
          Packet9LatticeTestedTelescope B ∧ Q D u c ∧ Packet9TestedMajorant B D u c

/-- The selected-run tail obligation keeps the lattice telescope, matched
transport and tested majorant attached to the same density record. -/
abbrev Packet9AtomicNativeCancellationCoreDFTailOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (C : ℝ) : Prop :=
  Packet9AtomicSelectedCoreDataOn P C Packet9ReferenceNativeCancellationCoreDFTail

/-- The selected scale lies below the proposition-10 cap that supplies
terminal-shell analyticity for every chart in this stopped run. -/
def Packet9SelectedScaleBelowTerminalShellCapOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) : Prop :=
  P.hRun.selection.s.val ≤
    (packet9TerminalShellAnalyticEventual_on_member_of_proposition10
      P.hRun.support.val P.hRun.support.property hPrinted ε hε hsmall).choose

/-- The terminal-shell cap obligation for each selected stopped run. -/
def Packet9SelectedScaleBelowTerminalShellCapFamily
    (I : ∀ F : Family, ∀ hF : Admissible F,
      Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) : Prop :=
  ∀ F hF, Packet9SelectedScaleBelowTerminalShellCapOn (I F hF) hPrinted ε hε hsmall

/-- A common UV ball and a terminal shell disc complete the derivative-first core. -/
theorem packet9ReferenceNativeCancellationCoreDF_of_compactBall_terminalShell_and_tail
    {D : AdaptedInfraredCutoffData} {u : ℝ} {c : Fin 3 → Bool → ℂ}
    {σ : ℝ≥0} (hUVRadius : 0 < σ)
    (hUVCoupling : ‖(u : ℂ)‖₊ < σ)
    (hBall : ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
      ∀ {n : ℕ} (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ),
        Packet9UVPhysicalRescaledBallAt D L w p σ)
    {ρ : ℝ} (hTerminalRadius : 0 < ρ)
    (hTerminal : Packet9TerminalShellAnalyticEventual D ρ)
    (hTerminalCoupling : |u| < ρ)
    (hTail : Packet9ReferenceNativeCancellationCoreDFTail D u c) :
    Packet9ReferenceNativeCancellationCoreDF D u c := by
  refine ⟨σ, hUVCoupling, hBall, ?_⟩
  intro m hm ε R S
  obtain ⟨k₁, hAt⟩ := hTail m hm ε R S
  refine ⟨k₁, ?_⟩
  intro a ha k hk
  let J := fun i ω => packet9TransportedSourceR c (a i) k ω
  obtain ⟨hDF, hLimit⟩ := hAt a ha k hk
  exact ⟨hDF, (fun j => hTerminal u hTerminalCoupling m J hm j), hLimit⟩

/-- The trace identifies every selected trajectory with one chart of its
fixed member, allowing the two compact suppliers to be applied uniformly. -/
theorem packet9AtomicNativeCancellationCoreDFOn_of_compactTailOn
    {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (C : ℝ)
    (hTail : Packet9AtomicNativeCancellationCoreDFTailOn P C)
    (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (hTerminalCap : Packet9SelectedScaleBelowTerminalShellCapOn P hPrinted ε hε hsmall) :
    Packet9AtomicNativeCancellationCoreDFOn P C := by
  classical
  let sel := P.hRun.selection
  let M := sel.P
  let lo := sel.s.val / (4 * (1 + sel.b * sel.s.val))
  let hi : ℝ := 1 / 2
  let d₀ := sel.s.val ^ 2
  have hlo : 0 < lo := by
    dsimp [lo]
    exact div_pos sel.s.property
      (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg M.hb.le sel.s.property.le)))
  have hd₀ : 0 < d₀ := by dsimp [d₀]; exact pow_pos sel.s.property 2
  have hWidth (i : P.weights.weights × DressedSourceParameter sel.s.val sel.b) :
      packet7InitialRadius (packet7C3SelectedChart M i) / 2 ∈ Set.Icc lo hi := by
    exact (packet7C3SelectedChart_gaussianWidth_mem_compact M i).2
  have hDisc (i : P.weights.weights × DressedSourceParameter sel.s.val sel.b) :
      d₀ ≤ (packet7C3Parameters (packet7C3SelectedChart M i)).discriminant := by
    exact TiltedIsing.Impl.Reference.Packet7R1.packet7W4_selectedChart_discriminant_ge M i
  have hPos : Set.Icc lo hi ⊆ Set.Ioi (0 : ℝ) := fun _ h => hlo.trans_le h.1
  let hSmooth := packet9UV_compactSmoothedPairBound (Set.Icc lo hi) isCompact_Icc
    hPos ε hε hsmall
  obtain ⟨Ruv, hRuv, hUVChart⟩ :=
    packet9UV_physicalRescaledBall_on_compact hlo hd₀ ε hε hsmall hSmooth
  let terminal := packet9TerminalShellAnalyticEventual_on_member_of_proposition10
    P.hRun.support.val P.hRun.support.property hPrinted
    ε hε hsmall
  have hTerminalCap' : sel.s.val ≤ terminal.choose := by
    simpa [Packet9SelectedScaleBelowTerminalShellCapOn, terminal] using hTerminalCap
  obtain ⟨ρ, hρ, hTerminalChart⟩ := terminal.choose_spec.2 M hTerminalCap'
  obtain ⟨Bscale, qscale, hq, hScale⟩ := P.nativeScale_decay
  obtain ⟨βScale, hScale⟩ := Filter.eventually_atTop.mp hScale
  have hRate : Tendsto (fun β : ℝ => |C| * coefficientRgMovingScale Bscale qscale β)
      atTop (𝓝 0) := by
    simpa [coefficientRgMovingScale] using
      (firstBulkRate_tendsto_zero Bscale qscale hq).const_mul |C|
  have hRadius : 0 < min (Ruv : ℝ) ρ :=
    lt_min (NNReal.coe_pos.mpr hRuv) hρ
  obtain ⟨βRate, hRate⟩ := Filter.eventually_atTop.mp
    (hRate.eventually_lt_const hRadius)
  unfold Packet9AtomicNativeCancellationCoreDFOn
  unfold Packet9AtomicNativeCancellationCoreDFTailOn Packet9AtomicSelectedCoreDataOn at hTail
  unfold Packet8AtomicEventuallyOn at hTail ⊢
  obtain ⟨βTail, hTail⟩ := Filter.eventually_atTop.mp hTail
  filter_upwards [Filter.eventually_ge_atTop
      (max βTail (max βScale (max βRate P.hRun.cutoff)))]
    with β₀ hFloor
  intro hbase β hβ hb x y hx
  have hBetaTailAtBeta0 : βTail ≤ β₀ :=
    (le_max_left _ _).trans hFloor
  have hBetaScaleAtBeta0 : βScale ≤ β₀ := by
    calc
      βScale ≤ max βScale (max βRate P.hRun.cutoff) := le_max_left _ _
      _ ≤ max βTail (max βScale (max βRate P.hRun.cutoff)) := le_max_right _ _
      _ ≤ β₀ := hFloor
  have hBetaRateAtBeta0 : βRate ≤ β₀ := by
    calc
      βRate ≤ max βRate P.hRun.cutoff := le_max_left _ _
      _ ≤ max βScale (max βRate P.hRun.cutoff) := le_max_right _ _
      _ ≤ max βTail (max βScale (max βRate P.hRun.cutoff)) := le_max_right _ _
      _ ≤ β₀ := hFloor
  have hBetaCutoffAtBeta0 : P.hRun.cutoff ≤ β₀ := by
    calc
      P.hRun.cutoff ≤ max βRate P.hRun.cutoff := le_max_right _ _
      _ ≤ max βScale (max βRate P.hRun.cutoff) := le_max_right _ _
      _ ≤ max βTail (max βScale (max βRate P.hRun.cutoff)) := le_max_right _ _
      _ ≤ β₀ := hFloor
  have hβ₀ : β₀ ≤ β := (le_max_right _ _).trans hβ
  have hβTail : βTail ≤ β := hBetaTailAtBeta0.trans hβ₀
  have hβScale : βScale ≤ β := hBetaScaleAtBeta0.trans hβ₀
  have hβRate : βRate ≤ β := hBetaRateAtBeta0.trans hβ₀
  have hCutoff := hBetaCutoffAtBeta0
  have hβRun : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF
      P.toPacket10SectorLawStoppedProducerInputsOn P.hRun.cutoff).threshold ≤ β :=
    (max_le_max le_rfl hCutoff).trans hβ
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
    P.toPacket10SectorLawStoppedProducerInputsOn β₀ hβ hb hx
  let J := packet8AtomicReferenceAtOn P β₀ hbase β hβ hb x y hx
  have hData := hTail β₀ hBetaTailAtBeta0 hbase β hβ hb x y hx
  let D := A.trajectory.native
  let R := packet7C3ReferenceDensityHistory D J.inverse _
    (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos
  let u := R.coupling A.trajectory.quarticLimit
  let G := R.wardParameters A.trajectory.quarticLimit
  let χ := D.shell.referenceLatticeProfile
  obtain ⟨densityAt, B₀, hUV, hShell, w, δ, K, S₀, V₀, hG, hδ, hw, hK, hvol,
    hS₀, hV₀, hB₀, hLattice, hCoreTail, hMajorant⟩ := hData
  let c := packet9ChiralityTransport D densityAt.c
  let B := packet8_traced_bulk_of_nativeResponseOn A B₀ hUV hShell

  have hChart : ∃ i : P.weights.weights × DressedSourceParameter sel.s.val sel.b,
      D = packet7C3SelectedChart M i := by
    let A' := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
      P.toPacket10SectorLawStoppedProducerInputsOn P.hRun.cutoff hβRun hb hx
    let chart := P.pressureChart β A'.stopped hb x y hx
    let i : P.weights.weights :=
      ⟨chart.data.weights A'.point.val A'.point.property,
        chart.weights_mem A'.point.val A'.point.property⟩
    obtain ⟨hS, sites, hd, heq⟩ := P.hRun.run_eq β hβRun hb x y hx
    let T := P188.run sel β hS ⟨(x, y), hx⟩ i sites
    refine ⟨⟨i, T.parameter⟩, ?_⟩
    change A.trajectory.native = T.native
    have hTrace : A = A' := by
      unfold A A' packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn
      rfl
    rw [hTrace]
    change (P.trajectory β A'.stopped hb x y hx A'.point.val A'.point.property).val =
      (hd ▸ T) at heq
    have hcast (d : ℝ) (e : coefficientRgMovingScale sel.B.val sel.q.val β = d) :
        (e ▸ T : Packet8NativeTrajectoryAt hb hx i.val d).native = T.native := by
      cases e
      rfl
    exact (congrArg Packet8NativeTrajectoryAt.native heq).trans (hcast _ hd)

  have hBall : ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
      ∀ {n : ℕ} (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ),
        Packet9UVPhysicalRescaledBallAt D L w p Ruv := by
    intro L hL hT₁ n w p
    obtain ⟨i, hi⟩ := hChart
    rw [hi]
    have hTchart : 1 ≤ (packet7InitialRadius (packet7C3SelectedChart M i) / 2) * L := by
      simpa only [hi] using hT₁
    exact hUVChart (packet7C3SelectedChart M i) (hWidth i) (hDisc i) hL hTchart w p

  have hTerminal : Packet9TerminalShellAnalyticEventual D ρ := by
    obtain ⟨i, hi⟩ := hChart
    rw [hi]
    exact hTerminalChart i

  obtain ⟨_, _, hd, _⟩ := P.hRun.run_eq β hβRun hb x y hx
  have hNativeScaleNonneg : 0 ≤ P.nativeScale β ⟨(x, y), hx⟩ := by
    rw [← hd]
    simp only [coefficientRgMovingScale]
    exact le_of_lt (mul_pos sel.B.property (Real.exp_pos _))
  have hScaleβ := hScale β hβScale ⟨(x, y), hx⟩
  have hUSmallAbs : |u| ≤ |C| * coefficientRgMovingScale Bscale qscale β := by
    calc
      |u| = |R.coupling A.trajectory.quarticLimit| := rfl
      _ ≤ C * P.nativeScale β ⟨(x, y), hx⟩ := densityAt.coupling_small
      _ ≤ |C| * P.nativeScale β ⟨(x, y), hx⟩ :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hNativeScaleNonneg
      _ ≤ |C| * coefficientRgMovingScale Bscale qscale β :=
        mul_le_mul_of_nonneg_left hScaleβ (abs_nonneg C)
  have hUSmall : |u| < min (Ruv : ℝ) ρ := (hUSmallAbs.trans_lt (hRate β hβRate))
  have hUVRadius : ‖(u : ℂ)‖₊ < Ruv := by
    apply NNReal.coe_lt_coe.mp
    rw [coe_nnnorm, Complex.norm_real, Real.norm_eq_abs]
    exact hUSmall.trans_le (min_le_left _ _)
  have hTerminalCoupling : |u| < ρ := hUSmall.trans_le (min_le_right _ _)
  have hCore := packet9ReferenceNativeCancellationCoreDF_of_compactBall_terminalShell_and_tail
    (D := D) (u := u) (c := c) hRuv hUVRadius hBall hρ hTerminal hTerminalCoupling hCoreTail
  exact ⟨densityAt, B₀, hUV, hShell, w, δ, K, S₀, V₀, hG, hδ, hw, hK, hvol,
    hS₀, hV₀, hB₀, hLattice, hCore, hMajorant⟩

/-- Compose the compact selected-run bridge with the accepted consumer. -/
theorem packet10AtomicAnnularOn_of_selectedLawCompactNativeCancellationDFTail
    (I : ∀ F : Family, ∀ hF : Admissible F,
      Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (C : ∀ F : Family, ∀ hF : Admissible F, ℝ)
    (hTail : ∀ F hF, Packet9AtomicNativeCancellationCoreDFTailOn (I F hF) (C F hF))
    (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (hTerminalCap : Packet9SelectedScaleBelowTerminalShellCapFamily I hPrinted ε hε hsmall) :
    Packet10AtomicAnnularOn I := by
  apply packet10AtomicAnnularOn_of_selectedLawNativeCancellationCoreDF I
  intro F hF
  exact packet9AtomicNativeCancellationCoreDFOn_of_compactTailOn
    (I F hF) (C F hF) (hTail F hF) hPrinted ε hε hsmall (hTerminalCap F hF)

#print Packet9ReferenceNativeCancellationCoreDFTail
#print Packet9AtomicSelectedCoreDataOn
#print Packet9SelectedScaleBelowTerminalShellCapOn
#print Packet9SelectedScaleBelowTerminalShellCapFamily
#print packet9ReferenceNativeCancellationCoreDF_of_compactBall_terminalShell_and_tail
#print packet9AtomicNativeCancellationCoreDFOn_of_compactTailOn
#print packet10AtomicAnnularOn_of_selectedLawCompactNativeCancellationDFTail

end TiltedIsing.Impl.RG.Weak51
