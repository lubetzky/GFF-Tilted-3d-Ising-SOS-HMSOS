-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneTrack
public import TiltedIsing.Impl.Reference.PositionShellComparison
public import TiltedIsing.Impl.Reference.C3NativeGraphHistoryAdapter
public import TiltedIsing.Impl.Reference.SelectedOrdinaryQuarticLimit
public import TiltedIsing.Impl.Reference.NativeColumnCenteredRows
public import TiltedIsing.Impl.Reference.PositionShellCarrier
public import TiltedIsing.Impl.Reference.RecursiveLatticePrefix
public import TiltedIsing.Impl.Reference.C3NativeSampledOrdinary
public import TiltedIsing.Impl.Reference.NativeField
public import TiltedIsing.Impl.Reference.GMT17PureLocalBeta
public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffCovariance
public import TiltedIsing.Impl.RG.JetKernel
public import TiltedIsing.Impl.RG.JetKernelFlow
public import TiltedIsing.Impl.RG.JetKernelMemoryConstant
public import TiltedIsing.Impl.RG.JetKernelPropositionTwoCanonical
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourceFlow
public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
import Mathlib.Tactic

/-! # W1 induction interface -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Metric TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock
open scoped Topology

abbrev OrdinaryEndpoint := (f : ℕ) → (Fin f → Bool × Bool) →
  VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ

@[expose] noncomputable def bulk (G : AdaptedInfraredCutoffData)
    (ν : ℂ → OrdinaryEndpoint) (g : ℂ) :=
  let K := sourceRGIntegration G
    (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true)
  @JetKernelIntegration.flowInput (jetF54SamplingKernel G) _ K G.shell
    (packet7C3NativeOrdinaryHistory G g)
    (packet7C3SampledOrdinarySeed G (ν g) (1 + packet7C3SelectedNativeRatios G g 0))

abbrev MarkIx {p} (A : JetKernelIntegration p) (k : ℕ) :=
  A.selfDatum k ⊕ (Σ t : ℕ, A.branchingDatum k (t+2) × Fin (t+2))

@[expose] noncomputable def markedTerm {p} (A : JetKernelIntegration p) (k : ℕ)
    (V J : JetKernel p) : MarkIx A k → JetKernel p
  | .inl a => A.self k a J
  | .inr ⟨t,a,i⟩ => (A.branching k (t+2) a (fun v => if v = i then J else V)).smul
      ((Nat.factorial (t+2) : ℂ)⁻¹)

@[expose] noncomputable def markedFlow (G : AdaptedInfraredCutoffData)
    (ν : ℂ → OrdinaryEndpoint) (S : ℂ → ℤˣ → JetKernel G.shell.p)
    (g : ℂ) (w : ℤˣ) : ℕ → JetKernel G.shell.p
  | 0 => S g w
  | k+1 =>
    let K := sourceRGIntegration G
      (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true)
    let J := (markedFlow G ν S g w k).normalize (nativeDivisor G g k)
    J.add (JetKernel.tsum (markedTerm K k (bulk G ν g k) J))

@[expose] def MarkedSums (G : AdaptedInfraredCutoffData)
    (ν : ℂ → OrdinaryEndpoint) (S : ℂ → ℤˣ → JetKernel G.shell.p)
    (g : ℂ) (w : ℤˣ) (j : ℕ) : Prop := ∀ k < Nat.succ j,
  let K := sourceRGIntegration G
    (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true)
  let J := (markedFlow G ν S g w k).normalize (nativeDivisor G g k)
  ∀ n (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ),
    Summable (fun i => (markedTerm K k (bulk G ν g k) J i).value n a x)

@[expose] noncomputable def targetS (G : AdaptedInfraredCutoffData)
    (ν : ℂ → OrdinaryEndpoint) (S : ℂ → ℤˣ → JetKernel G.shell.p)
    (g : ℂ) (w : ℤˣ) (j : ℕ) (L : ℝ) (m : Fin 2) :
    Alg (irDim (packet7InitialRadius G) L) :=
  let p := Nat.succ j
  if m = 0 then packet7C3AntiperiodizeOrdinary G L (bulk G ν g p)
  else packet7C3CalibratedAntiperiodization G L (markedFlow G ν S g w p) -
    packet7C3ComplexOutgoingDensity G g p w • nativeSourceUnit G g w L p

@[expose] def Prefix (G : AdaptedInfraredCutoffData) (R ε : ℝ) (g : ℂ) (j : ℕ) : Prop :=
  g ∈ Metric.ball (0 : ℂ) R ∧ ∀ k ≤ Nat.succ j, ‖packet7C3ComplexQuartic G k g‖ ≤ ε

@[expose] def AtDepth (G : AdaptedInfraredCutoffData)
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (κ ρ : ℝ) (hκ : 0 ≤ κ)
    (ν : ℂ → OrdinaryEndpoint) (S : ℂ → ℤˣ → JetKernel G.shell.p)
    (U : ∀ (_g : ℂ) (j : ℕ) (L : ℝ),
      NativePositionPeriodWords
        (nativePositionTrackLabels base (Nat.succ j)).2
        (packet7InitialRadius G / 2 * L) κ ρ (((2 : ℝ) ^ Nat.succ j)⁻¹))
    (W : ∀ (_g : ℂ) (j : ℕ),
      NativePositionPlaneWords
        (nativePositionTrackLabels base (Nat.succ j)).2 κ ρ (((2 : ℝ) ^ Nat.succ j)⁻¹))
    (w : ℤˣ) (g : ℂ) (j : ℕ) : Prop :=
  let row := fun (k : ℕ) (L : ℝ) (hT : 0 < packet7InitialRadius G / 2 * L)
      (m : Fin 2)
      (Y : NativePositionPeriodWords
        (nativePositionTrackLabels base (Nat.succ k)).2
        (packet7InitialRadius G / 2 * L) κ ρ (((2 : ℝ) ^ Nat.succ k)⁻¹)) =>
      nativePositionTorusTrackRow base G (Nat.succ k) L hT m
        (fun n => Subtype.val (Y n))
  let planeAt := fun (k : ℕ) (L : ℝ) => nativePositionPlaneWordsAtPeriod
    (nativePositionTrackLabels base (Nat.succ k)).2 (packet7InitialRadius G / 2 * L)
    κ ρ (((2 : ℝ) ^ Nat.succ k)⁻¹) hκ
  let pairMass := nativeJetPositionPairMass
      (fun k => (nativePositionTrackLabels base (Nat.succ k)).2.degree)
      (fun k => (nativePositionTrackLabels base (Nat.succ k)).2.directions)
      (fun L => packet7InitialRadius G / 2 * L) κ ρ
      (fun k => ((2 : ℝ) ^ Nat.succ k)⁻¹)
  MarkedSums G ν S g w j ∧
    Packet7R1LatticeReceivingRows G Nat.succ row (targetS G ν S g w) j
      (fun L => planeAt j L (W g j)) ∧
    Tendsto (fun L => pairMass j L (U g j L - planeAt j L (W g j))) atTop (𝓝 0)

@[expose] def Packet7W4 (G : AdaptedInfraredCutoffData)
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (ν : ℂ → OrdinaryEndpoint)
    (S : ℂ → ℤˣ → JetKernel G.shell.p)
    (U : ∀ (_g : ℂ) (j : ℕ) (L : ℝ),
      NativePositionPeriodWords
        (nativePositionTrackLabels base (Nat.succ j)).2
        (packet7InitialRadius G / 2 * L) κ ρ (((2 : ℝ) ^ Nat.succ j)⁻¹))
    (W : ∀ (_g : ℂ) (j : ℕ),
      NativePositionPlaneWords
        (nativePositionTrackLabels base (Nat.succ j)).2 κ ρ (((2 : ℝ) ^ Nat.succ j)⁻¹))
    (w : ℤˣ) (R ε : ℝ) : Prop :=
  ∀ g, Prefix G R ε g 0 → AtDepth G base κ ρ hκ ν S U W w g 0

@[expose] def Packet7W1Step (G : AdaptedInfraredCutoffData)
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (ν : ℂ → OrdinaryEndpoint)
    (S : ℂ → ℤˣ → JetKernel G.shell.p)
    (U : ∀ (_g : ℂ) (j : ℕ) (L : ℝ),
      NativePositionPeriodWords
        (nativePositionTrackLabels base (Nat.succ j)).2
        (packet7InitialRadius G / 2 * L) κ ρ (((2 : ℝ) ^ Nat.succ j)⁻¹))
    (W : ∀ (_g : ℂ) (j : ℕ),
      NativePositionPlaneWords
        (nativePositionTrackLabels base (Nat.succ j)).2 κ ρ (((2 : ℝ) ^ Nat.succ j)⁻¹))
    (w : ℤˣ) (R ε : ℝ) : Prop :=
  ∀ g j, Prefix G R ε g (j+1) → AtDepth G base κ ρ hκ ν S U W w g j →
    AtDepth G base κ ρ hκ ν S U W w g (j+1)

theorem packet7W1_of_base_and_step (G : AdaptedInfraredCutoffData)
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (ν : ℂ → OrdinaryEndpoint)
    (S : ℂ → ℤˣ → JetKernel G.shell.p)
    (U : ∀ (_g : ℂ) (j : ℕ) (L : ℝ),
      NativePositionPeriodWords
        (nativePositionTrackLabels base (Nat.succ j)).2
        (packet7InitialRadius G / 2 * L) κ ρ (((2 : ℝ) ^ Nat.succ j)⁻¹))
    (W : ∀ (_g : ℂ) (j : ℕ),
      NativePositionPlaneWords
        (nativePositionTrackLabels base (Nat.succ j)).2 κ ρ (((2 : ℝ) ^ Nat.succ j)⁻¹))
    (w : ℤˣ) (R ε : ℝ)
    (hb : ∀ g, Prefix G R ε g 0 → AtDepth G base κ ρ hκ ν S U W w g 0)
    (hs : ∀ g j, Prefix G R ε g (j+1) →
      AtDepth G base κ ρ hκ ν S U W w g j → AtDepth G base κ ρ hκ ν S U W w g (j+1)) :
    ∀ g j, Prefix G R ε g j → AtDepth G base κ ρ hκ ν S U W w g j := by
  intro g j
  induction j with
  | zero => exact hb g
  | succ j ih => exact fun h => hs g j h (ih ⟨h.1, fun k hk => h.2 k (hk.trans (Nat.le_succ _))⟩)

end TiltedIsing.Impl.Reference.Packet7R1
