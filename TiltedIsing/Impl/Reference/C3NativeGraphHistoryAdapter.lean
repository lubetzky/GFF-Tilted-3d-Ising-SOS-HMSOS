-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedModeShapes
public import TiltedIsing.Impl.Reference.C3NativeSampledOrdinary
public import TiltedIsing.Impl.RG.JetKernelHistoryBetaDifferences
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound

/-! # Native graph coefficients and the selected-history beta adapter

This module records the finite native coefficient identity used before the
plane sampling step, and specializes the finite sampled seed-Lipschitz
estimate to the actual C.3 selected history. The recursive plane/sampled
identity remains the separate proposition `Packet7C3PlaneStepSamplingIdentity`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG
open Metric MeasureTheory

/-- The selected native kinetic ratios at every depth. This is the same
sequence used by `packet7C3NativeOrdinaryHistory`. -/
noncomputable def packet7C3SelectedNativeRatios
    (G : AdaptedInfraredCutoffData) (g : ℂ) : ℕ → ℂ :=
  let P := packet7C3Parameters G
  let c := packet7InitialRadius G
  let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
  fun k => P.scalarRatio (limitLocalValues c (V k))

/-- The native reference pairing at each selected scale, with the selected
kinetic ratios in its shell covariance. -/
noncomputable def packet7C3SelectedNativePairing
    (G : AdaptedInfraredCutoffData) (g : ℂ) (k : ℕ) :
    JetKernelOneStepPairingData G.shell.p :=
  sourceRGShellPairing G
    (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true k)

/-- At finite volume the actual native `partialWick`/`logNormalized`
coefficient is its finite connected balanced-Wick graph expansion. The right
side retains ordered input degrees, colour assignments, Taylor slots, and
the factorial normalization. This is the concrete coefficient identity to
which the graphwise plane/lattice sampling theorem is applied. -/
abbrev packet7C3NativePartialWickLogNormalizedCoefficient_eq_graphExpansion :=
  packet7C3PreparedShell_logCoefficient_eq_modeShapeSum

/-- The sampled beta at depth `j` for the actual C.3 coupling-dependent
kinetic shells, selected history, and selected ordinary seed. -/
noncomputable def packet7C3SelectedSampledBeta
    (G : AdaptedInfraredCutoffData)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (g : ℂ) (j : ℕ) : JetLocalCoefficients :=
  let P := packet7C3Parameters G
  let c := packet7InitialRadius G
  let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
  let z k := P.scalarRatio (limitLocalValues c (V k))
  let H := packet7C3NativeOrdinaryHistory G g
  let I := packet7C3SampledOrdinarySeed G ν (1 + z 0)
  let K := sourceRGIntegration G (criticalComplexShells G z true)
  jetFlowBetaFromWithSampling K G.shell H I j

/-- Exact common-disc target for the varying selected-history part of T4.
The single Lipschitz constant is chosen before the two couplings and depth;
both the seed, the selected kinetic shells, and the prescribed history vary
with the coupling in this definition. -/
def Packet7C3SelectedHistoryBetaCommonDisc
    (G : AdaptedInfraredCutoffData)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (R ε : ℝ) : Prop :=
  0 < R ∧ 0 < ε ∧ ∃ M : ℝ, 0 ≤ M ∧
    ∀ g₁ g₂ : ℂ, g₁ ∈ ball (0 : ℂ) R → g₂ ∈ ball (0 : ℂ) R →
      ∀ j : ℕ,
        (∀ k ≤ j, ‖packet7C3ComplexQuartic G k g₁‖ ≤ ε) →
        (∀ k ≤ j, ‖packet7C3ComplexQuartic G k g₂‖ ≤ ε) →
          ‖jetFlowLocalEncode (packet7C3SelectedSampledBeta G ν g₁ j) -
            jetFlowLocalEncode (packet7C3SelectedSampledBeta G ν g₂ j)‖ ≤
              M * ‖g₁ - g₂‖

/-- At a fixed coupling and depth, the existing finite-history beta map has
the prescribed initial-input Lipschitz bound when evaluated on the actual C.3
native history and shell pairings. Shell controls and sampling validity are
explicit arguments; trim and readout controls follow from `bounds`. -/
theorem packet7C3SelectedHistory_beta_initialDifferenceAt
    [JetSamplingKernel]
    (C : JetFlowConstants) (bounds : JetFlowCalculusBounds C)
    (G : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hquartic : ∀ k ≤ j, ‖packet7C3ComplexQuartic G k g‖ ≤ C.ε₀)
    (hRatio : ∀ k ≤ j,
      ‖packet7C3SelectedNativeRatios G g (k + 1)‖ ≤ C.ε₀)
    (S : ∀ k, k ≤ j → JetKernelTreeShellControl
      (packet7C3SelectedNativePairing G g k) C.κ
      (infraredScale G.shell k) C.c₁ C.cΓ)
    (hd : ∀ k, k ≤ j → JetSamplingKernel.Valid G.shell (k + 1))
    (u v : JetKernelTreeFlowSpace G.shell.p C G.shell 0)
    (hu : ‖u‖ ≤ 3 * C.cS * C.ε₀) (hv : ‖v‖ ≤ 3 * C.cS * C.ε₀) :
    let htrim : ∀ k, k ≤ j → ∀ K : JetKernel G.shell.p,
      (K.trim G.shell (k + 1)).normAt C.κ C.ρ (infraredScale G.shell (k + 1)) ≤
        ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale G.shell k) :=
      fun k hk K => bounds.trim_bound G.shell k (hd k hk) G.shell.p K
    let hread : ∀ K : JetKernel G.shell.p,
      K.FiniteAt C.κ C.ρ (infraredScale G.shell j / 2) →
      ENNReal.ofReal ((K.localReadout (infraredScale G.shell j / 2)).magnitude : ℝ) ≤
        ENNReal.ofReal (C.CL * C.ρ⁻¹ ^ 2) * K.normAt C.κ C.ρ
          (infraredScale G.shell j / 2) :=
      fun K hK => bounds.readout_bound G.shell.p K _
        (half_pos (div_pos G.shell.dStar.property (by positivity))) hK
    ‖jetKernelFiniteHistoryBetaMap C (packet7C3SelectedNativePairing G g)
        G.shell (packet7C3NativeOrdinaryHistory G g) j S hd htrim hread (u, 0) -
      jetKernelFiniteHistoryBetaMap C (packet7C3SelectedNativePairing G g)
        G.shell (packet7C3NativeOrdinaryHistory G g) j S hd htrim hread (v, 0)‖ ≤
        (C.calculusBetaConstant * jetFlowDecay ^ j) * ‖u - v‖ := by
  have hlocal (k : ℕ) (hk : k ≤ j) :
      (((packet7C3NativeOrdinaryHistory G g).localCoefficients k).magnitude : ℝ) ≤
        C.ε₀ := by
    have hq : ‖packet7C3ComplexQuartic G k g‖ ≤ C.ε₀ := hquartic k hk
    simpa [packet7C3NativeOrdinaryHistory, JetLocalCoefficients.magnitude,
      Pi.zero_apply, C.epsilon_pos.le] using hq
  have hnorm (k : ℕ) (hk : k ≤ j) :
      ‖(packet7C3NativeOrdinaryHistory G g).normalization k - 1‖ ≤ C.ε₀ := by
    simpa [packet7C3NativeOrdinaryHistory, packet7C3SelectedNativeRatios,
      add_sub_cancel_left] using hRatio k hk
  have hs (k : ℕ) : 0 < infraredScale G.shell k :=
    div_pos G.shell.dStar.property (by positivity)
  have htrim (k : ℕ) (hk : k ≤ j) (K : JetKernel G.shell.p) :
      (K.trim G.shell (k + 1)).normAt C.κ C.ρ (infraredScale G.shell (k + 1)) ≤
        ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale G.shell k) :=
    bounds.trim_bound G.shell k (hd k hk) G.shell.p K
  have hread (K : JetKernel G.shell.p)
      (hK : K.FiniteAt C.κ C.ρ (infraredScale G.shell j / 2)) :
      ENNReal.ofReal ((K.localReadout (infraredScale G.shell j / 2)).magnitude : ℝ) ≤
        ENNReal.ofReal (C.CL * C.ρ⁻¹ ^ 2) * K.normAt C.κ C.ρ
          (infraredScale G.shell j / 2) :=
    bounds.readout_bound G.shell.p K _ (half_pos (hs j)) hK
  dsimp only
  exact jetKernelFiniteHistoryBetaMap_initial_difference_closed C bounds
    (packet7C3SelectedNativePairing G g) G.shell
    (packet7C3NativeOrdinaryHistory G g) j S hd htrim hread u v hu hv hlocal hnorm

end TiltedIsing.Impl.Reference
