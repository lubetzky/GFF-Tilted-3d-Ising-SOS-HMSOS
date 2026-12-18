-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartRestartedMoment

/-! # Reassemble the retained and scalar changes before a physical restart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped FirstSourceGaussianBanach

local instance centeredRestartRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- Recombine the absolute scalar and retained changes with the ordinary
connected series. Both outgoing moments have nonzero scalar part, and
their normalized interaction difference is the sum of the retained change. -/
theorem physicalT3PreparedStep_centered_connected_eq_of_splitSum
    (k : ℕ) (P₀ P₁ W Δ : Algebra G.modes) (z₀ zΔ : ℂ)
    (hP₀ : IsNilpotent P₀) (hP₁ : IsNilpotent P₁)
    (hW : IsNilpotent W) (hWΔ : IsNilpotent (W + Δ)) :
    let C := physicalT3HybridCovariance G A u k
    let ψ := G.projection (physicalNativeShellChart A) (k + 1)
    let L₀ := finiteVolumeBBFGridLogCoefficient C ψ P₀
    let L₁ := finiteVolumeBBFGridLogCoefficient C ψ P₁
    let vac r := grassmannScalarPart G.modes (L₁ r - L₀ r) • (1 : Algebra G.modes)
    let ret r := L₁ r - L₀ r - vac r
    Summable (fun r => ‖L₀ r‖) → HasSum L₀ (z₀ • 1 + W) →
    Summable (fun r => ‖vac r‖) → HasSum vac (zΔ • 1) →
    Summable (fun r => ‖ret r‖) → HasSum ret Δ →
    let M₀ := physicalT3PreparedStep G A u k P₀
    let M₁ := physicalT3PreparedStep G A u k P₁
    let normalized (M : Algebra G.modes) :=
      finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes M)⁻¹ • M)
    grassmannScalarPart G.modes M₀ = Complex.exp z₀ ∧
      grassmannScalarPart G.modes M₁ = Complex.exp (z₀ + zΔ) ∧
      grassmannScalarPart G.modes M₀ ≠ 0 ∧ grassmannScalarPart G.modes M₁ ≠ 0 ∧
      normalized M₁ - normalized M₀ = Δ := by
  intro C ψ L₀ L₁ vac ret h₀ h₀sum hVac hVacSum hRet hRetSum M₀ M₁ normalized
  have hsplit r : L₀ r + vac r + ret r = L₁ r := by
    dsimp only [ret]
    abel
  have h₁ : Summable (fun r => ‖L₁ r‖) :=
    ((h₀.add hVac).add hRet).of_nonneg_of_le (fun _ => norm_nonneg _) fun r => by
      rw [← hsplit r]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have h₁sum : HasSum L₁ ((z₀ + zΔ) • 1 + (W + Δ)) := by
    have h := ((h₀sum.add hVacSum).add hRetSum).congr_fun (fun r => (hsplit r).symm)
    convert h using 1
    rw [add_smul]
    abel
  have hBase := physicalT3PreparedStep_connected_eq_of_connectedSum
    G A u k P₀ W hP₀ hW z₀ h₀ h₀sum
  have hPerturbed := physicalT3PreparedStep_connected_eq_of_connectedSum
    G A u k P₁ (W + Δ) hP₁ hWΔ (z₀ + zΔ) h₁ h₁sum
  refine ⟨hBase.1, hPerturbed.1, hBase.2.1, hPerturbed.2.1, ?_⟩
  have hNorm₁ : normalized M₁ = W + Δ := hPerturbed.2.2
  have hNorm₀ : normalized M₀ = W := hBase.2.2
  rw [hNorm₁, hNorm₀]
  abel

end TiltedIsing.Impl.RG.Packet3
