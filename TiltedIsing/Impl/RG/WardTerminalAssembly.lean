-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardInputsPairs
public import TiltedIsing.Impl.RG.ReferenceTerminalTailDefs
public import TiltedIsing.Impl.Reference.C3WardAbsorbed
import TiltedIsing.Impl.Reference.C3WardTerminalVolume

/-! # Absolute Ward shell summation from the tested terminal estimate -/

public section

open Filter Set
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock

/-- The Ward volume limit of the natural UV cutoffs is also the volume
limit of the UV mixed derivative of the signed run. -/
theorem packet8WardUV_volume_tendsto_of_cutoffAgreement
    (D : AdaptedInfraredCutoffData) (g : ℝ) (a b : Bool)
    (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) (uv : ℂ) :
    let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
    let U L := limUnder atTop (fun N : ℕ => scalarPart
      (packet7C3WardUVWeight D (g : ℂ) L N
        (packet8ChiralitySign a) (packet8ChiralitySign b)
        (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁))
        (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂))).mixedLog)
    (∀ᶠ L : ℝ in atTop, U L = packet9UVScalarAt D g J L) →
    Tendsto (fun L : Ici (1 : ℝ) => U L.val) atTop (𝓝 uv) →
    Tendsto (packet9UVScalarAt D g J) atTop (𝓝 uv) := by
  intro J U hCutoff hVolume
  exact ((tendsto_comp_val_Ici_atTop (a := (1 : ℝ))).mp hVolume).congr' hCutoff

/-- Fixed-stop volume limits and the tested geometric terminal bound yield
absolute summability and the signed plane Ward identity on the same run.
The difference of two adjacent terminal limits controls a single shell. -/
theorem packet8WardPlanePair_of_prefixVolumes_and_geometricTerminal
    (D : AdaptedInfraredCutoffData) (g : ℝ) (a b : Bool)
    (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) (value uv : ℂ) (shell : ℕ → ℂ)
    (C q : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
    let f₁ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)
    let f₂ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)
    let S L := packet7C3WardTestedShellScalar D (g : ℂ) L
      (packet8ChiralitySign a) (packet8ChiralitySign b) (f₁ L) (f₂ L)
    let T L := packet7C3WardTestedTerminalScalar D (g : ℂ) L
      (packet8ChiralitySign a) (packet8ChiralitySign b) (f₁ L) (f₂ L)
    Tendsto (packet9UVScalarAt D g J) atTop (𝓝 uv) →
    (∀ j, (packet9ShellScalarAt D g J j) =ᶠ[atTop] (fun L => S L j)) →
    (∀ j, Tendsto (fun L : Ici (1 : ℝ) => S L.val j) atTop (𝓝 (shell j))) →
    (∀ H, Tendsto (fun L : Ici (1 : ℝ) => (∑ j ∈ Finset.range H, S L.val j) + T L.val H)
      atTop (𝓝 (value - uv))) →
    (∀ H, ∀ᶠ L : Ici (1 : ℝ) in atTop, ‖T L.val H‖ ≤ C * q ^ H) →
    Summable (fun j => ‖packet9PlaneShell D g J j‖) ∧
      (∑' j, packet9PlaneShell D g J j) + packet9PlaneUVScalar D g J = value := by
  intro J f₁ f₂ S T hUV hTransport hShell hPrefix hBound
  let terminal H := (value - uv) - ∑ j ∈ Finset.range H, shell j
  have hTerminal (H : ℕ) :
      Tendsto (fun L : Ici (1 : ℝ) => T L.val H) atTop (𝓝 (terminal H)) := by
    have hPartial := tendsto_finsetSum (Finset.range H) fun j _ => hShell j
    simpa only [terminal, add_sub_cancel_left] using (hPrefix H).sub hPartial
  have hNorm (H : ℕ) : ‖terminal H‖ ≤ C * q ^ H :=
    le_of_tendsto (hTerminal H).norm (hBound H)
  have hStep (j : ℕ) : shell j = terminal j - terminal (j + 1) := by
    dsimp only [terminal]
    rw [Finset.sum_range_succ]
    abel
  have hSum : Summable (fun j => ‖shell j‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
      ((summable_geometric_of_lt_one hq₀ hq₁).mul_left (C + C * q))
    rw [hStep j]
    calc
      _ ≤ ‖terminal j‖ + ‖terminal (j + 1)‖ := norm_sub_le _ _
      _ ≤ C * q ^ j + C * q ^ (j + 1) := add_le_add (hNorm j) (hNorm (j + 1))
      _ = (C + C * q) * q ^ j := by rw [pow_succ]; ring
  have hTail : Tendsto (fun H : ℕ => C * q ^ H) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).const_mul C
  obtain ⟨_, _, hWard⟩ := packet7C3WardTestedShellSum_eq_of_prefixVolumes_and_terminalBound
    D (g : ℂ) (packet8ChiralitySign a) (packet8ChiralitySign b)
    (packet8ProfileFourier J₁) (packet8ProfileFourier J₂)
    value uv shell (fun H => C * q ^ H) hShell hPrefix hBound hTail hSum
  have hPlaneShell (j : ℕ) : packet9PlaneShell D g J j = shell j := by
    rw [packet9PlaneShell_eq_limUnder]
    have hS : Tendsto (fun L : ℝ => S L j) atTop (𝓝 (shell j)) :=
      (tendsto_comp_val_Ici_atTop (a := (1 : ℝ)) (f := fun L => S L j)).mp (hShell j)
    have hSigned : Tendsto (packet9ShellScalarAt D g J j) atTop (𝓝 (shell j)) :=
      hS.congr' (hTransport j).symm
    exact hSigned.limUnder_eq
  have hPlaneUV : packet9PlaneUVScalar D g J = uv := by
    rw [packet9PlaneUVScalar_eq_limUnder]
    exact hUV.limUnder_eq
  have hRead : packet9PlaneShell D g J = shell := funext hPlaneShell
  rw [hRead, hPlaneUV, add_comm (∑' j, shell j) uv]
  exact ⟨hSum, hWard⟩

end TiltedIsing.Impl.RG.Weak51
