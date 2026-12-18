-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioLimit
public import TiltedIsing.Impl.RG.FiniteWindowStagedReferenceTelescope
import Mathlib.Tactic

/-! # The transported plane shell limits: statement and read-limit reduction 

The all-order plane shell limit is the plane half of `Packet9StagedTransportedShellLimits`
(`FiniteWindowStagedReferenceTelescope.lean`), the clause `hShell` of
`packet9ReferenceTestedTelescope_of_stagedJetEstimates`. This file

* names that half (`Packet9TransportedPlaneShellLimits`) and shows it is a projection of the
 consumer's clause (`packet9TransportedPlaneShellLimits_of_stagedTransportedShellLimits`), so that
 the statement is by construction the one the consumer reads;
* shows that `Packet9PlaneShellLimits D g J` is the existence of the limit `L → ∞` of the
 fixed-period mixed derivative `packet9ShellScalarAt D g J j` (`packet9PlaneShellLimits_iff`);
* reduces it, on a uniform ratio ball (`Packet9SignedShellUniformRatioBall`), to the existence of
 the limit of the same mixed derivative read at the cutoff-free ratios `Z k L` of the
 period-`L` run (`packet9PlaneShellLimits_iff`): the two readings differ by a term
 tending to `0` (`packet9SignedShell_ratioDifference_tendsto_of_uniformBall`). The cutoff-free
 reading is the one on which the occurrence rows live (`OccurrenceRows`, with two marks). -/

public section

open Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Height
open GMT20Parameters Packet7R1
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- **The transported plane shell limits** at the chart `D`, coupling `u` and chirality data `c`:
for every number `m ≥ 3` of sources, every annular scale data `ε, R, S`, there is a constant `k₁`
such that for all uniformly annular edge profile lists `a` and all `k ≥ k₁` the plane shells of the
transported profiles `packet9TransportedSourceR c (a i) k` exist at every depth `j`
(`Packet9PlaneShellLimits`).  This is the first conjunct of `Packet9StagedTransportedShellLimits`. -/
@[expose] def Packet9TransportedPlaneShellLimits
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ) : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ (ε R : ℝ) (S : ℕ × ℕ → ℝ), ∃ k₁ : ℕ+,
    ∀ a : Fin m → EdgeSourceProfiles, Packet10UniformAnnularEdgeProfiles ε R S a →
      ∀ k : ℕ+, k₁ ≤ k →
        Packet9PlaneShellLimits D u (fun i ω => packet9TransportedSourceR c (a i) k ω)

/-- The plane half of the consumer's clause `Packet9StagedTransportedShellLimits` (PROVEN; a
projection). -/
theorem packet9TransportedPlaneShellLimits_of_stagedTransportedShellLimits
    {D : AdaptedInfraredCutoffData} {u : ℝ} {c : Fin 3 → Bool → ℂ}
    (h : Packet9StagedTransportedShellLimits D u c) :
    Packet9TransportedPlaneShellLimits D u c := fun m hm ε R S => by
  obtain ⟨k₁, hk⟩ := h m hm ε R S
  exact ⟨k₁, fun a ha k hk' => (hk a ha k hk').1⟩

/-- `Packet9PlaneShellLimits` is the existence of the infinite-period limit of the fixed-period
mixed derivative at every depth (PROVEN): the plane shell is the `limUnder` of
`packet9ShellScalarAt`, which is the limit as soon as a limit exists. -/
theorem packet9PlaneShellLimits_iff (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) :
    Packet9PlaneShellLimits D g J ↔
      ∀ j : ℕ, ∃ ℓ : ℂ, Tendsto (packet9ShellScalarAt D g J j) atTop (𝓝 ℓ) := by
  constructor
  · intro h j
    exact ⟨_, h j⟩
  · intro h j
    rw [packet9PlaneShell_eq_limUnder]
    exact tendsto_nhds_limUnder (h j)

/-- **The read-limit reduction** (PROVEN).  If at depth `j` the signed shell scalar has a
period-independent bound on a complex ball around the native ratio prefix
(`Packet9SignedShellUniformRatioBall`) and the cutoff-free ratios `Z k L` of the period-`L` run tend
to the native ratios, then the existence of the limit of the mixed derivative at native ratios is
equivalent to the existence of the limit of the mixed derivative read at the ratios `Z k L`. -/
theorem packet9_exists_limit_shellScalarAt_iff_read
    (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (Z : ℕ → ℝ → ℂ)
    (hZ : ∀ k ≤ j, Tendsto (Z k) atTop (𝓝 (nativeStepRatio D (g : ℂ) k)))
    {δ B : ℝ} (hBall : Packet9SignedShellUniformRatioBall D g J j δ B) :
    (∃ ℓ : ℂ, Tendsto (packet9ShellScalarAt D g J j) atTop (𝓝 ℓ)) ↔
      ∃ ℓ : ℂ, Tendsto (fun L : ℝ => gmt20MixedDerivative
        (gmt20SignedShellScalar (packet7C3Parameters D) packet7C3UVProfile
          (packet7InitialRadius D) packet7Gaussian (g : ℂ) (fun k => Z k L)
          (packet9BareProfileFourier J (packet9InitialDensity D g)) j L)) atTop (𝓝 ℓ) := by
  have hDiff := packet9SignedShell_ratioDifference_tendsto_of_uniformBall D g J j Z hZ hBall
  constructor
  · rintro ⟨ℓ, hℓ⟩
    refine ⟨ℓ, ?_⟩
    have h := hℓ.sub hDiff
    simpa only [sub_zero, sub_sub_cancel] using h
  · rintro ⟨ℓ, hℓ⟩
    refine ⟨ℓ, ?_⟩
    have h := hDiff.add hℓ
    simpa only [zero_add, sub_add_cancel] using h

/-- **The plane shell limits from the cutoff-free read limits** (PROVEN UNDER FURTHER ASSUMPTIONS:
the uniform ratio ball at every depth, the convergence `Z k L → nativeStepRatio`, and the existence
of the limit of the read at the ratios `Z k L`).  This is the form in which an occurrence-row
argument delivers the plane limit. -/
theorem packet9PlaneShellLimits_of_readLimits
    (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (Z : ℕ → ℝ → ℂ)
    (hZ : ∀ k, Tendsto (Z k) atTop (𝓝 (nativeStepRatio D (g : ℂ) k)))
    (hBall : ∀ j : ℕ, ∃ δ B : ℝ, Packet9SignedShellUniformRatioBall D g J j δ B)
    (hRead : ∀ j : ℕ, ∃ ℓ : ℂ, Tendsto (fun L : ℝ => gmt20MixedDerivative
      (gmt20SignedShellScalar (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian (g : ℂ) (fun k => Z k L)
        (packet9BareProfileFourier J (packet9InitialDensity D g)) j L)) atTop (𝓝 ℓ)) :
    Packet9PlaneShellLimits D g J := by
  rw [packet9PlaneShellLimits_iff]
  intro j
  obtain ⟨δ, B, hδB⟩ := hBall j
  exact (packet9_exists_limit_shellScalarAt_iff_read D g J j Z (fun k _ => hZ k) hδB).2 (hRead j)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
