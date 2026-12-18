-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteCutoffDecomposition
public import TiltedIsing.Impl.RG.ReferenceLatticeHigherAnnularContinuation
public import TiltedIsing.Impl.RG.SourceTransportComparisonR
import TiltedIsing.Impl.RG.ReferenceTerminalTailRepaired
import Mathlib.Tactic

/-! # Reference telescope: small-coupling assembly

The reference analytic core remains an explicit input. This module combines its native
signed total and zero cancellation with the adapted-cutoff zero theorem, retaining the small
complex-coupling disc and the compact, unit-volume shape family required by that theorem.
-/

@[expose] public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer
open scoped Topology FourierTransform SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

/-- The analytic input for the reference side of the tested telescope. Its final two clauses
are the signed native total and its cancellation at zero; the actual adapted cutoff limit is
assembled below from the independent small-coupling theorem. -/
def Packet9ReferenceNativeCancellationCore
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ) : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ ε R S, ∃ k₁ : ℕ+,
    ∀ a : Fin m → EdgeSourceProfiles,
      ∀ ha : Packet10UniformAnnularEdgeProfiles ε R S a,
        ∀ k : ℕ+, k₁ ≤ k →
          let Jp := fun i ω => packet9TransportedSourceR c (a i) k ω
          Packet9ScalarUVGerm D u Jp ∧
          (∀ᶠ L : ℝ in atTop, ∀ᶠ t : Fin m → ℂ in 𝓝 0,
            Tendsto (fun N => packet9UVScalarFunN D u Jp L N t) atTop
              (𝓝 (packet9UVScalarFun D u Jp L t))) ∧
          ((∀ᶠ L : ℝ in atTop, AnalyticAt ℂ (packet9UVScalarFun D u Jp L) 0) ∧
            ∀ j : ℕ, ∀ᶠ L : ℝ in atTop,
              AnalyticAt ℂ (packet9ShellScalarFun D u Jp j L) 0) ∧
          Packet9PlaneUVLimit D u Jp ∧
          Packet9PlaneShellLimits D u Jp ∧
          Packet9InfraredSumIdentity D u Jp ∧
          Tendsto (packet9UVFirstCumulant D u Jp) atTop (𝓝 0)

private theorem packet9_referenceCutoff_congr
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    {B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ} (hB₁ : B₁.det ≠ 0) (hB₂ : B₂.det ≠ 0)
    (h : B₁ = B₂) {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hcompact : ∀ i ω, HasCompactSupport (𝓕 (J i ω : ReferenceSamplingPlane → ℂ))) :
    referenceLatticeHigherAnnularCutoff P χ B₁ hB₁ J hcompact =
      referenceLatticeHigherAnnularCutoff P χ B₂ hB₂ J hcompact := by
  subst B₂
  have hp : hB₁ = hB₂ := Subsingleton.elim _ _
  subst hB₂
  rfl

/-- Assemble component (b) on the small complex-coupling disc. The torus family is explicitly
written as a dilation, by at least one, of the compact unit-volume shape family needed by the
adapted-cutoff zero theorem. -/
theorem packet9ReferenceTestedTelescope_of_nativeCancellationCore
    (P : GMT20WardTorusParameters) {w δ : ℝ}
    (hP : ReferenceLatticeWardHasGaussianWidth P w) (hδ : 0 < δ) (hw : δ ≤ w)
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1)
    (T : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (hT : ∀ i, (T i).det ≠ 0)
    (hshape : ∀ i, ∃ q : Matrix (Fin 2) (Fin 2) ℝ × ℝ,
      q.1 ∈ K ∧ 1 ≤ q.2 ∧ T i = Real.sqrt q.2 • q.1)
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ)
    (hcore : Packet9ReferenceNativeCancellationCore D u c) :
    ∃ ρ > (0 : ℝ), ∀ g : ℂ, g ∈ Metric.ball 0 ρ →
      Packet9ReferenceTestedTelescope D u P χ T hT c g := by
  obtain ⟨ρ, hρ, hsmall⟩ :=
    referenceLatticeHigherAnnularPairing_nested_zero_smallCoupling P hP hδ hw χ K hK hvol
  let q : ℕ → Matrix (Fin 2) (Fin 2) ℝ × ℝ := fun i => Classical.choose (hshape i)
  have hq (i : ℕ) : (q i).1 ∈ K ∧ 1 ≤ (q i).2 ∧ T i = Real.sqrt (q i).2 • (q i).1 :=
    Classical.choose_spec (hshape i)
  let S : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun i => (q i).1
  let V : ℕ → ℝ := fun i => (q i).2
  have hS : ∀ i, S i ∈ K := fun i => (hq i).1
  have hV : ∀ i, 1 ≤ V i := fun i => (hq i).2.1
  have hTS : ∀ i, T i = Real.sqrt (V i) • S i := fun i => (hq i).2.2
  have hdet : ∀ i, (Real.sqrt (V i) • S i).det ≠ 0 := by
    intro i
    rw [← hTS i]
    exact hT i
  refine ⟨ρ, hρ, ?_⟩
  intro g hg
  intro m hm ε R S₀
  obtain ⟨k₁, hk₁⟩ := hcore m hm ε R S₀
  refine ⟨k₁, ?_⟩
  intro a ha k hk
  let Jp : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ) :=
    fun i ω => packet9TransportedSourceR c (a i) k ω
  obtain ⟨hGerm, hN, hAnalytic, hPlaneUV, hPlaneShells, hNativeTotal, hCancel⟩ :=
    hk₁ a ha k hk
  obtain ⟨hshell, hNativeIdentity⟩ := hNativeTotal
  have hsumValue : (∑' j, packet9PlaneShell D u Jp j) =
      0 - packet9PlaneUVScalar D u Jp := by
    have hlim := tendsto_nhds_unique hNativeIdentity hCancel
    linear_combination hlim
  have hsum : HasSum (packet9PlaneShell D u Jp)
      (0 - packet9PlaneUVScalar D u Jp) := by
    rw [← hsumValue]
    exact hshell.hasSum
  let J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ) :=
    fun i ω => packet9TransportedSource c (a i) k ω
  have hcompact : ∀ i ω, HasCompactSupport (𝓕 (J i ω : ReferenceSamplingPlane → ℂ)) :=
    fun i ω => packet9_transportedSource_fourier_hasCompactSupport ha c k i ω
  have haway : ∀ i ω, (0 : ReferenceSamplingPlane) ∉
      tsupport (𝓕 (J i ω : ReferenceSamplingPlane → ℂ)) :=
    fun i ω => packet9_transportedSource_fourier_zero_notMem ha c k i ω
  have hcutoff := hsmall (l := (atTop : Filter ℕ)) S hS V hV hdet m hm J hcompact haway
  refine ⟨hGerm, hN, hAnalytic, hPlaneUV, hPlaneShells, 0, hsum, ?_⟩
  intro η hη
  filter_upwards [] with i
  have hloc := hcutoff.1 i
  have hcutoffEq :
      referenceLatticeHigherAnnularCutoff P χ (T i) (hT i) J hcompact =
        referenceLatticeHigherAnnularCutoff P χ (Real.sqrt (V i) • S i) (hdet i)
          J hcompact := by
    exact packet9_referenceCutoff_congr P χ (hT i) (hdet i) (hTS i) J hcompact
  have hlocT : TendstoLocallyUniformlyOn
      (referenceLatticeHigherAnnularCutoff P χ (T i) (hT i) J hcompact)
      0 atTop (Metric.ball 0 ρ) := by
    rw [hcutoffEq]
    exact hloc
  exact Metric.tendsto_nhds.mp (hlocT.tendsto_at hg) η hη

#print Packet9ReferenceNativeCancellationCore
#print Packet9ReferenceTestedTelescope

end TiltedIsing.Impl.RG.Weak51
