-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardChartTransfer
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic

/-!
# Existence of the Ward test profiles

For a real test function `ψ ∈ C_c^∞(B_r ∖ {0})` of the height momentum we construct the Schwartz
profiles `J₁, J₂` of the proof of Proposition 5.50 [`thm:sharp-source-flow`] (`Packet8WardTestProfiles`): `Ĵ₁(-k) = ψ(k)`, `Ĵ₂ ∈
C_c^∞(U ∖ {0})` with `Ĵ₂ ≡ 1` near the support of `ψ`, in the native momentum `k` and the
convention `Ĵ(k) = 𝓕 J (k/2π)`. Both are inverse Fourier transforms of compactly supported smooth
functions (Fourier inversion on the Schwartz space).
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped ContDiff FourierTransform SchwartzMap Manifold

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference

noncomputable section

local notation "Plane" => HeightTestPlane

/-- A smooth cutoff, equal to one near a compact set, supported in an open set. -/
theorem exists_smooth_bump {K V : Set (ℝ × ℝ)} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ V ∧
      ∃ N : Set (ℝ × ℝ), IsOpen N ∧ K ⊆ N ∧ ∀ k ∈ N, χ k = 1 := by
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open hV hKV
  have hh : 0 < δ / 2 := by positivity
  have hts : cthickening (δ / 2) K ⊆ thickening δ K :=
    cthickening_subset_thickening' hδ (by linarith) K
  obtain ⟨f, hf, -, hfs, hf1⟩ := exists_contMDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (𝓘(ℝ, ℝ × ℝ)) (isOpen_thickening (δ := δ) (E := K)) isClosed_cthickening hts
  have hfd : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.1 hf
  have hsub : tsupport f ⊆ cthickening δ K := by
    refine closure_minimal ?_ isClosed_cthickening
    rw [hfs]
    exact thickening_subset_cthickening δ K
  refine ⟨f, hfd, ?_, hsub.trans hδV, thickening (δ / 2) K, isOpen_thickening,
    self_subset_thickening hh K, fun k hk => ?_⟩
  · exact IsCompact.of_isClosed_subset (hK.cthickening) (isClosed_tsupport _) hsub
  · exact (hf1 k).1 (thickening_subset_cthickening _ _ hk)

/-- The linear equivalence `Plane ≃ ℝ × ℝ` of coordinates. -/
def packet8Coords : ReferenceSamplingPlane ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

theorem packet8Coords_apply (ξ : ReferenceSamplingPlane) : packet8Coords ξ = (ξ 0, ξ 1) := rfl

/-- A compactly supported smooth function of `k` as a Schwartz function of `ξ = k / 2π`, scaled
by `c`: `ξ ↦ f (c • (ξ 0, ξ 1))`. -/
theorem exists_schwartz_fourier {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (c : ℝ) (hc0 : c ≠ 0) :
    ∃ J : 𝓢(ReferenceSamplingPlane, ℂ),
      ∀ ξ : ReferenceSamplingPlane, 𝓕 (J : ReferenceSamplingPlane → ℂ) ξ =
        ((f (c • (ξ 0, ξ 1)) : ℝ) : ℂ) := by
  set g : ReferenceSamplingPlane → ℂ := fun ξ => ((f (c • (ξ 0, ξ 1)) : ℝ) : ℂ) with hg
  have hgd : ContDiff ℝ ∞ g := by
    have h1 : ContDiff ℝ ∞ fun ξ : ReferenceSamplingPlane => c • packet8Coords ξ :=
      (contDiff_const_smul c).comp packet8Coords.contDiff
    exact Complex.ofRealCLM.contDiff.comp (hf.comp h1)
  have hgc : HasCompactSupport g := by
    have h1 : HasCompactSupport fun ξ : ReferenceSamplingPlane => f (c • packet8Coords ξ) :=
      hc.comp_homeomorph (packet8Coords.toHomeomorph.trans (Homeomorph.smulOfNeZero c hc0))
    exact h1.comp_left Complex.ofReal_zero
  let S : 𝓢(ReferenceSamplingPlane, ℂ) := hgc.toSchwartzMap hgd
  let J : 𝓢(ReferenceSamplingPlane, ℂ) := 𝓕⁻ S
  refine ⟨J, fun ξ => ?_⟩
  have h1 : (𝓕 J : 𝓢(ReferenceSamplingPlane, ℂ)) = S := FourierInvPair.fourier_fourierInv_eq S
  have h2 : ⇑(𝓕 J : 𝓢(ReferenceSamplingPlane, ℂ)) =
      𝓕 (⇑J : ReferenceSamplingPlane → ℂ) := SchwartzMap.fourier_coe J
  rw [← h2, h1]
  rfl

/-- The Fourier data of a profile whose Fourier transform is `ξ ↦ f (c • (ξ 0, ξ 1))`. -/
theorem packet8ProfileFourier_of_fourier {J : 𝓢(ReferenceSamplingPlane, ℂ)} {f : ℝ × ℝ → ℝ} {c : ℝ}
    (hJ : ∀ ξ : ReferenceSamplingPlane, 𝓕 (J : ReferenceSamplingPlane → ℂ) ξ =
      ((f (c • (ξ 0, ξ 1)) : ℝ) : ℂ)) (k : ℝ × ℝ) :
    packet8ProfileFourier J k = ((f (c • ((2 * Real.pi)⁻¹ * k.1, (2 * Real.pi)⁻¹ * k.2)) : ℝ) : ℂ) := by
  unfold packet8ProfileFourier
  rw [hJ]
  simp

/-- **Existence of the test profiles** of the proof of Proposition 5.50 [`thm:sharp-source-flow`] for a real test
`ψ ∈ C_c^∞(ball r ∖ {0})` of the height momentum: Schwartz profiles `J₁, J₂` with `Ĵ₁(-k) = ψ(k)`
(in the native momentum `k`, `ψ` read through `packet8ReflInv`), `Ĵ₂ ∈ C_c^∞(U ∖ {0})` and
`Ĵ₂ ≡ 1` near the support. -/
theorem exists_packet8WardTestProfiles {r : ℝ} {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ ball (0 : Plane) r \ {0}) :
    ∃ J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ),
      Packet8WardTestProfiles (packet8NativeBall r) (fun k => ψ (packet8ReflInv k)) J₁ J₂ := by
  set ψn : ℝ × ℝ → ℝ := fun k => ψ (packet8ReflInv k) with hψn
  have hψnd : ContDiff ℝ ∞ ψn := hψ.comp contDiff_packet8ReflInv
  have hψnc : HasCompactSupport ψn := hc.comp_homeomorph packet8ReflInvCLE.toHomeomorph
  have hts : tsupport ψn ⊆ packet8ReflInv ⁻¹' tsupport ψ := by
    refine closure_minimal ?_ ((isClosed_tsupport ψ).preimage continuous_packet8ReflInv)
    intro k hk
    exact subset_tsupport ψ (by simpa [Function.mem_support, ψn] using hk)
  set V : Set (ℝ × ℝ) := packet8NativeBall r \ {0} with hV
  have hVo : IsOpen V :=
    (isOpen_ball.preimage continuous_packet8ReflInv).sdiff isClosed_singleton
  have hKV : tsupport ψn ⊆ V := fun k hk => by
    have := hs (hts hk)
    exact ⟨this.1, fun h0 => this.2 ((packet8ReflInv_eq_zero_iff k).2 h0)⟩
  obtain ⟨χ, hχd, hχc, hχV, N, hNo, hKN, hN1⟩ := exists_smooth_bump hψnc hVo hKV
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  obtain ⟨J₁, hJ₁⟩ := exists_schwartz_fourier hψnd hψnc (-(2 * Real.pi)) (neg_ne_zero.2 hpi)
  obtain ⟨J₂, hJ₂⟩ := exists_schwartz_fourier hχd hχc (2 * Real.pi) hpi
  have e2 : ∀ k : ℝ × ℝ, packet8ProfileFourier J₂ k = ((χ k : ℝ) : ℂ) := fun k => by
    rw [packet8ProfileFourier_of_fourier hJ₂]
    congr 2
    ext <;> simp <;> field_simp [Real.pi_ne_zero]
  have e1 : ∀ k : ℝ × ℝ, packet8ProfileFourier J₁ (-k) = ((ψn k : ℝ) : ℂ) := fun k => by
    rw [packet8ProfileFourier_of_fourier hJ₁]
    congr 2
    ext <;> simp <;> field_simp [Real.pi_ne_zero]
  refine ⟨J₁, J₂, hψnd, hψnc, fun k hk => hKV hk, e1, ⟨N, hNo, hKN, fun k hk => ?_⟩, ?_, ?_⟩
  · rw [e2, hN1 k hk]; simp
  · have : packet8ProfileFourier J₂ = fun k => ((χ k : ℝ) : ℂ) := funext e2
    rw [this]
    exact hχc.comp_left Complex.ofReal_zero
  · have : packet8ProfileFourier J₂ = fun k => ((χ k : ℝ) : ℂ) := funext e2
    rw [this]
    refine (closure_mono ?_).trans hχV
    intro k hk
    simpa [Function.mem_support] using hk

end

end TiltedIsing.Impl.RG.Weak51

