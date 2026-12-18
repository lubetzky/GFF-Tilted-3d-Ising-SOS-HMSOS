-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusGreenCycle
public import TiltedIsing.Impl.RG.ReferenceDensityTorusSetup
import Mathlib.Tactic

/-! # Finite torus Fourier sampling of the Schwartz source tests -/

public section

open MeasureTheory Set
open scoped FourierTransform

namespace TiltedIsing.Impl.RG

/-- Label of a periodic Fourier sample in Mathlib's Fourier convention,
with the physical 2π absorbed into the transform. -/
@[expose] noncomputable def referenceDensitySourceFourierSample (L : ℝ)
    (J : SchwartzMap ReferenceDensityGreenPlane ℂ) (p : ℤ × ℤ) : ℂ :=
  𝓕 (J : ReferenceDensityGreenPlane → ℂ)
    (WithLp.toLp 2 ![(p.1 : ℝ)/L, (p.2 : ℝ)/L])

/-- A compact Fourier support meets only finitely many periodic lattice modes. -/
theorem referenceDensitySourceFourierSample_support_finite (L : ℝ) (hL : 0 < L)
    (J : SchwartzMap ReferenceDensityGreenPlane ℂ)
    (hJ : HasCompactSupport (𝓕 (J : ReferenceDensityGreenPlane → ℂ))) :
    {p : ℤ × ℤ | referenceDensitySourceFourierSample L J p ≠ 0}.Finite := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ReferenceDensityGreenPlane)).mp
    hJ.isBounded
  obtain ⟨M, hM⟩ := exists_int_ge (R * L)
  let s := (Finset.Icc (-M) M).product (Finset.Icc (-M) M)
  refine s.finite_toSet.subset ?_
  intro p hp
  let x : ReferenceDensityGreenPlane := WithLp.toLp 2 ![(p.1 : ℝ)/L, (p.2 : ℝ)/L]
  have hx : x ∈ tsupport (𝓕 (J : ReferenceDensityGreenPlane → ℂ)) :=
    subset_tsupport _ hp
  have hnx : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hx
  have h₀ : |(p.1 : ℝ) / L| ≤ R :=
    (PiLp.norm_apply_le x (0 : Fin 2)).trans hnx
  have h₁ : |(p.2 : ℝ) / L| ≤ R :=
    (PiLp.norm_apply_le x (1 : Fin 2)).trans hnx
  have hscale (k : ℤ) (hk : |(k : ℝ) / L| ≤ R) : k ∈ Finset.Icc (-M) M := by
    rw [abs_div, abs_of_pos hL, div_le_iff₀ hL] at hk
    have h := abs_le.mp (hk.trans hM)
    rw [Finset.mem_Icc]
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  exact Finset.mem_product.mpr ⟨hscale p.1 h₀, hscale p.2 h₁⟩

/-- One chiral periodized source, represented by its exact nonzero
Fourier samples. The L⁻² Fourier-series factor cancels the factor
L² from integrating a test against its torus density. -/
@[expose] noncomputable def referenceDensitySchwartzTorusSource (L : ℝ) (hL : 0 < L)
    (ω : Bool) (J : SchwartzMap ReferenceDensityGreenPlane ℂ)
    (hJ : HasCompactSupport (𝓕 (J : ReferenceDensityGreenPlane → ℂ))) :
    ReferenceDensityTorusSource :=
  (referenceDensitySourceFourierSample_support_finite L hL J hJ).toFinset.image
    (fun p => ⟨ω, p, referenceDensitySourceFourierSample L J p⟩)

/-- Every retained transfer is nonzero for a source with Fourier
support away from the origin. -/
theorem referenceDensitySchwartzTorusSource_momentum_ne_zero (L : ℝ) (hL : 0 < L)
    (ω : Bool) (J : SchwartzMap ReferenceDensityGreenPlane ℂ)
    (hJ : HasCompactSupport (𝓕 (J : ReferenceDensityGreenPlane → ℂ)))
    (haway : (0 : ReferenceDensityGreenPlane) ∉ tsupport (𝓕 (J : ReferenceDensityGreenPlane → ℂ))) :
    ∀ u ∈ referenceDensitySchwartzTorusSource L hL ω J hJ, u.momentum ≠ 0 := by
  intro u hu
  unfold referenceDensitySchwartzTorusSource at hu
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
  have h := (referenceDensitySourceFourierSample_support_finite L hL J hJ).mem_toFinset.mp hp
  intro he
  change p = 0 at he
  subst p
  apply haway
  apply subset_tsupport
  change referenceDensitySourceFourierSample L J 0 ≠ 0 at h
  have hgrid : (WithLp.toLp 2 ![0 / L, 0 / L] : ReferenceDensityGreenPlane) = 0 := by
    ext i
    fin_cases i <;> simp
  change (𝓕 (J : ReferenceDensityGreenPlane → ℂ)) 0 ≠ 0
  simpa only [referenceDensitySourceFourierSample, Prod.fst_zero, Prod.snd_zero,
    Int.cast_zero, hgrid] using h

/-- Fourier coefficients of a source with an independently tested field
of each chirality. The chiral labels distinguish the two summands. -/
@[expose] noncomputable def referenceDensitySchwartzChiralSource (L : ℝ) (hL : 0 < L)
    (J : Bool → SchwartzMap ReferenceDensityGreenPlane ℂ)
    (hJ : ∀ ω, HasCompactSupport (𝓕 (J ω : ReferenceDensityGreenPlane → ℂ))) :
    ReferenceDensityTorusSource :=
  referenceDensitySchwartzTorusSource L hL false (J false) (hJ false) ∪
    referenceDensitySchwartzTorusSource L hL true (J true) (hJ true)

/-- A source with both chiral components supported away from zero
also excludes the zero-transfer term. -/
theorem referenceDensitySchwartzChiralSource_momentum_ne_zero (L : ℝ) (hL : 0 < L)
    (J : Bool → SchwartzMap ReferenceDensityGreenPlane ℂ)
    (hJ : ∀ ω, HasCompactSupport (𝓕 (J ω : ReferenceDensityGreenPlane → ℂ)))
    (haway : ∀ ω, (0 : ReferenceDensityGreenPlane) ∉
      tsupport (𝓕 (J ω : ReferenceDensityGreenPlane → ℂ))) :
    ∀ u ∈ referenceDensitySchwartzChiralSource L hL J hJ, u.momentum ≠ 0 := by
  intro u hu
  unfold referenceDensitySchwartzChiralSource at hu
  rcases Finset.mem_union.mp hu with hu | hu
  · exact referenceDensitySchwartzTorusSource_momentum_ne_zero L hL false (J false) (hJ false)
      (haway false) u hu
  · exact referenceDensitySchwartzTorusSource_momentum_ne_zero L hL true (J true) (hJ true)
      (haway true) u hu

end TiltedIsing.Impl.RG
