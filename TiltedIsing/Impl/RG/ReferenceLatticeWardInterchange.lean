-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardParity
public import TiltedIsing.Impl.RG.ReferenceLatticeWardZeroTannery
import Mathlib.Tactic

/-! # Interchanging the ultraviolet and coupling limits -/

public section

open Classical Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

/-- Once a finite-cutoff geometric majorant and reciprocal-series convergence
are available at a particular shape and area, the interacting zero-transfer
limit has the common compact-shape bound. The finite-cutoff majorant may depend
on the shape and area, provided it is summable at the given coupling. -/
theorem referenceLatticeWardZeroTransfer_gaussian_uniform_of_interchange
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ S ∈ K, ∀ (hS : S.det ≠ 0)
      (V : ℝ), 1 ≤ V → ∀ (hB : (Real.sqrt V • S).det ≠ 0) (ω : Bool),
      c * |P.bareQuartic| < 1 →
      (∃ A d : ℝ, 0 ≤ A ∧ 0 ≤ d ∧ d * |P.bareQuartic| < 1 ∧
        ∀ᶠ N : ℕ in atTop, ∀ r,
          ‖referenceLatticeWardZeroTransferCoefficient P χ (Real.sqrt V • S) hB N ω r‖ ≤
            A * d ^ r) →
      (∀ᶠ N : ℕ in atTop, PowerSeriesEval.AbsConv
        (referenceLatticeCarrierWardTwoSourceSeries P
          (referenceLatticeDatum χ (Real.sqrt V • S) hB N)
          (referenceLatticeVolume (Real.sqrt V • S))
          (referenceLatticeVolume_pos (Real.sqrt V • S) hB).ne'
          (fun p => P.adaptedPotentialFourier
            (referenceLatticePeriodicMomentum (Real.sqrt V • S) p))
          (referenceLatticeZeroTransferSources ω) ∅)⁻¹ (P.bareQuartic : ℂ)) →
      ∃ z : ℂ, Tendsto (fun N : ℕ =>
        let D := referenceLatticeDatum χ (Real.sqrt V • S) hB N
        let W := referenceLatticeGMT20WardInsertion P χ (Real.sqrt V • S) hB N
        let X := referenceLatticeCarrierSourceInsertion D (referenceLatticeZeroTransferSources ω 0)
        let Y := referenceLatticeCarrierSourceInsertion D (referenceLatticeZeroTransferSources ω 1)
        D.volume * (W (X * Y) / W 1 - W X * W Y / (W 1) ^ 2)) atTop (𝓝 z) ∧
        ‖z‖ ≤ |P.bareQuartic| * (C * c / (1 - c * |P.bareQuartic|)) := by
  obtain ⟨C, c, hC, hc, h⟩ :=
    referenceLatticeWardZeroSeries_gaussian_area_uniform_linear P hP χ K hK hdet hvol
  refine ⟨C, c, hC, hc, ?_⟩
  intro S hSK hS V hV hB ω hsmall hmajor hInv
  obtain ⟨b, hlim, hsum⟩ := h S hSK hS V hV hB
  obtain ⟨A, d, hA, hd, hdsmall, hbound⟩ := hmajor
  have hnorm : ‖(P.bareQuartic : ℂ)‖ = |P.bareQuartic| := by simp
  refine ⟨∑' r, b ω r * (P.bareQuartic : ℂ) ^ r, ?_, ?_⟩
  · exact referenceLatticeWardZeroTransfer_tendsto_of_geometric_bound P χ _ hB ω
      (b ω) A d hA hd hdsmall (hlim ω) hbound hInv
  · simpa only [hnorm] using (hsum ω (P.bareQuartic : ℂ) (by simpa only [hnorm] using hsmall)).2

/-- A uniformly bounded family of zero-transfer limits gives a vanishing
volume-normalized contribution along any sequence of diverging areas. -/
theorem referenceLattice_bounded_zeroTransfer_div_volume_tendsto_zero
    (z : ℕ → ℂ) (V : ℕ → ℝ) (C : ℝ)
    (hz : ∀ n, ‖z n‖ ≤ C) (hV : Tendsto V atTop atTop) :
    Tendsto (fun n => z n / (V n : ℂ)) atTop (𝓝 0) := by
  have hbound : Tendsto (fun n => C / V n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hV).const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) _ hbound
  filter_upwards [hV.eventually_gt_atTop 0] with n hn
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]
  exact div_le_div_of_nonneg_right (hz n) hn.le

end TiltedIsing.Impl.RG
