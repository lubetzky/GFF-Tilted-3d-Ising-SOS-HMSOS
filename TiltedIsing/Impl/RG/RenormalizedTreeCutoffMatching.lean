-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeCutoffConvolution
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Infrared matching and exact cross-flavor exclusion after projection

§5.4.1 [`sec:infrared-scales`]. The cutoff radius is compared with the TORUS separation
of the Fermi points. A Euclidean separation alone would miss reciprocal
lattice aliases. The matching scale is fixed before the infrared scale.
-/

public section
open Classical Filter MeasureTheory
open scoped BigOperators Topology
namespace TiltedIsing.Impl.RG

/-- The dyadic scales decrease to zero with their fixed initial scale. -/
theorem renormalizedInfraredScale_tendsto_zero (D : InfraredShellData) :
    Tendsto (infraredScale D) atTop (𝓝 0) := by
  exact tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))

/-- The same chosen cutoff fixes every field at a later infrared scale. -/
theorem RenormalizedScaleField.externalCutoff_spectrum_of_scale_le
    {D : InfraredShellData} {j l : ℕ} (φ : RenormalizedScaleField D l)
    (hs : infraredScale D l ≤ infraredScale D j) (q : ℝ × ℝ) :
    renormalizedExternalCutoff D j q * φ.spectrum q = φ.spectrum q := by
  by_cases hz : φ.spectrum q = 0
  · simp [hz]
  · rw [renormalizedExternalCutoff_one D j q
      ((momentumProductNorm_le q).trans ((φ.support hz).le.trans (by linarith))), one_mul]

/-- All scale comparisons use the same fixed initial cutoff data. -/
theorem renormalizedInfraredScale_antitone (D : InfraredShellData) :
    Antitone (infraredScale D) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [infraredScale_succ]
  have hs : 0 < infraredScale D j := div_pos D.dStar.property (by positivity)
  linarith

/-- Every field at any later infrared index is fixed by the coarser
external cutoff, not only fields at the same index. -/
theorem RenormalizedScaleField.externalCutoff_spectrum_of_le
    {D : InfraredShellData} {j l : ℕ} (φ : RenormalizedScaleField D l)
    (hjl : j ≤ l) (q : ℝ × ℝ) :
    renormalizedExternalCutoff D j q * φ.spectrum q = φ.spectrum q :=
  φ.externalCutoff_spectrum_of_scale_le (renormalizedInfraredScale_antitone D hjl) q

/-- Any strictly later cutoff removes every intervening coarser one. -/
theorem renormalizedExternalCutoff_nested_of_lt (D : InfraredShellData) {j l : ℕ}
    (hjl : j < l) (q : ℝ × ℝ) :
    renormalizedExternalCutoff D l q * renormalizedExternalCutoff D j q =
      renormalizedExternalCutoff D l q := by
  by_cases hz : renormalizedExternalCutoff D l q = 0
  · simp [hz]
  have hb := renormalizedExternalCutoff_support D l hz
  simp only [Metric.mem_closedBall, dist_zero_right] at hb
  have hs := renormalizedInfraredScale_antitone D (Nat.succ_le_iff.mpr hjl)
  rw [infraredScale_succ] at hs
  rw [renormalizedExternalCutoff_one D j q (by linarith), mul_one]

/-- The actual radial profile vanishes at the Euclidean support boundary. -/
theorem renormalizedExternalCutoff_zero (D : InfraredShellData) (j : ℕ)
    (q : ℝ × ℝ) (hq : 4 * infraredScale D j ≤ momentumNorm q) :
    renormalizedExternalCutoff D j q = 0 := by
  have hd : 0 < 2 * infraredScale D j := by
    have : 0 < infraredScale D j := div_pos D.dStar.property (by positivity)
    positivity
  have he : (2 * infraredScale D j)⁻¹ • q =
      (q.1 / (2 * infraredScale D j), q.2 / (2 * infraredScale D j)) := by
    ext <;> simp [div_eq_mul_inv, mul_comm]
  have hn : 2 ≤ momentumNorm ((2 * infraredScale D j)⁻¹ • q) := by
    rw [he, momentumNorm_div q _ hd]
    exact (le_div_iff₀ hd).mpr (by linarith)
  simp only [renormalizedExternalCutoff, infraredExternalCutoffProfile_zero _ hn,
    Complex.ofReal_zero]

/-- Every nonzero projected leg is in its Euclidean infrared ball. -/
theorem renormalizedExternalCutoff_euclidean_support (D : InfraredShellData) (j : ℕ)
    (q : ℝ × ℝ) (hq : renormalizedExternalCutoff D j q ≠ 0) :
    momentumNorm q < 4 * infraredScale D j := by
  by_contra hn
  exact hq (renormalizedExternalCutoff_zero D j q (le_of_not_gt hn))

/-- The matching index is chosen once. Every subsequent infrared scale
fits in the physical Fermi neighborhoods and in the uniform L¹ regime. -/
theorem renormalizedExternalCutoff_matching (D : InfraredShellData)
    (W : RenormalizedQuasiparticleInteraction) :
    ∃ jStar : ℕ, ∀ j ≥ jStar,
      4 * infraredScale D j ≤ W.radius ∧ 2 * infraredScale D j ≤ 1 := by
  have ht := renormalizedInfraredScale_tendsto_zero D
  have hr : 0 < min (W.radius / 4) (1 / 2) :=
    lt_min (div_pos W.radius_pos (by norm_num)) (by norm_num)
  have he := (tendsto_order.1 ht).2 _ hr
  obtain ⟨jStar,hj⟩ := eventually_atTop.1 he
  refine ⟨jStar, fun j hjj => ?_⟩
  have hh := hj j hjj
  have h₁ := hh.trans_le (min_le_left _ _)
  have h₂ := hh.trans_le (min_le_right _ _)
  constructor <;> linarith

/-- Projection annihilates the entire conserving cross-flavor quadratic
symbol, for every raw coefficient. Unlike restriction to the low carrier,
q here is unrestricted before the external multipliers are applied. -/
theorem renormalizedProjectExternalSymbol_crossFlavor_zero_of_conservation
    (D : InfraredShellData) (j : ℕ) (W : RenormalizedQuasiparticleInteraction)
    (hsize : 4 * infraredScale D j ≤ W.radius)
    (α : Fin 2 → Fin 4) (hb : InfraredBalancedLabels α)
    (hne : infraredLabelFlavor (α 0) ≠ infraredLabelFlavor (α 1))
    (K : (Fin 2 → ℝ × ℝ) → ℂ) (q : Fin 2 → ℝ × ℝ)
    (hc : InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta W.fermiPoint α q i)) :
    renormalizedProjectExternalSymbol D j K q = 0 := by
  by_cases hz : renormalizedExternalLegMultiplier D j 2 q = 0
  · simp [renormalizedProjectExternalSymbol, hz]
  have hleg : ∀ i, renormalizedExternalCutoff D j (q i) ≠ 0 := by
    intro i
    exact (Finset.prod_ne_zero_iff.mp hz) i (Finset.mem_univ i)
  let qp : RenormalizedPhysicalMomenta W α :=
    { quasi := q
      low := fun i => (renormalizedExternalCutoff_euclidean_support D j (q i) (hleg i)).le.trans hsize
      conservation := hc }
  exact False.elim (hne (qp.quadratic_sameFlavor hb))

/-- Exact zero survives Fourier reconstruction with any conserving
measure. This is a zero integrand, before absolute values or norms. -/
theorem renormalizedProjectExternalSymbol_crossFlavor_integral_zero
    (D : InfraredShellData) (j : ℕ) (W : RenormalizedQuasiparticleInteraction)
    (hsize : 4 * infraredScale D j ≤ W.radius)
    (α : Fin 2 → Fin 4) (hb : InfraredBalancedLabels α)
    (hne : infraredLabelFlavor (α 0) ≠ infraredLabelFlavor (α 1))
    (K F : (Fin 2 → ℝ × ℝ) → ℂ)
    (μ : Measure (Fin 2 → ℝ × ℝ))
    (hμ : ∀ᵐ q ∂μ, InfraredReciprocalMomentum
      (∑ i, infraredPhysicalMomenta W.fermiPoint α q i)) :
    (∫ q, renormalizedProjectExternalSymbol D j K q * F q ∂μ) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [hμ] with q hq
  rw [renormalizedProjectExternalSymbol_crossFlavor_zero_of_conservation
    D j W hsize α hb hne K q hq, zero_mul]
  rfl

end TiltedIsing.Impl.RG
