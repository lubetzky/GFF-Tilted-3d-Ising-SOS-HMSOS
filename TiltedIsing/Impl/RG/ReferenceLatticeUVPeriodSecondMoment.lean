-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVSecondMoment
public import TiltedIsing.Impl.RG.ReferenceLatticeUVWeightedUnfolding
public import TiltedIsing.Impl.RG.ReferenceLatticeUVSmoothedPair
import TiltedIsing.Impl.RG.ReferenceLatticeUVAllScale

/-! # Periodized second-moment estimates -/

public section
namespace TiltedIsing.Impl.RG
open MeasureTheory
open scoped ENNReal

/-- A cell weight dominated by the squared distance to every period image
transfers the planar second moment to a periodized shell. -/
theorem referenceLatticeTorusShell_secondMoment_weighted_bound
    (χ : ReferenceLatticeProfile) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : Matrix (Fin 2) (Fin 2) ℝ, ∀ hB : B.det ≠ 0,
      ∀ h : ℤ, ∀ ω : Bool, ∀ v : ℝ × ℝ → ℝ≥0∞,
      (∀ x n, v x ≤ ENNReal.ofReal ‖-x + referenceLatticePeriodHom B n‖ ^ 2) →
      (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
        v x * ‖referenceLatticeTorusShellImageKernel χ B h ω x‖ₑ) ≤
        ENNReal.ofReal (C * (2 : ℝ)^(-3*h)) := by
  obtain ⟨C, hC, hmoment⟩ := referenceLatticePlanarShell_secondMoment_bound χ
  refine ⟨C, hC, ?_⟩
  intro B hB h ω v hv
  let F := shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ h ω)
  have hw : Measurable (fun x : ℝ × ℝ => ENNReal.ofReal ‖x‖ ^ 2) := by fun_prop
  have hb := referenceLatticeTorusShellImageKernel_weighted_lintegral_le χ B hB h ω
    (fun x => ENNReal.ofReal ‖x‖ ^ 2) hw v hv
  have hi := (hmoment h ω).1
  have heq : (∫⁻ x : ℝ × ℝ, ENNReal.ofReal ‖x‖ ^ 2 * ‖F x‖ₑ) =
      ENNReal.ofReal (∫ x, ‖x‖^2 * ‖F x‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun x => by positivity))]
    congr 1
    funext x
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow, ← ofReal_norm]
    exact norm_nonneg _
  rw [heq] at hb
  exact hb.trans (ENNReal.ofReal_le_ofReal (hmoment h ω).2)

/-- A periodized shell pair has the same weighted second-moment scaling,
uniformly over a compact family of nonsingular shapes. -/
theorem referenceLatticeTorusShellPair_secondMoment_weighted_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ hB : (t • B).det ≠ 0, ∀ N : ℕ, ∀ h j : ℤ, j ≤ N → ∀ ω ν : Bool,
      ∀ v : ℝ × ℝ → ℝ≥0∞,
      (∀ x n, v x ≤ ENNReal.ofReal ‖-x + referenceLatticePeriodHom (t • B) n‖ ^ 2) →
      (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
        v x * ‖referenceLatticeTorusShellPair χ (t • B) h j ω ν
          (QuotientAddGroup.mk x)‖ₑ) ≤
        ENNReal.ofReal (C * (2 : ℝ)^j * (2 : ℝ)^(-3*h)) := by
  obtain ⟨C₁, hC₁, hm⟩ := referenceLatticeTorusShell_secondMoment_weighted_bound χ
  obtain ⟨C₂, hC₂, hp⟩ := referenceLattice_shell_compact_all_scale_position_bound χ K hK hdet
  refine ⟨C₁ * C₂, by positivity, ?_⟩
  intro B hBK t ht hB N h j hj ω ν v hv
  have H := hm (t • B) hB h ω v hv
  have hp' (x : ℝ × ℝ) :
      ‖referenceLatticeTorusShellImageKernel χ (t • B) j ν x‖ₑ ≤
        ENNReal.ofReal (C₂ * (2 : ℝ)^j) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hp B hBK t ht hB N j hj ν x)
  calc
    _ ≤ (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
        (v x * ‖referenceLatticeTorusShellImageKernel χ (t • B) h ω x‖ₑ) *
          ENNReal.ofReal (C₂ * (2 : ℝ)^j)) := by
      apply lintegral_mono
      intro x
      change v x * ‖referenceLatticeTorusShellImageKernel χ (t • B) h ω x *
        referenceLatticeTorusShellImageKernel χ (t • B) j ν x‖ₑ ≤ _
      rw [enorm_mul, ← mul_assoc]
      dsimp only
      gcongr
      exact hp' x
    _ = (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
        v x * ‖referenceLatticeTorusShellImageKernel χ (t • B) h ω x‖ₑ) *
          ENNReal.ofReal (C₂ * (2 : ℝ)^j) := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C₁ * (2 : ℝ)^(-3*h)) *
          ENNReal.ofReal (C₂ * (2 : ℝ)^j) := by
      gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ C₁ * (2 : ℝ)^(-3*h))]
      congr 1
      ring

end TiltedIsing.Impl.RG
