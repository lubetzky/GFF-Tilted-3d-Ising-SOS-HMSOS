-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVConvolution
import TiltedIsing.Impl.RG.ReferenceLatticeUVAllScale

/-! # Weighted shell pairs at every scale -/

public section
namespace TiltedIsing.Impl.RG
open MeasureTheory
open scoped ENNReal

/-- A weighted shell-pair mass bound at all scales, uniform on compact nonsingular shape families. -/
theorem referenceLatticeTorusShellPair_compact_all_scale_weighted_mass_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
      ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ hB : (t • B).det ≠ 0,
      ∀ h j : ℤ, 0 ≤ h → ∀ ω ν : Bool,
      (∫⁻ x, referenceLatticeQuotientWeight (t • B) κ x *
        ENNReal.ofReal (referenceLatticeTorusShellMagnitude χ (t • B) h ω x) *
        ENNReal.ofReal (referenceLatticeTorusShellMagnitude χ (t • B) j ν x)
        ∂referenceLatticePeriodQuotientMeasure (t • B) hB) ≤
        ENNReal.ofReal (C * (2 : ℝ)^j * (2 : ℝ)^(-h)) := by
  obtain ⟨κ, E, hκ, hE, hmass⟩ := referenceLatticeTorusShell_quotient_weighted_mass_bound χ
  obtain ⟨D, hD, hpoint⟩ :=
    referenceLattice_shell_compact_all_scale_position_bound χ K hK hdet
  refine ⟨κ, E*D, hκ, by positivity, ?_⟩
  intro B hBK t ht hB h j hh ω ν
  letI : IsClosed (referenceLatticePeriodSubgroup (t • B) : Set (ℝ × ℝ)) :=
    referenceLatticePeriodSubgroup_isClosed (t • B) hB
  have hgp (x) : ENNReal.ofReal (referenceLatticeTorusShellMagnitude χ (t • B) j ν x) ≤
      ENNReal.ofReal (D * (2 : ℝ)^j) := by
    apply ENNReal.ofReal_le_ofReal
    refine Quotient.inductionOn x ?_
    intro y
    rw [referenceLatticeTorusShellMagnitude_mk]
    exact hpoint B hBK t ht hB j.toNat j (Int.self_le_toNat j) ν y
  calc
    _ ≤ (∫⁻ x, referenceLatticeQuotientWeight (t • B) κ x *
        ENNReal.ofReal (referenceLatticeTorusShellMagnitude χ (t • B) h ω x)
        ∂referenceLatticePeriodQuotientMeasure (t • B) hB) *
        ENNReal.ofReal (D * (2 : ℝ)^j) := by
      rw [← lintegral_mul_const]
      · exact lintegral_mono fun x => mul_le_mul le_rfl (hgp x) (by positivity) (by positivity)
      · exact (referenceLatticeQuotientWeight_measurable (t • B) κ).mul
          (referenceLatticeTorusShellMagnitude_continuous χ (t • B) hB h ω).measurable.ennreal_ofReal
    _ ≤ ENNReal.ofReal (E * (2 : ℝ)^(-h)) * ENNReal.ofReal (D * (2 : ℝ)^j) :=
      mul_le_mul (hmass (t • B) hB h hh ω) le_rfl (by positivity) (by positivity)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- The weighted mass of a positive-scale squared shell is bounded uniformly
in the period and in compact nonsingular shape families. -/
theorem referenceLatticeTorusShellSquare_compact_all_scale_weighted_mass_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
      ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ hB : (t • B).det ≠ 0,
      ∀ h : ℤ, 0 ≤ h → ∀ ω : Bool,
      (∫⁻ x, referenceLatticeQuotientWeight (t • B) κ x *
        ENNReal.ofReal (referenceLatticeTorusShellMagnitude χ (t • B) h ω x) *
        ENNReal.ofReal (referenceLatticeTorusShellMagnitude χ (t • B) h ω x)
        ∂referenceLatticePeriodQuotientMeasure (t • B) hB) ≤ ENNReal.ofReal C := by
  obtain ⟨κ, C, hκ, hC, hb⟩ :=
    referenceLatticeTorusShellPair_compact_all_scale_weighted_mass_bound χ K hK hdet
  refine ⟨κ, C, hκ, hC, ?_⟩
  intro B hBK t ht hB h hh ω
  have hpow : (2 : ℝ)^h ≠ 0 := zpow_ne_zero _ (by norm_num)
  have H := hb B hBK t ht hB h h hh ω ω
  simpa [zpow_neg, hpow, mul_assoc] using H

end TiltedIsing.Impl.RG
