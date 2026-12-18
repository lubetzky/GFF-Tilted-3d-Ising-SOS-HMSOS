-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneRowChartMember
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneRowChartChoice
import Mathlib.Tactic

/-! # The conditions of the member theorem from the data of the exponent selector

`uvPlane_member_conditions`: for `s` below a cap depending on `p, η, ρ, Cg, extBound` only, every 
member with `externalMass ≤ extBound` and the exponent lower bounds `rate √s ≤ externalExponent, rowExponent`
of `generalFamilyVacuumPacketOneMemberWithExponents_of_externalInputs` admits a radius `t` for which the
hypotheses `hrad`, `hext`, `hrowexp`, `hr`, `hgR` of `uvPlaneRows_chartMass_le_rate_on_member` hold, when
`κ √2 + c ≤ rate`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

/-- The five conditions on the radius and the exponents of `uvPlaneRows_chartMass_le_rate_on_member`. -/
theorem uvPlane_member_conditions {p η ρ κ c Cg rate extBound : ℝ} (hη : 0 < η) (hηp : η < p / 8)
    (hρ : 0 < ρ) (hCg : 0 ≤ Cg) (hκc : κ * Real.sqrt 2 + c ≤ rate) :
    ∃ s₀ : ℝ, 0 < s₀ ∧
    ∀ {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ s₀ → P.C.externalMass ≤ extBound →
      rate * Real.sqrt s.val ≤ P.C.externalExponent → rate * Real.sqrt s.val ≤ P.C.rowExponent →
      ∃ t : ℝ, 0 < t ∧
        η + 2 * (((2 * t * max 1 P.C.externalMass) * 2) * Real.exp 1) ≤ p / 8 ∧
        (κ * Real.sqrt 2 + c) * Real.sqrt s.val ≤ P.C.externalExponent ∧
        (κ * Real.sqrt 2 + c) * Real.sqrt s.val ≤ P.C.rowExponent ∧
        8 * (ρ * Real.sqrt s.val / t) < 1 ∧ 2048 * Cg * s.val ≤ t ^ 2 := by
  obtain ⟨s₀, hs₀, h⟩ := uvPlane_radius_choice (p := p) (Mb := extBound) hη hηp hρ hCg
  refine ⟨s₀, hs₀, fun {W support s b} P hs hMx hext hrow => ?_⟩
  obtain ⟨t, ht, hrad, hr, hg⟩ := h s.val P.C.externalMass s.property hs hMx
  have hsq : 0 ≤ Real.sqrt s.val := Real.sqrt_nonneg _
  exact ⟨t, ht, hrad,
    le_trans (mul_le_mul_of_nonneg_right hκc hsq) hext,
    le_trans (mul_le_mul_of_nonneg_right hκc hsq) hrow, hr, hg⟩

/-- The window hypothesis `hV` of `uvPlaneRows_chartMass_le_rate_of_window` from the hypothesis `hd` of the
exit bridge `physicalT3_uvPlaneExit_eq_maskedRow_sub_row`. -/
theorem uvPlane_hV_of_hd (sites : ℕ ≃ HexCoord) (d : ℕ) (V : Finset Pt)
    (hd : ∀ v : V, sites.symm (-v.val) < d) :
    ∀ t ∈ V, ∃ q : Fin d, firstTreeWindowSite sites d q = -t := by
  intro t ht
  refine ⟨⟨sites.symm (-t), hd ⟨t, ht⟩⟩, ?_⟩
  simp [firstTreeWindowSite]

end TiltedIsing.Impl.RG.Packet3
