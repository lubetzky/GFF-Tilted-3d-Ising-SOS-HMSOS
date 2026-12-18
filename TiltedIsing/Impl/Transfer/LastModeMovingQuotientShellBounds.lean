-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingPhysicalShellBudget
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFShell
import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSamplingGeometry
import Mathlib.Tactic

/-! # Common Gram and line bounds for the actual Fourier quotient -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped InnerProductSpace

/-- The momentum chart of any outer shell fits inside the enlarged
sampling plateau. This supplies the no-wrap radius in the comparison
of the physical shell with its planar Fourier interpolation
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_outerShell_chartRadius_lt_pi (D : AdaptedInfraredCutoffData) (j : ℕ) :
    ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) < Real.pi := by
  have hp := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j).2
  refine lt_of_le_of_lt ?_ hp
  unfold jetEnlargedSamplingRadius
  have h := mul_le_mul_of_nonneg_right (le_max_right 1 ‖jetAdaptedMomentumInverse D‖)
    (show 0 ≤ 2 * infraredScale D.shell j from
      mul_nonneg (by norm_num) (div_pos D.shell.dStar.property (by positivity)).le)
  linarith only [h]

set_option backward.isDefEq.respectTransparency false in
/-- Choose one Gram normalization for the actual shifted Fourier grids,
using the shape bound, the stopping lower bound and a common planar
shell estimate. Its quotient line budget then has the same constant
in every shell, including the bare annulus (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_quotientShellBounds_of_planarShellBounds
    (H cstar Imax c₁ cΓ : ℝ)
    (hH : 0 < H) (hcstar : 0 < cstar) (hI : 1 ≤ Imax) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    ∃ cGram : ℝ, 0 < cGram ∧ cΓ ≤ cGram ∧
    cGram = lastMode_physicalShellGramCost H Imax cstar c₁ cΓ ∧
    ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
    let Γ := torusFirstStepModePeriodLattice T
    let Q := HexCoord ⧸ Γ
    let E := PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℂ (AddChar Q ℂ))
    ∀ (τ : Fin 2 → AddChar HexCoord ℂ), (∀ w x, ‖τ w x‖ = 1) →
    ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Imax →
    ∀ (j : ℕ) (κ : ℝ) (g : Fin 2 → ℝ × ℝ → ℂ),
      SourceRGShellBounds D j κ c₁ cΓ g →
    let s := infraredScale D.shell j
    cstar ≤ (T.scale : ℝ) * s →
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l m, (∑' x : Q, ‖J (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ (c₁ / cGram) / s ^ 2) ∧
    ∃ L W : JetLeg × Q → E,
      (∀ l m, J l m = ⟪L l, W m⟫_ℂ) ∧ (∀ l, ‖L l‖ ≤ 1) ∧ (∀ m, ‖W m‖ ≤ 1) := by
  obtain ⟨cGram, Λ, hGram, hcost, _, heq, hΛ, hgrid⟩ :=
    lastMode_physicalShellBudget_of_reservedBounds H Imax cstar c₁ cΓ hH hI hcstar hc₁ hcΓ
  refine ⟨cGram, hGram, hcost, heq, ?_⟩
  intro T hshape Γ Q E τ hτ D hD j κ g hg s hstop J
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hm : jetWickAdaptedRadius D j < Real.pi := by
    refine lt_of_le_of_lt ?_ (lastMode_outerShell_chartRadius_lt_pi D j)
    unfold jetWickAdaptedRadius
    exact mul_le_mul_of_nonneg_left (by linarith only [hs]) (norm_nonneg _)
  obtain ⟨_, hline, hgram⟩ := hgrid T hshape D hD j κ 0 le_rfl g hm
    (by simpa only [add_zero] using hg) τ hτ hstop
  rw [hΛ] at hline
  exact ⟨hline, hgram⟩

end TiltedIsing.Impl.Transfer
