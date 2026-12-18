-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardRestoredReadout
public import Mathlib.Analysis.Calculus.Deriv.Basic
import TiltedIsing.Impl.Reference.C3QuarticRestartDegree
import all TiltedIsing.Impl.Reference.C3QuarticRestartDerivative
import TiltedIsing.Impl.Reference.C3WardUVOrdinarySeries
import all Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-! # Linear coupling coefficient of the selected ordinary UV restart -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private theorem restartCoord_hasDerivAt_of_scaledSeries
    {Q : ℂ → ℂ} {b : ℕ → ℂ} {g₀ : ℂ} (h₀ : 0 < ‖g₀‖) (hb : Summable b)
    (hQ : ∀ g, ‖g‖ ≤ ‖g₀‖ → HasSum (fun r => (g/g₀)^(r+1) * b r) (Q g)) :
    HasDerivAt Q (b 0 / g₀) 0 := by
  let d := g₀ - b 0
  let a := d / g₀
  let B (r : ℕ) := b r + if r = 0 then d else 0
  have hne := norm_pos_iff.mp h₀
  have hB₀ : B 0 = g₀ := by simp [B, d]
  have hB : Summable B := hb.add (hasSum_ite_eq (0 : ℕ) d).summable
  have hsum (g : ℂ) (hg : ‖g‖ ≤ ‖g₀‖) :
      HasSum (fun r => (g/g₀)^(r+1) * B r) (Q g + g*a) := by
    apply ((hQ g hg).add (hasSum_ite_eq (0 : ℕ) (g*a))).congr_fun
    intro r
    by_cases hr : r = 0
    · subst r
      simp only [B, ite_true, zero_add, pow_one, a]
      ring
    · simp [B, hr]
  have h := firstQuartic_hasDerivAt_of_scaledSeries h₀ hB₀ hB hsum
  have hlin : HasDerivAt (fun g => g*a) a 0 := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id (0 : ℂ)).mul_const a
  have hcoeff : 1 - a = b 0 / g₀ := by dsimp only [a,d]; field_simp; ring
  rw [← hcoeff]
  refine (h.sub hlin).congr_of_eventuallyEq (Eventually.of_forall fun g => ?_)
  exact (add_sub_cancel_right (Q g) (g*a)).symm

/-- Each coordinate with at least two retained fields in the actual
UV restart has a first derivative. Above degree four that derivative
is zero, by the exact cutoff bound on the one-vertex coefficient. -/
theorem packet7C3WardUVRestart_coord_hasDerivAt
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L)
    (hSide : 1 ≤ (packet7InitialRadius G / 2)*L)
    (u : Finset (Fin (4*irDim (packet7InitialRadius G) L))) (hu : 2 ≤ u.card) :
    ∃ a : ℂ, HasDerivAt (fun g => (basis _).coord u
      (gmt20NativeUVRestart (packet7C3Parameters G) packet7C3UVProfile
        (packet7InitialRadius G) packet7Gaussian g L)) a 0 ∧ (4 < u.card → a = 0) := by
  let P := packet7C3Parameters G
  let Δ : ℂ := P.discriminant
  let Q (g : ℂ) := (basis _).coord u
    (gmt20NativeUVRestart P packet7C3UVProfile (packet7InitialRadius G) packet7Gaussian g L)
  obtain ⟨γ,hγ,H⟩ := packet7C3WardUVRestart_coord_hasSum_orders G
  let g₀ : ℂ := Δ * ((γ/2 : ℝ) : ℂ)
  have hd : Δ ≠ 0 := Complex.ofReal_ne_zero.mpr P.discriminant_pos.ne'
  have hg₀ : 0 < ‖g₀‖ := norm_pos_iff.mpr
    (mul_ne_zero hd (Complex.ofReal_ne_zero.mpr (half_pos hγ).ne'))
  have hSmall : ‖g₀ / Δ‖ < γ := by
    rw [show g₀ / Δ = ((γ/2 : ℝ) : ℂ) by dsimp only [g₀]; rw [mul_comm, mul_div_cancel_right₀ _ hd]]
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hγ)] using half_lt_self hγ
  obtain ⟨b₀,hb₀,hSum₀⟩ := H L hL hSide g₀ hSmall u hu
  have hsum (g : ℂ) (hg : ‖g‖ ≤ ‖g₀‖) : HasSum (fun r => (g/g₀)^(r+1) * b₀ r) (Q g) := by
    have hSmall' : ‖g / Δ‖ < γ := by
      rw [norm_div] at hSmall ⊢
      exact (div_le_div_of_nonneg_right hg (norm_nonneg _)).trans_lt hSmall
    obtain ⟨b,hb,hSum⟩ := H L hL hSide g hSmall' u hu
    refine hSum.congr_fun fun r => ?_
    symm
    refine tendsto_nhds_unique (hb r) (((hb₀ r).const_mul _).congr fun N => ?_)
    have h := firstQuartic_ordinaryOrder_smul G g₀ (g/g₀) L N (r+1) u
    rw [div_mul_cancel₀ _ (norm_pos_iff.mp hg₀)] at h
    exact h.symm
  refine ⟨b₀ 0 / g₀, restartCoord_hasDerivAt_of_scaledSeries hg₀ hSum₀.summable hsum, ?_⟩
  intro hu'
  have hz := packet7C3WardUVOrdinaryOrder_tendsto_zero_of_degree_gt G g₀ L hL hSide 0 u (by simpa using hu')
  rw [tendsto_nhds_unique (hb₀ 0) hz, zero_div]

end TiltedIsing.Impl.Reference
