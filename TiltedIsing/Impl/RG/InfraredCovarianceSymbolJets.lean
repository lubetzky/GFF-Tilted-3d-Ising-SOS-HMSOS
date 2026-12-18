-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceJetProduct
import Mathlib.Tactic

/-! # Uniform coordinate jets of the rescaled nonlinear shell symbol -/

public section
open scoped ContDiff Topology
open Filter
namespace TiltedIsing.Impl.RG

/-- Complexification preserves Gevrey-2 bounds of real functions. -/
theorem isGevreyTwo_ofReal {f : ℝ × ℝ → ℝ} (hf : IsGevreyTwo f) :
    IsGevreyTwo (fun q => (f q : ℂ)) := by
  obtain ⟨hsm, C, R, hC, hR, hb⟩ := hf
  refine ⟨Complex.ofRealCLM.contDiff.comp hsm, C, R, hC, hR, ?_⟩
  intro n q
  have hcomp := Complex.ofRealCLM.iteratedFDeriv_comp_left (x := q)
    (hsm.contDiffAt.of_le (by simp : (n : ℕ∞ω) ≤ ∞)) le_rfl
  change ‖iteratedFDeriv ℝ n (Complex.ofRealCLM ∘ f) q‖ ≤ _
  rw [hcomp]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (by simpa [Complex.ofRealCLM_norm] using hb n q)

/-- The common rescaled cutoff is independent of the scale. -/
theorem rescaledInfraredShellCutoff_eq_zeroScale (D : InfraredShellData) (j : ℕ) :
    rescaledInfraredShellCutoff D j = rescaledInfraredShellCutoff D 0 := by
  funext q
  exact (infraredShellCutoff_scale_eq D j q).trans (infraredShellCutoff_scale_eq D 0 q).symm

/-- The normalized formula is an identity on the entire carrier, including
zeros of the denominator, using the usual field inverse convention. -/
theorem rescaledShellMultiplier_eq_normalized (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) : rescaledShellMultiplier D j flavor = fun q =>
      (rescaledInfraredShellCutoff D j q : ℂ) *
        (normalizedRescaledLocalDispersion D j flavor q)⁻¹ := by
  funext q
  simp only [rescaledShellMultiplier, shellMultiplier, rescaledInfraredShellCutoff,
    normalizedRescaledLocalDispersion]
  have hs : (infraredScale D j : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by simp [infraredScale, D.dStar.property]))
  rw [inv_div]
  by_cases hd : localDispersion D flavor (infraredScale D j * q.1, infraredScale D j * q.2) = 0
  · simp [hd]
  · simp [hd, div_eq_mul_inv]
    ring

/-- Uniform factorial-square coordinate bounds for the actual rescaled
nonlinear shell multiplier on all of momentum space. -/
theorem rescaledShellMultiplier_uniform_coordinate_jets (D : InfraredShellData) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ j flavor q a b,
      ‖shellMultiPartial (rescaledShellMultiplier D j flavor) (a, b) q‖ ≤
        C * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨hcut, A, B, hA, hB, hcutbound⟩ := isGevreyTwo_ofReal
    (rescaledInfraredShellCutoff_isGevreyTwo D 0)
  obtain ⟨C, R, hC, hR, hinv⟩ := normalizedRescaledLocalDispersion_inverse_uniform_jets D
  obtain ⟨δ, hδ, hlower⟩ := normalizedRescaledLocalDispersion_uniform_lower D
  let S := max B R
  have hS : 0 < S := hB.trans_le (le_max_left _ _)
  refine ⟨A * C, 2 * S, mul_pos hA hC, by positivity, ?_⟩
  intro j flavor q a b
  by_cases hq : 1 / 2 ≤ momentumNorm q ∧ momentumNorm q ≤ 2
  · let f := normalizedRescaledLocalDispersion D j flavor
    let U := {x | f x ≠ 0}
    have hf : ContDiff ℝ ∞ f := normalizedRescaledLocalDispersion_contDiff D j flavor
    have hU : IsOpen U := isOpen_ne_fun hf.continuous continuous_const
    have hmem : q ∈ U := norm_pos_iff.mp (hδ.trans_le (hlower j flavor q hq.1 hq.2))
    have hcutj : (fun y => (rescaledInfraredShellCutoff D j y : ℂ)) =
        (fun y => (rescaledInfraredShellCutoff D 0 y : ℂ)) := by
      rw [rescaledInfraredShellCutoff_eq_zeroScale]
    rw [rescaledShellMultiplier_eq_normalized]
    apply shellMultiPartial_mul_gevreyTwo_bound hU
      (hcutj ▸ hcut.contDiffOn) (hf.contDiffOn.inv (fun _ hx => hx))
      q hmem A C S hA.le hC.le hS.le
    · intro i j'
      rw [hcutj]
      exact (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hcut.contDiffOn q
        (Set.mem_univ q) i j').trans ((hcutbound (i + j') q).trans (by
          gcongr; exact le_max_left B R))
    · intro i j'
      exact (hinv j flavor q hq.1 hq.2 i j').trans (by
        gcongr; exact le_max_right B R)
  · have hclosed : IsClosed {x : ℝ × ℝ | 1 / 2 ≤ momentumNorm x ∧ momentumNorm x ≤ 2} := by
      have hc : Continuous momentumNorm := by
        unfold momentumNorm
        fun_prop
      exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
    have hz : rescaledShellMultiplier D j flavor =ᶠ[𝓝 q] (fun _ => (0 : ℂ)) := by
      filter_upwards [hclosed.isOpen_compl.mem_nhds hq] with y hy
      exact Classical.not_not.mp (fun hnz => hy
        (rescaledShellMultiplier_ne_zero_implies_common_annulus D j flavor y hnz))
    have hzero : shellMultiPartial (rescaledShellMultiplier D j flavor) (a, b) q = 0 := by
      simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1, 0) a
        (infraredDirectionalJet_congr (0, 1) b hz)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
    rw [hzero, norm_zero]
    positivity

end TiltedIsing.Impl.RG
