-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledTerminalBound
import all TiltedIsing.Impl.Transfer.LastModeMovingSampledTerminalVacuum
import all TiltedIsing.Impl.Transfer.WitnessEndpointConnectedShell
import TiltedIsing.Impl.Transfer.LastModeMovingTerminalConnected
import TiltedIsing.Impl.Transfer.LastModeMovingTerminalLog
import Mathlib.Tactic

/-! # Uniform scalar and connected action on the sampled terminal readout -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Common geometric and denominator bounds give a common scalar-log
bound and a common connected-action bound on the actual discarded modes
of the sampled terminal moment (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledTerminalScalar_and_action_of_commonBounds
    {H hi I c : ℝ} (hH : 0 < H) (hhi : 0 ≤ hi) (hI : 0 ≤ I) (hc : 0 < c) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖D.A.symm.toContinuousLinearMap‖ ≤ I →
    ∀ (Z : ℝ), 0 < Z →
    ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
      rgTorusShapeNorm T ≤ H →
      (T.scale : ℝ) * infraredScale D.shell (S.J + 1) ≤ hi →
      (∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
        (rgKasteleynModeShift T y) (rgFourierProjection (D.shell.p ν)) (S.mode ν)) →
      (∀ (ν : Fin 2) (q : ℝ × ℝ), q ≠ 0 → adaptedInfraredCutoff D (S.J + 1) q ≠ 0 →
        c * Z * momentumNorm q ≤ ‖(Z : ℂ) * linearDispersion D.shell ν q +
          (localDispersion D.shell ν q - linearDispersion D.shell ν q)‖) →
      ∀ (ω : Fin S.discarded → Fin 2),
      let q i := physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i))
      let g i :=
        let L := linearDispersion D.shell (ω i) (q i)
        let R := localDispersion D.shell (ω i) (q i) - L
        (Z : ℂ) * ((adaptedInfraredCutoff D (S.J + 1) (q i) : ℂ) / ((Z : ℂ) * L + R))
      let active := Finset.univ.filter (fun i => g i ≠ 0)
      let e : Fin active.card ↪ Fin S.discarded :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe active)).symm.toEmbedding.trans
          ⟨Subtype.val, Subtype.val_injective⟩
      ∀ Y : Algebra (active.card + 2), IsNilpotent Y → ‖Y‖ < η →
      let terminal := finiteVolumeShellMoment
        (Matrix.diagonal fun i => g (e i) / (T.scale : ℂ))
        (lastModeGridRestriction (Fin.castAdd 2 : Fin active.card → Fin (active.card + 2)))
        (lastModeGridRestriction (Fin.natAdd active.card : Fin 2 → Fin (active.card + 2)))
        (IsNilpotent.exp Y)
      let z := grassmannScalarPart 2 terminal
      ‖z - 1‖ < 1 / 2 ∧ Complex.exp (Complex.log z) = z ∧ ‖Complex.log z‖ ≤ C * ‖Y‖ ∧
        z ≠ 0 ∧ ‖finiteVolumeConnectedInteraction (z⁻¹ • terminal)‖ ≤ C * ‖Y‖ := by
  obtain ⟨Bcard, _, hcard⟩ := lastMode_terminalSupport_card_le_of_inverseBound hH hhi hI
  let B := 2 * H / (c * Real.pi)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let b := ⌈Bcard⌉₊
  obtain ⟨η, C, hη, hC, hlog⟩ := lastMode_terminalGaussian_log_of_boundedModes b B hB
  obtain ⟨ηconn, Cconn, hηconn, hCconn, hconn⟩ := lastMode_terminalSelectedConnected_le b B hB
  let P (m : ℕ) : Algebra (m + 2) →ₐ[ℂ] Algebra m :=
    ExteriorAlgebra.map (lastModeGridRestriction (Fin.castAdd 2 : Fin m → Fin (m + 2)))
  let L (m : ℕ) := (P m).toLinearMap.toContinuousLinearMap
  let K := 1 + ∑ j ∈ Finset.range (b + 1), ‖L j‖
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨min (η / K) ηconn, max (C * K) Cconn,
    lt_min (div_pos hη hK) hηconn, (mul_pos hC hK).trans_le (le_max_left _ _), ?_⟩
  intro D hInv Z hZ T y S hshape hstop hnear hden ω q g active e Y hn hY terminal z
  have hYvac := hY.trans_le (min_le_left _ _)
  have hYconn := hY.trans_le (min_le_right _ _)
  have hm : active.card ≤ b :=
    Nat.cast_le.mp ((hcard D hInv Z (S.J + 1) S hshape hstop ω).trans (Nat.le_ceil Bcard))
  let g' (i : Fin active.card) := g (e i) / (T.scale : ℂ)
  have hN : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hg (i : Fin active.card) : ‖g' i‖ ≤ B := by
    dsimp only [g']
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hN]
    exact lastMode_terminalCovariance_le_of_activeDenominator hH hc D Z hZ (S.J + 1)
      hden S hshape hnear (e i) (ω (e i))
  have hL : ‖L active.card‖ ≤ K := by
    have hsum := Finset.single_le_sum (f := fun j => ‖L j‖) (fun i _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    dsimp only [K]
    linarith only [hsum]
  have hread : ‖P active.card Y‖ ≤ K * ‖Y‖ :=
    ((L active.card).le_opNorm Y).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hread' : ‖P active.card Y‖ < η :=
    hread.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hK).mp hYvac)
  have hz : z = gaussianCovarianceFunctional (Matrix.diagonal g')
      (NormedSpace.exp (P active.card Y)) := by
    dsimp only [z, terminal]
    rw [shellScalar_eq_gaussian]
    change gaussianCovarianceFunctional _ (P active.card (IsNilpotent.exp Y)) = _
    rw [IsNilpotent.map_exp hn, endpoint_exp_eq_nilpotent_exp _ (hn.map (P active.card))]
  obtain ⟨hclose, hexp, hbound⟩ := hlog active.card hm g' hg (P active.card Y) hread'
  have hExpY : NormedSpace.exp Y = IsNilpotent.exp Y := endpoint_exp_eq_nilpotent_exp _ hn
  obtain ⟨hne, hBconn⟩ := hconn active.card hm g' hg Y hYconn
  rw [hExpY] at hne hBconn
  refine ⟨by simpa only [hz] using hclose, by simpa only [hz] using hexp, ?_, hne, ?_⟩
  · rw [hz]
    calc
      _ ≤ C * ‖P active.card Y‖ := hbound
      _ ≤ (C * K) * ‖Y‖ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hread hC.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · exact hBconn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end TiltedIsing.Impl.Transfer
