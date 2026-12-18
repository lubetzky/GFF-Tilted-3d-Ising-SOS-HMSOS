-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledTerminal
import TiltedIsing.Impl.Transfer.DeletedDeterminantGridCount
import TiltedIsing.Impl.Transfer.LastModeMovingSmoothQuadrature
import Mathlib.Tactic

/-! # Uniform terminal geometry at the sampled stop -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers

/-- A common inverse chart bound controls the number of discarded modes
with nonzero stopped covariance (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_terminalSupport_card_le_of_inverseBound
    {H U I : ℝ} (hH : 0 < H) (hU : 0 ≤ U) (hI : 0 ≤ I) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖D.A.symm.toContinuousLinearMap‖ ≤ I →
      ∀ (Z : ℝ) (J : ℕ),
      ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
      rgTorusShapeNorm T ≤ H →
      (T.scale : ℝ) * infraredScale D.shell J ≤ U →
      ∀ (ω : Fin S.discarded → Fin 2),
      let q i := physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i))
      let L i := linearDispersion D.shell (ω i) (q i)
      let R i := localDispersion D.shell (ω i) (q i) - L i
      let terminal i := (Z : ℂ) * ((adaptedInfraredCutoff D J (q i) : ℂ) /
        ((Z : ℂ) * L i + R i))
      ((Finset.univ.filter (fun i => terminal i ≠ 0)).card : ℝ) ≤ B := by
  let radius := 2 * I * U
  let d := min (Real.pi / (3 * H)) Real.pi
  have hradius : 0 ≤ radius := mul_nonneg (mul_nonneg (by norm_num) hI) hU
  refine ⟨2 * ((radius + d) / d)^2, by positivity, ?_⟩
  intro D hInv Z J T y S hshape hstop ω q L R terminal
  let k i := rgFourierProjection (S.discardedMomentum i)
  let p ν := rgFourierProjection (D.shell.p ν)
  let θ := rgKasteleynModeShift T y
  let G := rgMomentumGrid (rgKasteleynModeBasis T.basis) θ
  let N : ℝ := T.scale
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hinj : Function.Injective k := by
    intro i j h
    have hc := (lastMode_actualMomentum_injective T y) h
    have ho := S.order.injective
      (Subtype.ext ((torusFirstStepCharacterModeIndex T).symm.injective hc))
    exact Fin.castAdd_injective _ _ ho
  let active := Finset.univ.filter (fun i => terminal i ≠ 0)
  let near := G.filter (fun x => dist x (p 0) ≤ radius / N ∨ dist x (p 1) ≤ radius / N)
  have hsub : active.image k ⊆ near := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hm : k i ∈ G := torusFirstStepActualModeMomentum_mem_rgKasteleynGrid T y _
    have hχ : adaptedInfraredCutoff D J (q i) ≠ 0 := by
      intro he
      exact (Finset.mem_filter.mp hi).2 (by simp only [terminal, he,
        Complex.ofReal_zero, zero_div, mul_zero])
    have hs : 0 ≤ infraredScale D.shell J :=
      div_nonneg D.shell.dStar.property.le (by positivity)
    have hq : ‖q i‖ = dist (k i) (p (ω i)) := by
      dsimp only [q, k, p]
      rw [← lastModeCenteredMomentum_projection_sub, lastModeCenteredMomentum_norm_sub]
    have hdist : dist (k i) (p (ω i)) ≤ radius / N := by
      rw [← hq]
      calc
        _ ≤ 2 * ‖D.A.symm.toContinuousLinearMap‖ * infraredScale D.shell J :=
          le_of_not_gt fun h => hχ ((lastMode_adaptedCutoff_bounds _ _ _).2.2 h)
        _ ≤ 2 * I * infraredScale D.shell J :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInv (by norm_num)) hs
        _ ≤ radius / N := by
          apply (le_div_iff₀ hN).2
          calc
            _ = 2 * I * (N * infraredScale D.shell J) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hstop (mul_nonneg (by norm_num) hI)
    refine Finset.mem_filter.mpr ⟨hm, ?_⟩
    generalize hν : ω i = ν at hdist
    fin_cases ν
    · exact Or.inl hdist
    · exact Or.inr hdist
  change (active.card : ℝ) ≤ _
  rw [← Finset.card_image_of_injective active hinj]
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    (rgMomentumGrid_card_near_two_le (rgKasteleynModeTorus T)
      hH ((rgKasteleynModeTorus_shapeNorm T).trans_le hshape) hradius θ (p 0) (p 1))

/-- A discarded mode cannot be a selected nearest mode. A common active
denominator margin therefore bounds the covariance in terminal field units
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_terminalCovariance_le_of_activeDenominator
    {H c : ℝ} (hH : 0 < H) (hc : 0 < c)
    (D : AdaptedInfraredCutoffData) (Z : ℝ) (hZ : 0 < Z) (J : ℕ)
    (hden : ∀ (ν : Fin 2) (q : ℝ × ℝ), q ≠ 0 → adaptedInfraredCutoff D J q ≠ 0 →
      c * Z * momentumNorm q ≤ ‖(Z : ℂ) * linearDispersion D.shell ν q +
        (localDispersion D.shell ν q - linearDispersion D.shell ν q)‖)
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (hshape : rgTorusShapeNorm T ≤ H)
    (hnear : ∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) (rgFourierProjection (D.shell.p ν)) (S.mode ν))
    (i : Fin S.discarded) (ν : Fin 2) :
    let q := physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p ν)
    let L := linearDispersion D.shell ν q
    let R := localDispersion D.shell ν q - L
    ‖(Z : ℂ) * ((adaptedInfraredCutoff D J q : ℂ) / ((Z : ℂ) * L + R))‖ ≤
      (2 * H / (c * Real.pi)) * (T.scale : ℝ) := by
  let B := 2 * H / (c * Real.pi)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  intro q L R
  let N : ℝ := T.scale
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  let χ := adaptedInfraredCutoff D J q
  change ‖(Z : ℂ) * ((χ : ℂ) / ((Z : ℂ) * L + R))‖ ≤ B * N
  by_cases hχ : χ = 0
  · simp only [hχ, Complex.ofReal_zero, zero_div, mul_zero, norm_zero]
    exact mul_nonneg hB hN.le
  let k := rgFourierProjection (S.discardedMomentum i)
  let p := rgFourierProjection (D.shell.p ν)
  have hk : k ∈ rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y) :=
    torusFirstStepActualModeMomentum_mem_rgKasteleynGrid T y _
  have hne : S.mode ν ≠ k := by
    intro h
    change rgFourierProjection (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) = k at h
    simp only [LastModeMovingCoordinates.momentum, Equiv.symm_apply_apply, k,
      LastModeMovingCoordinates.discardedMomentum] at h
    have hc := (lastMode_actualMomentum_injective T y) h
    have ho := S.order.injective
      (Subtype.ext ((torusFirstStepCharacterModeIndex T).symm.injective hc))
    have hv := congrArg Fin.val ho
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
    omega
  have hqdist : ‖q‖ = dist k p := by
    dsimp only [q, k, p]
    rw [← lastModeCenteredMomentum_projection_sub, lastModeCenteredMomentum_norm_sub]
  let mesh := Real.pi / (2 * (H * N))
  have hmesh : 0 < mesh := by dsimp [mesh]; positivity
  have hq : mesh ≤ ‖q‖ := by
    rw [hqdist]
    exact dist_ge_of_ne_nearestRgMomentum (rgKasteleynModeTorus T) hH
      ((rgKasteleynModeTorus_shapeNorm T).trans_le hshape) _ (hnear ν) hk hne
  have hqne := norm_pos_iff.mp (hmesh.trans_le hq)
  have hbound : c * Z * mesh ≤ ‖(Z : ℂ) * L + R‖ := by
    refine (mul_le_mul_of_nonneg_left (hq.trans (momentumProductNorm_le q))
      (mul_nonneg hc.le hZ.le)).trans ?_
    exact hden ν q hqne hχ
  obtain ⟨hχ₀, hχ₁, _⟩ := lastMode_adaptedCutoff_bounds D J q
  rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hZ, abs_of_nonneg hχ₀]
  calc
    _ ≤ Z * (1 / (c * Z * mesh)) := by
      refine mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_one hχ₁ (by positivity) hbound) hZ.le
    _ = B * N := by
      dsimp only [B, mesh]
      field_simp

end TiltedIsing.Impl.Transfer
