-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingInitialLog
import TiltedIsing.Impl.Transfer.LastModeMovingUniformShellBounds
import TiltedIsing.Impl.Transfer.DeletedDeterminantGridCount

/-! # Active discarded coordinates at the terminal integration -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers

/-- The terminal Gaussian of the actual stopped history uses a bounded
number of discarded modes (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). Its diagonal
is the restriction of the masked terminal covariance in
`LastModeMovingCoordinates.discardedMoment_eq_gridHistory_of_summable`.
The bound is common over a fixed exact-zero family, all shapes under the
shape cap, and all twists. -/
theorem lastMode_terminalSupport_card_le_of_matchedFamily
    (F : DressedDispersionSourceExactZeroFamily) {H U : ℝ} (hH : 0 < H) (hU : 0 ≤ U) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
      rgTorusShapeNorm T ≤ H →
      (T.scale : ℝ) * infraredScale M.infrared.shell S.J ≤ U →
      ∀ (ω : Fin S.discarded → Fin 2),
      let Z := M.bulk.referenceNormalization S.J
      let q i := physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))
      let L i := linearDispersion M.infrared.shell (ω i) (q i)
      let R i := localDispersion M.infrared.shell (ω i) (q i) - L i
      let terminal i := (Z : ℂ) * ((adaptedInfraredCutoff M.infrared S.J (q i) : ℂ) /
        ((Z : ℂ) * L i + R i))
      ((Finset.univ.filter (fun i => terminal i ≠ 0)).card : ℝ) ≤ B := by
  let Icap := 2 * (dressedSourceAdaptedLinearLowerConstant F.toSmall)⁻¹
  let radius := 2 * Icap * U
  let d := min (Real.pi / (3 * H)) Real.pi
  have hIcap : 0 ≤ Icap :=
    mul_nonneg (by norm_num) (inv_nonneg.mpr (dressedSourceAdaptedLinearLowerConstant_pos F.toSmall).le)
  have hradius : 0 ≤ radius := mul_nonneg (mul_nonneg (by norm_num) hIcap) hU
  refine ⟨2 * ((radius + d) / d)^2, by positivity, ?_⟩
  intro a β δ w Dk M hphys T y S hshape hstop ω Z q L R terminal
  let k i := rgFourierProjection (S.discardedMomentum i)
  let p ν := rgFourierProjection (M.infrared.shell.p ν)
  let θ := rgKasteleynModeShift T y
  let G := rgMomentumGrid (rgKasteleynModeBasis T.basis) θ
  let N : ℝ := T.scale
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hInv : ‖M.infrared.A.symm.toContinuousLinearMap‖ ≤ Icap := by
    rw [lastMode_matchedAdaptedCoordinateEquiv_eq F a M hphys]
    exact dressedSourceAdaptedCoordinateEquiv_inverse_norm_le F.toSmall a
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
    have hχ : adaptedInfraredCutoff M.infrared S.J (q i) ≠ 0 := by
      intro he
      exact (Finset.mem_filter.mp hi).2 (by simp only [terminal, he,
        Complex.ofReal_zero, zero_div, mul_zero])
    have hs : 0 ≤ infraredScale M.infrared.shell S.J :=
      div_nonneg M.infrared.shell.dStar.property.le (by positivity)
    have hq : ‖q i‖ = dist (k i) (p (ω i)) := by
      dsimp only [q, k, p]
      rw [← lastModeCenteredMomentum_projection_sub, lastModeCenteredMomentum_norm_sub]
    have hdist : dist (k i) (p (ω i)) ≤ radius / N := by
      rw [← hq]
      calc
        _ ≤ 2 * ‖M.infrared.A.symm.toContinuousLinearMap‖ * infraredScale M.infrared.shell S.J :=
          le_of_not_gt fun h => hχ ((lastMode_adaptedCutoff_bounds _ _ _).2.2 h)
        _ ≤ 2 * Icap * infraredScale M.infrared.shell S.J :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInv (by norm_num)) hs
        _ ≤ radius / N := by
          apply (le_div_iff₀ hN).2
          calc
            _ = 2 * Icap * (N * infraredScale M.infrared.shell S.J) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hstop (mul_nonneg (by norm_num) hIcap)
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

/-- A nonzero terminal covariance coefficient is at most of order `N`,
as required for the final finite Gaussian integration in the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. The matched denominator and nearest-mode
separation give a common constant, including at singular twists. -/
theorem lastMode_terminalCovariance_le_of_matchedFamily
    (F : DressedDispersionSourceExactZeroFamily) {H : ℝ} (hH : 0 < H) :
    ∃ ε B : ℝ, 0 < ε ∧ 0 ≤ B ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
      rgTorusShapeNorm T ≤ H →
      (∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
        (rgKasteleynModeShift T y) (rgFourierProjection (M.infrared.shell.p ν)) (S.mode ν)) →
      let Z := M.bulk.referenceNormalization
      (∀ j < S.J, |Z (j + 1) / Z j - 1| ≤ ε) →
      ∀ (i : Fin S.discarded) (ν : Fin 2),
      let q := physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p ν)
      let L := linearDispersion M.infrared.shell ν q
      let R := localDispersion M.infrared.shell ν q - L
      ‖(Z S.J : ℂ) * ((adaptedInfraredCutoff M.infrared S.J q : ℂ) /
        ((Z S.J : ℂ) * L + R))‖ ≤ B * (T.scale : ℝ) := by
  obtain ⟨ε, c, hε, _, hc, hden⟩ := lastMode_uniformActiveDenominator_lower_of_smallHistory F
  let B := 2 * H / (c * Real.pi)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨ε, B, hε, hB, ?_⟩
  intro a β δ w Dk M hphys T y S hshape hnear Z hz i ν q L R
  let N : ℝ := T.scale
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  let χ := adaptedInfraredCutoff M.infrared S.J q
  change ‖(Z S.J : ℂ) * ((χ : ℂ) / ((Z S.J : ℂ) * L + R))‖ ≤ B * N
  by_cases hχ : χ = 0
  · simp only [hχ, Complex.ofReal_zero, zero_div, mul_zero, norm_zero]
    exact mul_nonneg hB hN.le
  let k := rgFourierProjection (S.discardedMomentum i)
  let p := rgFourierProjection (M.infrared.shell.p ν)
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
  let u : ℕ → ℝ := fun j => match j with
    | 0 => 0
    | j + 1 => Z (j + 1) / Z j - 1
  have hZ₀ : Z 0 = 1 := by
    rw [show Z = M.bulk.referenceNormalization from rfl, M.bulk.referenceNormalization_eq_flow,
      M.bulk.flow.referenceNormalization_zero]
  have hstep (j : ℕ) : Z (j + 1) = Z j * (1 + u (j + 1)) := by
    have hj := (M.bulk.referenceNormalization_pos j).ne'
    change Z (j + 1) = Z j * (1 + (Z (j + 1) / Z j - 1))
    rw [show 1 + (Z (j + 1) / Z j - 1) = Z (j + 1) / Z j by ring, mul_div_cancel₀ _ hj]
  have hu (j : ℕ) (hj : j ≤ S.J) : |u j| ≤ ε := by
    cases j with
    | zero => simpa only [u, abs_zero] using hε.le
    | succ j => exact hz j (by omega)
  have hZ : 0 < Z S.J := M.bulk.referenceNormalization_pos _
  have hbound : c * Z S.J * mesh ≤ ‖(Z S.J : ℂ) * L + R‖ := by
    refine (mul_le_mul_of_nonneg_left (hq.trans (momentumProductNorm_le q))
      (mul_nonneg hc.le hZ.le)).trans ?_
    simpa using (hden a M hphys).2 u Z hZ₀ hstep S.J hu ν q hqne hχ 0
      (by simpa only [abs_zero] using hε.le)
  obtain ⟨hχ₀, hχ₁, _⟩ := lastMode_adaptedCutoff_bounds M.infrared S.J q
  rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hZ, abs_of_nonneg hχ₀]
  calc
    _ ≤ Z S.J * (1 / (c * Z S.J * mesh)) := by
      refine mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_one hχ₁ (by positivity) hbound) hZ.le
    _ = B * N := by
      dsimp only [B, mesh]
      field_simp

end TiltedIsing.Impl.Transfer
