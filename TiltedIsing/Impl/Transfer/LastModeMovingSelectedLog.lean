-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingGridMoment
public import TiltedIsing.Impl.Transfer.WitnessLastModeCurvatureRatio
import TiltedIsing.Impl.Transfer.WitnessLastModeDeletedQuadraticLog
import Mathlib.Tactic

/-! # Selected-mode logarithms in the moving quadrature -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge

/-- At a selected mode on the plateau the residual of the actual grid
logarithm is the curvature-quotient discrepancy. At a selected Fermi
zero, both the residual and the removable quotient are zero
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastModeGridQuadraticLog_sub_smooth_of_plateau
    (D : AdaptedInfraredCutoffData) (Z z : ℝ) (j : ℕ) (ν : Fin 2) (q : ℝ × ℝ)
    (hZ : Z ≠ 0) (hχ : adaptedInfraredCutoff D j q = 1)
    (hL : q ≠ 0 → linearDispersion D.shell ν q ≠ 0) :
    let L := linearDispersion D.shell ν q
    let R := localDispersion D.shell ν q - L
    lastModeGridQuadraticLog D Z z j ν q - lastModeGridSmoothLog D z j q =
      Complex.log (1 + (z : ℂ) / (1 + R / ((Z : ℂ) * L))) - Complex.log (1 + (z : ℂ)) := by
  intro L R
  by_cases hq : q = 0
  · subst q
    simp [lastModeGridQuadraticLog, R, L, linearDispersion]
  · have hZ' : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ
    have hL' : L ≠ 0 := hL hq
    have hden : L + R / (Z : ℂ) = L * (1 + R / ((Z : ℂ) * L)) := by
      field_simp
    have hχ' : (↑(adaptedInfraredCutoff D j q) : ℂ) = 1 := by exact_mod_cast hχ
    simp only [lastModeGridQuadraticLog, ite_eq_right hq, lastModeGridSmoothLog, hχ', mul_one]
    change Complex.log (1 + (z : ℂ) * L / (L + R / (Z : ℂ))) - _ = _
    rw [hden, ← div_div, mul_div_cancel_right₀ _ hL']

/-- The total selected-mode residual in the actual shifted grid is of
order (d_\beta^2), after the two smooth values have been separated.
The scale threshold is uniform on the exact-zero family, at bounded
shape and with a common lower stopping-scale bound. The ratio majorant
is a common bound for the matched normalizations (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.selectedGridResidual_sum_le
    (F : DressedDispersionSourceExactZeroFamily) (H B : ℝ) (hH : 0 < H) (hB : 0 < B) :
    ∃ K > 0, ∃ N₀ : ℕ, ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
      (M : LastModeMatchedDispersion β w Dk δ) (_hP : M.physical = F.physicalSetup a)
      {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
      rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
      B ≤ (T.scale : ℝ) * infraredScale M.infrared.shell S.J →
      (∀ j < S.J, ‖M.torusHistory.z (j + 1)‖ ≤ 1 / 4) →
      ∀ E : ℝ, 0 ≤ E → (∀ j < S.J, ‖M.torusHistory.z (j + 1)‖ ≤ E * δ ^ 2) →
      (∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
        (rgKasteleynModeShift T y) (rgFourierProjection (M.infrared.shell.p ν)) (S.mode ν)) →
      (∀ ν, rgFourierProjection (M.infrared.shell.p ν + S.q ν) = S.mode ν) →
      (∀ ν, ‖S.q ν‖ = dist (S.mode ν) (rgFourierProjection (M.infrared.shell.p ν))) →
      (∀ ν, ‖S.q ν‖ < Real.pi) →
      (∀ j ≤ S.J, ∀ ν, adaptedInfraredCutoff M.infrared j (S.q ν) = 1) →
      let Z := M.bulk.referenceNormalization
      let q ν := physicalTorusChartDifference
        (S.momentum (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (M.infrared.shell.p ν)
      let z j := Z (j + 1) / Z j - 1
      let f j := lastModeGridQuadraticLog M.infrared (Z j) (z j) j
      let residual j ν x := f j ν x - lastModeGridSmoothLog M.infrared (z j) j x
      (∑ j ∈ Finset.range S.J, ∑ ν, ‖residual j ν (q ν)‖) ≤ K * E * δ ^ 2 ∧
      ∀ (ω : Fin S.discarded → Fin 2),
        sourceFastSetup S.family S.member = M.physical →
        M.infrared.shell.chi = M.physical.chi →
        (∀ i, 0 < adaptedInfraredCutoff M.infrared 0
          (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i)))) →
        let Γ := torusFirstStepModePeriodLattice T
        let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p (torusFirstStepOrientationCharacter y)⁻¹
        let x i := physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))
        ‖(∑ j ∈ Finset.range S.J, ∑ i, f j (ω i) (x i)) +
          2 * (∑ j ∈ Finset.range S.J, Complex.log (1 + M.torusHistory.z (j + 1))) -
          (∑ j ∈ Finset.range S.J, ∑ k : FiniteVolumeBBFGrid Γ,
            f j k.1 (finiteVolumeBBFGridMomentum Γ τ k))‖ ≤ K * E * δ ^ 2 := by
  obtain ⟨A, hA, N₁, hcurv⟩ := witnessLastMode_curvatureRatio_le_of_nearest F H hH
  obtain ⟨K, hK, N₂, hsum⟩ :=
    witnessLastMode_deletedQuadraticLog_sum_le F.s₀.val B A F.s₀.property hB hA.le
  refine ⟨K, hK, max N₁ N₂, ?_⟩
  intro a β w Dk δ M hP T y S hT hN hstop hratio E hE hrat hnear hmode hdist hshort hplateau Z q z f residual
  let L ν := linearDispersion M.infrared.shell ν (S.q ν)
  let r j ν := (localDispersion M.infrared.shell ν (S.q ν) - L ν) / ((Z j : ℂ) * L ν)
  have hcenter (ν : Fin 2) : M.infrared.shell.p ν =
      (if ν = 0 then physicalDispersionPlusCenter M.physical
        else physicalDispersionMinusCenter M.physical) := by
    by_cases hν : ν = 0
    · subst ν
      exact (M.center_eq.1.trans M.plus_eq).trans (ite_eq_left rfl).symm
    · rw [ite_eq_right hν, Fin.eq_one_of_ne_zero ν hν]
      exact M.center_eq.2.trans M.minus_eq
  have hlin (ν : Fin 2) : L ν =
      (if ν = 0 then physicalDispersionLinearPlus M.physical (S.q ν)
        else physicalDispersionLinearMinus M.physical (S.q ν)) := by
    by_cases hν : ν = 0
    · subst ν
      rw [ite_eq_left rfl]
      exact congrFun M.linear_eq.1 (S.q 0)
    · rw [ite_eq_right hν, Fin.eq_one_of_ne_zero ν hν]
      exact congrFun M.linear_eq.2 (S.q 1)
  have hr (j : ℕ) (_hj : j < S.J) (ν : Fin 2) : ‖r j ν‖ ≤
      A * ‖(M.torusHistory.Z j)⁻¹‖ / (T.scale : ℝ) := by
    have h := hcurv a T hT ((le_max_left _ _).trans hN) (rgKasteleynModeShift T y)
      (S.mode ν) (decide (ν = 0))
    have hp : (if decide (ν = 0) then physicalDispersionPlusCenter (F.physicalSetup a)
        else physicalDispersionMinusCenter (F.physicalSetup a)) = M.infrared.shell.p ν := by
      rw [hcenter, hP]
      by_cases hν : ν = 0 <;> simp [hν]
    have hl : (if decide (ν = 0) then physicalDispersionLinearPlus (F.physicalSetup a) (S.q ν)
        else physicalDispersionLinearMinus (F.physicalSetup a) (S.q ν)) = L ν := by
      rw [hlin, hP]
      by_cases hν : ν = 0 <;> simp [hν]
    have he : localDispersion M.infrared.shell ν (S.q ν) =
        physicalDressedDispersion (F.physicalSetup a) (M.infrared.shell.p ν + S.q ν) := by
      rw [localDispersion, M.infrared_symbol_eq, hP]
    dsimp only at h
    rw [hp] at h
    have hb := h (hnear ν) (S.q ν) (hmode ν) (hdist ν) (Z j)
    rw [hl, ← he] at hb
    exact hb
  have hscale : M.infrared.shell.dStar.val = F.s₀.val := by
    have h := M.outer_scale_eq
    rw [infraredScale, pow_zero, div_one, hP] at h
    exact h.trans (show (F.physicalSetup a).s0.val = F.s₀.val from rfl)
  have hstop' : B ≤ (T.scale : ℝ) * (F.s₀.val / (2 : ℝ) ^ S.J) := by
    rw [← hscale]
    exact hstop
  have hs := hsum (T.scale : ℕ) (Nat.succ_le_iff.mpr T.scale.pos)
    ((le_max_right _ _).trans hN) M.torusHistory S.J (Real.sqrt E * δ) hstop' hratio
  have hsquare : (Real.sqrt E * δ) ^ 2 = E * δ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hE]
  rw [hsquare] at hs
  have hout := hs hrat r hr
  have hz (j : ℕ) : (z j : ℂ) = M.torusHistory.z (j + 1) := by
    change (↑(Z (j + 1) / Z j - 1) : ℂ) = (Z (j + 1) : ℂ) / (Z j : ℂ) - 1
    push_cast
    rfl
  have hq (ν : Fin 2) : q ν = S.q ν :=
    S.selectedChartDifference_eq_of_short M.infrared.shell.p ν (hmode ν) (hshort ν)
  have heq (j : ℕ) (hj : j ∈ Finset.range S.J) (ν : Fin 2) :
      lastModeGridQuadraticLog M.infrared (Z j) (z j) j ν (q ν) -
        lastModeGridSmoothLog M.infrared (z j) j (q ν) =
      Complex.log (1 + M.torusHistory.z (j + 1) / (1 + r j ν)) -
        Complex.log (1 + M.torusHistory.z (j + 1)) := by
    rw [hq ν]
    have h := lastModeGridQuadraticLog_sub_smooth_of_plateau M.infrared (Z j) (z j) j ν
      (S.q ν) (M.bulk.referenceNormalization_pos j).ne' (hplateau j (Finset.mem_range.mp hj).le ν)
      (fun hn hzero => hn ((M.infrared.shell.differential_bijective ν).1
        (hzero.trans (map_zero _).symm)))
    dsimp only at h
    rw [hz] at h
    exact h
  have hresidual : (∑ j ∈ Finset.range S.J, ∑ ν, ‖residual j ν (q ν)‖) ≤ K * E * δ ^ 2 := by
    refine le_trans ?_ (hout.trans_eq (by ring))
    apply Finset.sum_le_sum
    intro j hj
    apply Finset.sum_le_sum
    intro ν _
    dsimp only [residual, f]
    rw [heq j hj ν]
  refine ⟨hresidual, ?_⟩
  intro ω hSetup hχ hActive Γ τ x
  have hχ₀ (ν : Fin 2) : adaptedInfraredCutoff M.infrared 0 (q ν) = 1 := by
    rw [hq ν]
    exact hplateau 0 (Nat.zero_le _) ν
  have hsplit (j : ℕ) (hj : j ∈ Finset.range S.J) :
      (∑ i, f j (ω i) (x i)) =
        (∑ k : FiniteVolumeBBFGrid Γ, f j k.1 (finiteVolumeBBFGridMomentum Γ τ k)) -
        2 * Complex.log (1 + M.torusHistory.z (j + 1)) - ∑ ν, residual j ν (q ν) := by
    have hχj (ν : Fin 2) : adaptedInfraredCutoff M.infrared j (q ν) = 1 := by
      rw [hq ν]
      exact hplateau j (Finset.mem_range.mp hj).le ν
    have h := S.discardedLog_eq_grid_sub_selected M ω hSetup hχ hActive j hχ₀ hχj
    change _ = _ + _ - 2 * Complex.log (1 + (z j : ℂ)) - _ at h
    rw [hz j] at h
    refine h.trans ?_
    congr 2
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [residual]
    abel
  have hsumEq := Finset.sum_congr rfl hsplit
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsumEq
  rw [hsumEq, show _ - _ - _ + _ - _ =
      -(∑ j ∈ Finset.range S.J, ∑ ν, residual j ν (q ν)) by abel, norm_neg]
  exact (norm_sum_le _ _).trans <|
    (Finset.sum_le_sum fun _ _ => norm_sum_le _ _).trans hresidual

end TiltedIsing.Impl.Transfer
