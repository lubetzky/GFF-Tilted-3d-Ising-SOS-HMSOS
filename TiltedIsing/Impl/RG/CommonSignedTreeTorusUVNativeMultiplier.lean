-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVExteriorPlateau
import Mathlib.Tactic

/-! # A single original-momentum multiplier for each UV vacuum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- The new low-pass is evaluated in both moving coordinate charts on
the original momentum torus. -/
@[expose] noncomputable def physicalTorusUVNativeLowPass (O : AdaptedInfraredCutoffData)
    (j : Fin 2) (k : ℝ × ℝ) : ℝ :=
  ∑ w : Fin 2, nativeAdaptedInfraredCutoff (movingNativeChart O) (if j = 0 then 0 else 1)
    (physicalTorusChartDifference k (O.shell.p w))

/-- The compensated fast multiplier after the UV cutoff correction or
after that correction and the first shell. Division is total and the
selected modes have zero numerator. -/
@[expose] noncomputable def physicalTorusUVNativeFastSymbol
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) (j : Fin 2) (k : ℝ × ℝ) : ℂ :=
  let ν := physicalTorusUVNativeLowPass O j k
  (1 - (ν : ℂ)) / (P.mu k - (ν : ℂ) * witnessMovingCompensatingJet P k)

/-- In the original Berezin character there is only one absorbed
correction, even though the physical grid contains two flavour copies.
The other copy is inactive, and both are inactive off the outer support. -/
theorem physicalTorusUVOriginalCharacter_eq_nativeFastSymbol
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) (j : Fin 2)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    let P := sourceFastSetup S.family S.member
    let k := torusFirstStepActualModeMomentum G.twist η
    let g (w : Fin 2) :=
      let i := G.grid.symm (w, η⁻¹)
      physicalTorusUVIntegratedDiagonal G O j i / physicalTorusUVJetFactor G S O j i
    movingFastCovarianceSymbol P k + ∑ w, g w =
      physicalTorusUVNativeFastSymbol P O j k := by
  intro P k g
  let i (w : Fin 2) := G.grid.symm (w, η⁻¹)
  let q (w : Fin 2) := physicalTorusChartDifference k (O.shell.p w)
  let χ (w : Fin 2) := adaptedInfraredCutoff O 0 (q w)
  let ν (w : Fin 2) := nativeAdaptedInfraredCutoff (movingNativeChart O) (if j = 0 then 0 else 1) (q w)
  have hp : O.shell.p = physicalDispersionPointCoordinates P := hO.2.1
  have hχ := physicalTorusUVOuterCutoff_eq_of_physicalChart S.family S.member O hO
  have hD : O.shell.D = physicalDressedDispersion P := funext hO.2.2.1
  have hq (w : Fin 2) :
      finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) (G.grid (i w)) =
        q w := by
    rw [physicalTorusUVGridMomentum_eq_chartDifference]
    simp [i, q, k]
  have hcut (w : Fin 2) :
      χ w = physicalDispersionAdaptedCutoff P
        (physicalTorusChartDifference k (physicalDispersionPointCoordinates P w)) := by
    change adaptedInfraredCutoff O 0 (q w) = _
    rw [hχ]
    change physicalDispersionAdaptedCutoff P (q w) = _
    dsimp only [q]
    rw [hp]
  have hdisj : χ 0 = 0 ∨ χ 1 = 0 := by
    rw [hcut, hcut]
    exact witnessMovingCutoff_chartDisjoint S.family S.member k
  have hν (w : Fin 2) (h : χ w = 0) : ν w = 0 := by
    by_contra hne
    exact zero_ne_one (h.symm.trans (movingNativeChart_outer_plateau O _ (q w) hne))
  have hg (w : Fin 2) (h : χ w = 0) : g w = 0 := by
    have hv := hν w h
    change physicalTorusUVIntegratedDiagonal G O j (i w) / _ = 0
    unfold physicalTorusUVIntegratedDiagonal
    dsimp only
    rw [hq w]
    change ((χ w - ν w : ℝ) : ℂ) / _ / _ = 0
    simp only [h, hv, sub_self, Complex.ofReal_zero, zero_div]
  have ha (w : Fin 2) (h : χ w ≠ 0) :
      movingFastCovarianceSymbol P k + g w =
        (1 - (ν w : ℂ)) / (P.mu k - (ν w : ℂ) * witnessMovingCompensatingJet P k) := by
    have hcuteq :
        adaptedInfraredCutoff O 0
          (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) (G.grid (i w))) ≠ 0 := by
      rw [hq w]
      exact h
    have hz :
        physicalDressedDispersion P k = 0 → χ w = ν w := by
      intro hzero
      apply physicalTorusUVCutoffs_eq_of_localZero O j w (q w)
      have hloc := physicalTorusUVLocalDispersion_eq_dressed G P O hD (i w)
      rw [hq w] at hloc
      simpa only [i, Equiv.apply_symm_apply, k, inv_inv, hzero] using hloc
    have hq' : finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O)
        (w, η⁻¹) = q w := by
      simpa only [i, Equiv.apply_symm_apply] using hq w
    have H := physicalTorusUVFast_add_absorbed_eq_native_of_active G S O hp hχ hD j (i w)
      hcuteq (by simpa only [i, Equiv.apply_symm_apply, hq', χ, ν, k, inv_inv, P] using hz)
    simpa only [g, i, Equiv.apply_symm_apply, hq', k, inv_inv, P, ν] using H
  have hνtotal : physicalTorusUVNativeLowPass O j k = ν 0 + ν 1 :=
    Fin.sum_univ_two ν
  rw [Fin.sum_univ_two, physicalTorusUVNativeFastSymbol, hνtotal]
  by_cases h₀ : χ 0 = 0
  · by_cases h₁ : χ 1 = 0
    · rw [hg 0 h₀, hg 1 h₁, hν 0 h₀, hν 1 h₁, add_zero, add_zero]
      have hχzero : physicalDispersionCutoff P k = 0 := by
        rw [hcut] at h₀ h₁
        change physicalDispersionAdaptedCutoff P
          (physicalTorusChartDifference k (physicalDispersionPointCoordinates P 0)) +
          physicalDispersionAdaptedCutoff P
            (physicalTorusChartDifference k (physicalDispersionPointCoordinates P 1)) = 0
        rw [h₀, h₁, add_zero]
      by_cases hzero : P.mu k = 0
      · simp [movingFastCovarianceSymbol, hzero]
      · rw [movingFastCovariance_sourceFormula P k hzero, hχzero]
        simp
    · rw [hg 0 h₀, hν 0 h₀, zero_add, zero_add]
      exact ha 1 h₁
  · have h₁ := hdisj.resolve_left h₀
    rw [hg 1 h₁, hν 1 h₁, add_zero, add_zero]
    exact ha 0 h₀

/-- If the jet is dominated by the bare symbol in the transition,
the interior patch stencil keeps its unit bound after absorption.
The cutoff values zero and one are handled directly. -/
theorem physicalTorusUVNativeFast_interior_le_of_jetBound
    (μ a : ℂ) (ν : ℝ) (hν : 0 ≤ ν ∧ ν ≤ 1)
    (hjet : 0 < ν → ν < 1 → ‖a‖ ≤ ‖μ‖) :
    ‖μ * ((1 - (ν : ℂ)) / (μ - (ν : ℂ) * a))‖ ≤ 1 := by
  by_cases h₁ : ν = 1
  · simp [h₁]
  by_cases h₀ : ν = 0
  · by_cases hμ : μ = 0
    · simp [hμ]
    · simp [h₀, div_eq_mul_inv, mul_inv_cancel₀ hμ]
  by_cases hden : μ - (ν : ℂ) * a = 0
  · simp [hden]
  have hd := norm_pos_iff.mpr hden
  have hbound := hjet (lt_of_le_of_ne hν.1 (Ne.symm h₀)) (lt_of_le_of_ne hν.2 h₁)
  have hnorm : ‖(1 : ℂ) - (ν : ℂ)‖ = 1 - ν := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hν.2)]
  rw [← mul_div_assoc, norm_div, norm_mul, hnorm]
  apply (div_le_iff₀ hd).2
  rw [one_mul]
  have h := norm_add_le (μ - (ν : ℂ) * a) ((ν : ℂ) * a)
  rw [sub_add_cancel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hν.1] at h
  linarith only [h, mul_le_mul_of_nonneg_left hbound hν.1]

/-- The effective patch-site covariance at each of the two cutoffs is
the original signed Berezin Fourier sum of its native fast multiplier.
The common exterior profile, balance factors and inverse character are
already included in the site lift on the left. -/
theorem physicalTorusUVEffectiveSiteCovariance_eq_nativeFourier
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ w / 4)
    (Fchart : S.family.source.chart = kasteleynFamilyChart w)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (cut : TorusFirstStepCutoff) (hcut : cut.cutoff = firstParametersCutoff w d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (r : ℝ) (hr : r ≠ 0) (j : Fin 2)
    (b white : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    let n : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let x := torusFirstStepModeQuotientEquiv T
      (rgBerezinCoordinateIndex T b - rgBerezinCoordinateIndex T white)
    let m (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :=
      physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
        (torusFirstStepActualModeMomentum G.twist η)
    physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j b white =
      torusFirstStepModeGauge G.twist * n⁻¹ * ∑ η, m η * η (-x) := by
  classical
  intro n x m
  rw [physicalTorusUVEffectiveSiteCovariance_eq_fourier_of_chart G S O w d hd hangle
    Fchart hscale hO hinside cut hcut hsep r hr j b white]
  let g i := physicalTorusUVIntegratedDiagonal G O j i / physicalTorusUVJetFactor G S O j i
  let P := sourceFastSetup S.family S.member
  let Γ := torusFirstStepModePeriodLattice T
  let C : AddChar (HexCoord ⧸ Γ) ℂ → ℂ :=
    fun η => movingFastCovarianceSymbol P (torusFirstStepActualModeMomentum G.twist η)
  let gauge := torusFirstStepModeGauge G.twist
  change gauge * (n⁻¹ * ∑ i, C ((torusFirstStepCharacterModeIndex T).symm i) *
      (torusFirstStepCharacterModeIndex T).symm i (-x)) +
    gauge * n⁻¹ * (∑ i, g i * (G.grid i).2 x) = gauge * n⁻¹ * _
  rw [← mul_assoc, ← mul_add]
  congr 1
  rw [← (torusFirstStepCharacterModeIndex T).sum_comp (fun i => C
      ((torusFirstStepCharacterModeIndex T).symm i) * (torusFirstStepCharacterModeIndex T).symm i (-x))]
  simp only [Equiv.symm_apply_apply]
  have hsum : (∑ i, g i * (G.grid i).2 x) =
      ∑ η : AddChar (HexCoord ⧸ Γ) ℂ, (∑ w : Fin 2, g (G.grid.symm (w, η⁻¹))) * η (-x) := by
    rw [← G.grid.symm.sum_comp (fun i => g i * (G.grid i).2 x)]
    simp only [Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type (fun u : FiniteVolumeBBFGrid Γ => g (G.grid.symm u) * u.2 x),
      Finset.sum_comm]
    apply Fintype.sum_equiv (Equiv.inv _)
    intro η
    rw [Equiv.inv_apply, inv_inv, Finset.sum_mul, AddChar.map_neg_eq_inv, AddChar.inv_apply', inv_inv]
  rw [hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro η _
  rw [← add_mul]
  congr 1
  exact physicalTorusUVOriginalCharacter_eq_nativeFastSymbol G S O hO j η

end TiltedIsing.Impl.RG.Packet3

