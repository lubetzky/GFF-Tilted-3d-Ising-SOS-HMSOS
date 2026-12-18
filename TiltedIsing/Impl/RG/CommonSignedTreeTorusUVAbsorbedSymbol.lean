-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteVacuum
import all TiltedIsing.Impl.Transfer.LastModeMovingGrid
import TiltedIsing.Impl.Transfer.WitnessMovingFirstIntegration
import Mathlib.Tactic

/-! # The absorbed UV multiplier on the actual twisted Fourier modes -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- The inverse character in the shifted flavour enumeration restores
the original Berezin momentum, in the same half-open chart. -/
theorem physicalTorusUVGridMomentum_eq_chartDifference
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) (i : Fin G.modes) :
    finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) (G.grid i) =
      physicalTorusChartDifference
        (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)
        (O.shell.p (G.grid i).1) := by
  simpa only [CoefficientRgSampledPhysicalGrid.flavorTwist, inv_inv, Prod.eta] using
    lastMode_shiftedGridMomentum_eq_chartDifference T G.twist O.shell.p
      (G.grid i).1 (G.grid i).2⁻¹

/-- The local dressed denominator on the shifted grid is the full dressed
symbol at the original Berezin momentum, including at terminal zeros. -/
theorem physicalTorusUVLocalDispersion_eq_dressed
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (hD : O.shell.D = physicalDressedDispersion P) (i : Fin G.modes) :
    localDispersion O.shell (G.grid i).1
        (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) (G.grid i)) =
      physicalDressedDispersion P (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹) := by
  rw [physicalTorusUVGridMomentum_eq_chartDifference]
  let k := torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹
  let p := O.shell.p (G.grid i).1
  obtain ⟨m, n, h⟩ := physicalTorusChartDifference_reconstruct_shell k p
  unfold localDispersion
  rw [hD]
  change physicalDressedDispersion P (p + physicalTorusChartDifference k p) =
    physicalDressedDispersion P k
  conv_rhs => rw [h, physicalDressedDispersion_periodic]

/-- Only one outer flavour contributes at each physical mode. On a mode
with nonzero outer low-pass, its local value is the global cutoff. -/
theorem physicalTorusUVOuterCutoff_eq_physical_of_ne_zero
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup S.family S.member))
    (hχ : adaptedInfraredCutoff O 0 = physicalDispersionAdaptedCutoff
      (sourceFastSetup S.family S.member))
    (i : Fin G.modes) :
    let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) (G.grid i)
    let χ := adaptedInfraredCutoff O 0 q
    χ ≠ 0 → physicalDispersionCutoff (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹) = χ := by
  intro q χ hi
  let P := sourceFastSetup S.family S.member
  let k := torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹
  let a ν := physicalDispersionAdaptedCutoff P
    (physicalTorusChartDifference k (physicalDispersionPointCoordinates P ν))
  have ha : χ = a (G.grid i).1 := by
    dsimp only [χ, q, a, k, P]
    rw [physicalTorusUVGridMomentum_eq_chartDifference, hp, hχ]
  have hd : a 0 = 0 ∨ a 1 = 0 := witnessMovingCutoff_chartDisjoint S.family S.member k
  rw [ha] at hi ⊢
  change a 0 + a 1 = a (G.grid i).1
  rcases Fin.eq_zero_or_eq_succ (G.grid i).1 with h | ⟨v, h⟩
  · rw [h] at hi ⊢
    rw [hd.resolve_left hi, add_zero]
  · have hv : v = 0 := Subsingleton.elim _ _
    subst v
    have h' : (G.grid i).1 = 1 := h
    rw [h'] at hi ⊢
    rw [hd.resolve_right hi, zero_add]

/-- The determinant of quadratic absorption is one on a mode with equal
outer and native weights. On an integrated mode it is the ratio of the
two dispersions, with the native cutoff multiplying the retained jet. -/
theorem physicalTorusUVJetFactor_eq_ratio
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup S.family S.member))
    (hχ : adaptedInfraredCutoff O 0 = physicalDispersionAdaptedCutoff
      (sourceFastSetup S.family S.member))
    (hD : O.shell.D = physicalDressedDispersion (sourceFastSetup S.family S.member))
    (j : Fin 2) (i : Fin G.modes) :
    let P := sourceFastSetup S.family S.member
    let k := torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹
    let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) (G.grid i)
    let χ := adaptedInfraredCutoff O 0 q
    let ν := nativeAdaptedInfraredCutoff (movingNativeChart O) (if j = 0 then 0 else 1) q
    let a := witnessMovingCompensatingJet P k
    let D := physicalDressedDispersion P k
    physicalTorusUVJetFactor G S O j i =
      if χ = ν ∨ D = 0 then 1 else (P.mu k - (ν : ℂ) * a) / D := by
  intro P k q χ ν a D
  have hg : physicalTorusUVIntegratedDiagonal G O j i =
      ((χ : ℂ) - (ν : ℂ)) / D := by
    unfold physicalTorusUVIntegratedDiagonal
    dsimp only
    rw [physicalTorusUVLocalDispersion_eq_dressed G P O hD i]
    exact congrArg (· / D) (Complex.ofReal_sub χ ν)
  change 1 + physicalTorusUVIntegratedDiagonal G O j i * a = _
  rw [hg]
  by_cases he : χ = ν
  · rw [ite_eq_left (Or.inl he), he, sub_self, zero_div, zero_mul, add_zero]
  by_cases hz : D = 0
  · rw [ite_eq_left (Or.inr hz), hz, div_zero, zero_mul, add_zero]
  rw [ite_eq_right (not_or_intro he hz)]
  have hχne : χ ≠ 0 := by
    intro hχ₀
    have hν₀ : ν = 0 := by
      by_contra hν
      exact zero_ne_one (hχ₀.symm.trans (movingNativeChart_outer_plateau O _ q hν))
    exact he (hχ₀.trans hν₀.symm)
  have hcut : physicalDispersionCutoff P k = χ :=
    physicalTorusUVOuterCutoff_eq_physical_of_ne_zero G S O hp hχ i hχne
  have hf : P.mu k - D = (χ : ℂ) * a := by
    rw [← hcut]
    exact witnessMovingCompensatingJet_factorization S.family S.member k
  have hnum : P.mu k - (ν : ℂ) * a = D + ((χ : ℂ) - (ν : ℂ)) * a := by
    rw [sub_mul, ← hf]
    ring
  rw [hnum, add_div, div_self hz]
  ring

/-- On the unique active flavour, the original fast multiplier plus the
absorbed correction is the fast multiplier for the native low-pass.
The statement includes the case of a selected mode on the common plateau. -/
theorem physicalTorusUVFast_add_absorbed_eq_native_of_active
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup S.family S.member))
    (hχ : adaptedInfraredCutoff O 0 = physicalDispersionAdaptedCutoff
      (sourceFastSetup S.family S.member))
    (hD : O.shell.D = physicalDressedDispersion (sourceFastSetup S.family S.member))
    (j : Fin 2) (i : Fin G.modes) :
    let P := sourceFastSetup S.family S.member
    let k := torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹
    let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) (G.grid i)
    let χ := adaptedInfraredCutoff O 0 q
    let ν := nativeAdaptedInfraredCutoff (movingNativeChart O) (if j = 0 then 0 else 1) q
    let a := witnessMovingCompensatingJet P k
    χ ≠ 0 → (physicalDressedDispersion P k = 0 → χ = ν) →
    movingFastCovarianceSymbol P k +
      physicalTorusUVIntegratedDiagonal G O j i / physicalTorusUVJetFactor G S O j i =
        (1 - (ν : ℂ)) / (P.mu k - (ν : ℂ) * a) := by
  intro P k q χ ν a hχne hplateau
  have hcut : physicalDispersionCutoff P k = χ :=
    physicalTorusUVOuterCutoff_eq_physical_of_ne_zero G S O hp hχ i hχne
  have hfast : movingFastCovarianceSymbol P k = (1 - (χ : ℂ)) / P.mu k := by
    by_cases hz : P.mu k = 0
    · simp [movingFastCovarianceSymbol, hz]
    · rw [movingFastCovariance_sourceFormula P k hz, hcut]
  have hsym : physicalDressedDispersion P k = P.mu k - (χ : ℂ) * a := by
    have h := witnessMovingCompensatingJet_factorization S.family S.member k
    change P.mu k - physicalDressedDispersion P k = (physicalDispersionCutoff P k : ℂ) * a at h
    rw [hcut] at h
    linear_combination -h
  have hg : physicalTorusUVIntegratedDiagonal G O j i =
      ((χ : ℂ) - (ν : ℂ)) / (P.mu k - (χ : ℂ) * a) := by
    unfold physicalTorusUVIntegratedDiagonal
    dsimp only
    rw [physicalTorusUVLocalDispersion_eq_dressed G P O hD i, hsym]
    exact congrArg (· / (P.mu k - (χ : ℂ) * a)) (Complex.ofReal_sub χ ν)
  have hj : physicalTorusUVJetFactor G S O j i = 1 + physicalTorusUVIntegratedDiagonal G O j i * a :=
    rfl
  rw [hfast, hj, hg]
  apply physicalTorusFast_add_absorbedCutoff_of_plateau
  · intro h
    exact_mod_cast movingNativeChart_outer_plateau O _ q (by exact_mod_cast h : ν ≠ 0)
  · intro h
    exact_mod_cast hplateau (hsym.trans h)

end TiltedIsing.Impl.RG.Packet3

