-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingResidualBulkError
public import TiltedIsing.Impl.Transfer.LastModeMovingSmoothDensity
import Mathlib.Tactic

/-! # The stopped Gaussian normalization against its bulk density -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers MeasureTheory

/-- The bulk density of the smooth and residual parts of the running
Gaussian logarithms (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]), before the two mode deletions. -/
noncomputable def LastModeMatchedDispersion.quadraticBulkDensity
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) : ℂ :=
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let Z := M.bulk.referenceNormalization
  let z j := Z (j + 1) / Z j - 1
  let smooth j := ∑ ν : Fin 2, ∫ k : FourierTorus,
    lastModeGridSmoothLog M.infrared (z j) j
      (lastModeCenteredMomentum (k - rgFourierProjection (M.infrared.shell.p ν)))
  let residual j := ∑ ν : Fin 2, ∫ k,
    lastModePeriodicLogResidual M.infrared (Z j) (z j) j ν k
  ((∑' j, smooth j) + (∑' j, residual j)) / ((2 * Real.pi)^2 : ℝ)

/-- The quadratic contribution to the bulk scalar is bounded by the
common normalization ratio bound of the matched history, independently
of the finite-volume setup (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.quadraticBulkDensity_le_of_smallRatios
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∀ η : ℝ, 0 ≤ η → η ≤ ε →
      (∀ j, ‖M.torusHistory.z (j + 1)‖ ≤ η) → ‖M.quadraticBulkDensity‖ ≤ K * η := by
  obtain ⟨ε, K, he, hK, hres⟩ := M.residualGrid_bulkTail_le_of_smallRatios
  let D := M.infrared
  let A := ‖D.A.symm.toContinuousLinearMap‖
  let s := infraredScale D.shell 0
  refine ⟨min ε (1 / 2), ((64 * A^2 * (4 / 3) + K) * s^2) / (2 * Real.pi)^2,
    lt_min he (by norm_num), by positivity, ?_⟩
  intro η hη hηe hz
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let Z := M.bulk.referenceNormalization
  let z j := Z (j + 1) / Z j - 1
  have hz' (j : ℕ) : |z j| ≤ η := by
    have heq : (z j : ℂ) = M.torusHistory.z (j + 1) := by
      change (↑(Z (j + 1) / Z j - 1) : ℂ) = (Z (j + 1) : ℂ) / (Z j : ℂ) - 1
      push_cast
      rfl
    simpa only [← heq, Complex.norm_real, Real.norm_eq_abs] using hz j
  have hs := (lastMode_smoothGridLog_bulkTail_le D z η hη
    (hηe.trans (min_le_right _ _)) hz' 0).2
  have hr := (hres η hη (hηe.trans (min_le_left _ _)) hz').2 0
  simp only [zero_add] at hs hr
  dsimp only [LastModeMatchedDispersion.quadraticBulkDensity]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  refine (div_le_div_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add hs hr)) (sq_nonneg _)).trans_eq ?_
  dsimp only [A, s, D]
  ring

/-- A common bound for the quadratic bulk scalar across the matched
exact-zero family, at a common normalization ratio threshold. -/
theorem lastMode_quadraticBulkDensity_le_of_matchedFamily
    (F : DressedDispersionSourceExactZeroFamily) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      ∀ η : ℝ, 0 ≤ η → η ≤ ε →
      (∀ j, ‖M.torusHistory.z (j + 1)‖ ≤ η) → ‖M.quadraticBulkDensity‖ ≤ K * η := by
  obtain ⟨ε, K, he, hK, hres⟩ := lastMode_residualGrid_bulkTail_le_of_matchedFamily F
  let I := 2 * (dressedSourceAdaptedLinearLowerConstant F.toSmall)⁻¹
  have hI : 0 ≤ I := mul_nonneg (by norm_num)
    (inv_nonneg.mpr (dressedSourceAdaptedLinearLowerConstant_pos F.toSmall).le)
  refine ⟨min ε (1 / 2), ((64 * I^2 * (4 / 3) + K) * F.s₀.1^2) / (2 * Real.pi)^2,
    lt_min he (by norm_num), by positivity, ?_⟩
  intro a β δ w Dk M hP η hη hηe hz
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let Z := M.bulk.referenceNormalization
  let z j := Z (j + 1) / Z j - 1
  have hz' (j : ℕ) : |z j| ≤ η := by
    have heq : (z j : ℂ) = M.torusHistory.z (j + 1) := by
      change (↑(Z (j + 1) / Z j - 1) : ℂ) = (Z (j + 1) : ℂ) / (Z j : ℂ) - 1
      push_cast
      rfl
    simpa only [← heq, Complex.norm_real, Real.norm_eq_abs] using hz j
  have hInv : ‖M.infrared.A.symm.toContinuousLinearMap‖ ≤ I := by
    rw [lastMode_matchedAdaptedCoordinateEquiv_eq F a M hP]
    exact dressedSourceAdaptedCoordinateEquiv_inverse_norm_le F.toSmall a
  have hd : infraredScale M.infrared.shell 0 = F.s₀.1 :=
    M.outer_scale_eq.trans (congrArg (fun P : PhysicalDispersionSetup => P.s0.1) hP)
  have hs := (lastMode_smoothGridLog_bulkTail_le M.infrared z η hη
    (hηe.trans (min_le_right _ _)) hz' 0).2
  have hr := (hres a M hP η hη (hηe.trans (min_le_left _ _)) hz').2 0
  simp only [zero_add] at hs hr
  rw [hd] at hs hr
  have hs' : _ ≤ (64 * η * I^2) * F.s₀.1^2 * (4 / 3) := hs.trans (by gcongr)
  dsimp only [LastModeMatchedDispersion.quadraticBulkDensity]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  exact (div_le_div_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add hs' hr)) (sq_nonneg _)).trans_eq (by ring)

/-- The discarded quadratic logarithm, with both smooth selected-mode
subtractions restored, differs from its bulk volume term by order
`E * δ²` with constants uniform over the matched family, torus shape
and twist (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_discardedQuadraticLog_bulkError_le_of_matchedFamily
    (F : DressedDispersionSourceExactZeroFamily) {H b Vcap Scap : ℝ}
    (hH : 0 < H) (hb : 0 < b) (hVcap : 0 ≤ Vcap) :
    ∃ ε K : ℝ, ∃ N₀ : ℕ, 0 < ε ∧ 0 ≤ K ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      M.infrared.shell.chi = M.physical.chi →
      ∀ (T : RGTorusShape) (y : Fin 3 → ℂ) (S : LastModeMovingCoordinates T y),
      rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) → N₀ ≤ T.scale →
      (rgTorusVolume T : ℝ) ≤ Vcap * (T.scale : ℝ)^2 →
      b ≤ (T.scale : ℝ) * infraredScale M.infrared.shell S.J →
      (T.scale : ℝ) * infraredScale M.infrared.shell S.J ≤ Scap →
      ∀ E : ℝ, 0 ≤ E → E * δ^2 ≤ ε →
      (∀ j, ‖M.torusHistory.z (j + 1)‖ ≤ E * δ^2) →
      (∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
        (rgKasteleynModeShift T y) (rgFourierProjection (M.infrared.shell.p ν)) (S.mode ν)) →
      (∀ ν, rgFourierProjection (M.infrared.shell.p ν + S.q ν) = S.mode ν) →
      (∀ ν, ‖S.q ν‖ = dist (S.mode ν) (rgFourierProjection (M.infrared.shell.p ν))) →
      (∀ ν, ‖S.q ν‖ < Real.pi) →
      (∀ j ≤ S.J, ∀ ν, adaptedInfraredCutoff M.infrared j (S.q ν) = 1) →
      ∀ (ω : Fin S.discarded → Fin 2),
      sourceFastSetup S.family S.member = M.physical →
      (∀ i, 0 < adaptedInfraredCutoff M.infrared 0
        (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i)))) →
      let Z := M.bulk.referenceNormalization
      let z j := Z (j + 1) / Z j - 1
      let x i := physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))
      ‖(∑ j ∈ Finset.range S.J, ∑ i, lastModeGridQuadraticLog M.infrared (Z j) (z j) j (ω i) (x i)) +
        2 * (∑ j ∈ Finset.range S.J, Complex.log (1 + M.torusHistory.z (j + 1))) -
        (rgTorusVolume T : ℂ) * M.quadraticBulkDensity‖ ≤ K * E * δ^2 := by
  obtain ⟨K₁, hK₁, hsmooth⟩ := LastModeMatchedDispersion.smoothGridLog_bulkError_le_of_matchedFamily
    F H b Vcap Scap hH hb hVcap
  obtain ⟨e₂, K₂, he₂, hK₂, hres⟩ := lastMode_residualGrid_bulkError_le_of_matchedFamily F hH hb hVcap
  obtain ⟨K₃, hK₃, N₃, hselect⟩ :=
    LastModeMatchedDispersion.selectedGridResidual_sum_le F H b hH hb
  refine ⟨min e₂ (1 / 4), K₃ + (K₁ + K₂), N₃, lt_min he₂ (by norm_num),
    by positivity, ?_⟩
  intro a β δ w Dk M hM hχ T y S hshape hN hlarge hvol hlo hhi E hE he hz hnear hmode hdist hshort hplateau ω hP hactive Z z x
  have hqtr : E * δ^2 ≤ 1 / 4 := he.trans (min_le_right _ _)
  have hhalf : E * δ^2 ≤ 1 / 2 := hqtr.trans (by norm_num)
  have hz' (j : ℕ) : |z j| ≤ E * δ^2 := by
    have heq : (z j : ℂ) = M.torusHistory.z (j + 1) := by
      change (↑(Z (j + 1) / Z j - 1) : ℂ) = (Z (j + 1) : ℂ) / (Z j : ℂ) - 1
      push_cast
      rfl
    simpa only [← heq, Complex.norm_real, Real.norm_eq_abs] using hz j
  have h₁ := hsmooth a M hM hχ T y S hshape hN hvol hlo hhi E hE hhalf hz
  have h₂ := hres a M hM hχ T hshape hN hvol y S.J hlo hhi (E * δ^2) (by positivity)
    (he.trans (min_le_left _ _)) hz'
  have h₃ := (hselect a M hM S hshape hlarge hlo
    (fun j _ => (hz j).trans hqtr) E hE (fun j _ => hz j)
    hnear hmode hdist hshort hplateau).2 ω hP hχ hactive
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let Γ := torusFirstStepModePeriodLattice T
  let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p (torusFirstStepOrientationCharacter y)⁻¹
  let t k := finiteVolumeBBFGridMomentum Γ τ k
  let grid₁ := ∑ j ∈ Finset.range S.J, ∑ k : FiniteVolumeBBFGrid Γ,
    lastModeGridSmoothLog M.infrared (z j) j (t k)
  let grid₂ := ∑ j ∈ Finset.range S.J, ∑ k : FiniteVolumeBBFGrid Γ,
    (lastModeGridQuadraticLog M.infrared (Z j) (z j) j k.1 (t k) -
      lastModeGridSmoothLog M.infrared (z j) j (t k))
  let grid := ∑ j ∈ Finset.range S.J, ∑ k : FiniteVolumeBBFGrid Γ,
    lastModeGridQuadraticLog M.infrared (Z j) (z j) j k.1 (t k)
  let cut := (∑ j ∈ Finset.range S.J, ∑ i,
      lastModeGridQuadraticLog M.infrared (Z j) (z j) j (ω i) (x i)) +
    2 * (∑ j ∈ Finset.range S.J, Complex.log (1 + M.torusHistory.z (j + 1)))
  let V : ℝ := rgTorusVolume T
  let pref : ℝ := V / (2 * Real.pi)^2
  let bulk₁ := ∑' j, ∑ ν : Fin 2, ∫ k : FourierTorus,
    lastModeGridSmoothLog M.infrared (z j) j
      (lastModeCenteredMomentum (k - rgFourierProjection (M.infrared.shell.p ν)))
  let bulk₂ := ∑' j, ∑ ν : Fin 2, ∫ k,
    lastModePeriodicLogResidual M.infrared (Z j) (z j) j ν k
  have hgrid : grid = grid₁ + grid₂ := by
    dsimp only [grid, grid₁, grid₂]
    simp only [Finset.sum_sub_distrib]
    abel
  have hbulk : (rgTorusVolume T : ℂ) * M.quadraticBulkDensity =
      (pref : ℂ) * bulk₁ + (pref : ℂ) * bulk₂ := by
    change (rgTorusVolume T : ℂ) * ((bulk₁ + bulk₂) / (((2 * Real.pi)^2 : ℝ) : ℂ)) = _
    dsimp only [pref, V]
    push_cast
    ring
  change ‖cut - (rgTorusVolume T : ℂ) * M.quadraticBulkDensity‖ ≤ _
  rw [hbulk, show cut - ((pref : ℂ) * bulk₁ + (pref : ℂ) * bulk₂) =
      (cut - grid) + ((grid₁ - (pref : ℂ) * bulk₁) + (grid₂ - (pref : ℂ) * bulk₂)) by rw [hgrid]; abel]
  change ‖cut - grid‖ ≤ K₃ * E * δ^2 at h₃
  change ‖grid₁ - (pref : ℂ) * bulk₁‖ ≤ K₁ * E * δ^2 at h₁
  change ‖grid₂ - (pref : ℂ) * bulk₂‖ ≤ K₂ * (E * δ^2) at h₂
  calc
    _ ≤ ‖cut - grid‖ + (‖grid₁ - (pref : ℂ) * bulk₁‖ +
        ‖grid₂ - (pref : ℂ) * bulk₂‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ K₃ * E * δ^2 + (K₁ * E * δ^2 + K₂ * (E * δ^2)) :=
      add_le_add h₃ (add_le_add h₁ h₂)
    _ = _ := by ring

/-- For the matched flow on the actual two-mode stopping history, the
quadratic logarithm with the two smooth deletions added back differs
from its volume times bulk density by order `E * δ²` (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]).
The estimate is uniform over the tori and twists of a fixed matching. -/
theorem LastModeMatchedDispersion.discardedQuadraticLog_bulkError_le_of_smallRatios
    (F : DressedDispersionSourceExactZeroFamily) (a : DressedSourceParameter F.s₀.1 F.bStar)
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (hM : M.physical = F.physicalSetup a)
    (hχ : M.infrared.shell.chi = M.physical.chi) {H b Vcap Scap : ℝ}
    (hH : 0 < H) (hb : 0 < b) (hVcap : 0 ≤ Vcap) :
    ∃ ε K : ℝ, ∃ N₀ : ℕ, 0 < ε ∧ 0 ≤ K ∧
      ∀ (T : RGTorusShape) (y : Fin 3 → ℂ) (S : LastModeMovingCoordinates T y),
      rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) → N₀ ≤ T.scale →
      (rgTorusVolume T : ℝ) ≤ Vcap * (T.scale : ℝ)^2 →
      b ≤ (T.scale : ℝ) * infraredScale M.infrared.shell S.J →
      (T.scale : ℝ) * infraredScale M.infrared.shell S.J ≤ Scap →
      ∀ E : ℝ, 0 ≤ E → E * δ^2 ≤ ε →
      (∀ j, ‖M.torusHistory.z (j + 1)‖ ≤ E * δ^2) →
      (∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
        (rgKasteleynModeShift T y) (rgFourierProjection (M.infrared.shell.p ν)) (S.mode ν)) →
      (∀ ν, rgFourierProjection (M.infrared.shell.p ν + S.q ν) = S.mode ν) →
      (∀ ν, ‖S.q ν‖ = dist (S.mode ν) (rgFourierProjection (M.infrared.shell.p ν))) →
      (∀ ν, ‖S.q ν‖ < Real.pi) →
      (∀ j ≤ S.J, ∀ ν, adaptedInfraredCutoff M.infrared j (S.q ν) = 1) →
      ∀ (ω : Fin S.discarded → Fin 2),
      sourceFastSetup S.family S.member = M.physical →
      (∀ i, 0 < adaptedInfraredCutoff M.infrared 0
        (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i)))) →
      let Z := M.bulk.referenceNormalization
      let z j := Z (j + 1) / Z j - 1
      let x i := physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))
      ‖(∑ j ∈ Finset.range S.J, ∑ i, lastModeGridQuadraticLog M.infrared (Z j) (z j) j (ω i) (x i)) +
        2 * (∑ j ∈ Finset.range S.J, Complex.log (1 + M.torusHistory.z (j + 1))) -
        (rgTorusVolume T : ℂ) * M.quadraticBulkDensity‖ ≤ K * E * δ^2 := by
  obtain ⟨ε, K, N₀, hε, hK, herror⟩ :=
    lastMode_discardedQuadraticLog_bulkError_le_of_matchedFamily F hH hb hVcap
  exact ⟨ε, K, N₀, hε, hK, herror a M hM hχ⟩

end TiltedIsing.Impl.Transfer
