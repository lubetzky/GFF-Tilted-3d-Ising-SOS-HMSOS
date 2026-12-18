-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.OneInsertionRgLastMode
public import TiltedIsing.Impl.Transfer.DeletedDeterminantUniformComparison

/-! # Deleted determinant for the selected zero-source modes -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter Lozenge RG Dimers Grassmann
open scoped Topology FirstSourceGaussianBanach

/-- The action field follows from bounds on the three coefficients of the
same zero-source readout. The basis norms are kept explicit, so no norm
normalization of the Grassmann algebra is assumed (eq. (5.44) [`eq:last-mode-bounds`]). -/
theorem oneInsertionRg_actionBound_of_coefficients
    {T : RGTorusShape} {y : Fin 3 → ℂ} {Dk : FourierTorus → ℂ}
    {Δ Z₀ : ℂ} {ρ : ℝ} (data : WitnessLastModeZeroSource T y Dk Δ Z₀ ρ)
    (aPlus aMinus v : ℂ) (B : ℝ)
    (haction : data.action = aPlus • pair (n := 2) 0 0 + aMinus • pair (n := 2) 1 1 +
      v • (pair (n := 2) 0 0 * pair (n := 2) 1 1))
    (hp : ‖aPlus‖ ≤ B) (hm : ‖aMinus‖ ≤ B) (hv : ‖v‖ ≤ B) :
    ‖data.action‖ ≤ B * (‖pair (n := 2) 0 0‖ + ‖pair (n := 2) 1 1‖ + ‖pair (n := 2) 0 0 * pair (n := 2) 1 1‖) := by
  rw [haction]
  calc
    _ ≤ (‖aPlus • pair (n := 2) 0 0‖ + ‖aMinus • pair (n := 2) 1 1‖) +
        ‖v • (pair (n := 2) 0 0 * pair (n := 2) 1 1)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
    _ ≤ (B * ‖pair (n := 2) 0 0‖ + B * ‖pair (n := 2) 1 1‖) +
        B * ‖pair (n := 2) 0 0 * pair (n := 2) 1 1‖ := by
      refine add_le_add (add_le_add ?_ ?_) ?_
      · exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
      · exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
      · exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
    _ = _ := by ring

/-- The uniform dressed determinant comparison applies to the two modes of
any zero-source readout whose zeros are the dressed dispersion centers.
The constant and size threshold are uniform in the dressed parameter and in
all allowed torus shapes and twists (Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem oneInsertionRg_dressedDeletedDeterminant_of_zeroSource
    (F : DressedDispersionSourceExactZeroFamily) (H : ℝ) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ (z : DressedSourceParameter F.s₀.1 F.bStar) (T : RGTorusShape),
      rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
      ∀ (y : Fin 3 → ℂ) (Δ Z₀ : ℂ) (ρ : ℝ)
        (data : WitnessLastModeZeroSource T y
          (rgDressedFourierDispersion (F.physicalSetup z)) Δ Z₀ ρ),
      data.plusZero = rgFourierProjection (physicalDispersionPlusCenter (F.physicalSetup z)) →
      data.minusZero = rgFourierProjection (physicalDispersionMinusCenter (F.physicalSetup z)) →
      let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
        (rgDressedFourierDispersion (F.physicalSetup z)) data.plusMode data.minusMode
      let S := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T *
        dispersionPressure (rgDressedFourierDispersion (F.physicalSetup z)))
      C⁻¹ * S ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ C * S := by
  obtain ⟨C, hC, N₀, hdet⟩ := rgDressedDeletedDeterminant_comparison_uniform F H hH
  refine ⟨C, hC, N₀, ?_⟩
  intro z T hT hN y Δ Z₀ ρ data hp hm
  have hk₁ := data.plusMode_nearest
  have hk₂ := data.minusMode_nearest
  rw [hp] at hk₁
  rw [hm] at hk₂
  have hs : rgTorusShapeNorm (rgKasteleynModeTorus T) ≤ H :=
    (rgKasteleynModeTorus_shapeNorm T).trans_le hT
  have h := hdet z (rgKasteleynModeTorus T) hs hN (rgKasteleynModeShift T y)
    data.plusMode data.minusMode hk₁ hk₂
  have hv : rgTorusVolume (rgKasteleynModeTorus T) = rgTorusVolume T :=
    rgKasteleynModeBasis_volume T.basis
  dsimp only at h
  rw [hv] at h
  exact h

/-- The determinant field for a dressed dispersion needs no convention for
which zero is called plus: the two selected zeros may be interchanged.
The constants are uniform in the matched parameter (Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem oneInsertionRg_dressedDeletedDeterminant_of_actualZeros
    (F : DressedDispersionSourceExactZeroFamily) (H : ℝ) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ (z : DressedSourceParameter F.s₀.1 F.bStar) (T : RGTorusShape),
      rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
      ∀ (y : Fin 3 → ℂ) (Δ Z₀ : ℂ) (ρ : ℝ)
        (data : WitnessLastModeZeroSource T y
          (rgDressedFourierDispersion (F.physicalSetup z)) Δ Z₀ ρ),
      let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
        (rgDressedFourierDispersion (F.physicalSetup z)) data.plusMode data.minusMode
      let S := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T *
        dispersionPressure (rgDressedFourierDispersion (F.physicalSetup z)))
      C⁻¹ * S ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ C * S := by
  obtain ⟨C, hC, N₀, hdet⟩ := rgDressedDeletedDeterminant_comparison_uniform F H hH
  refine ⟨C, hC, N₀, ?_⟩
  intro z T hT hN y Δ Z₀ ρ data
  let D := rgDressedFourierDispersion (F.physicalSetup z)
  let p₁ := rgFourierProjection (physicalDispersionPlusCenter (F.physicalSetup z))
  let p₂ := rgFourierProjection (physicalDispersionMinusCenter (F.physicalSetup z))
  obtain ⟨δ, hδ, hseparation⟩ := rgDressedFourierDispersion_centers_separated F
  have hsep : p₁ ≠ p₂ := by
    intro heq
    have h := hseparation z
    change δ ≤ dist p₁ p₂ at h
    rw [heq, dist_self] at h
    linarith
  have hz (k : FourierTorus) : D k = 0 ↔ k = p₁ ∨ k = p₂ :=
    rgDressedFourierDispersion_zero_iff F z k
  have hp := (hz data.plusZero).mp ((data.zeros _).mpr (Or.inl rfl))
  have hm := (hz data.minusZero).mp ((data.zeros _).mpr (Or.inr rfl))
  have hdistinct : data.plusZero ≠ data.minusZero := by
    intro heq
    have h₁ := (data.zeros p₁).mp ((hz _).mpr (Or.inl rfl))
    have h₂ := (data.zeros p₂).mp ((hz _).mpr (Or.inr rfl))
    rw [← heq, or_self] at h₁ h₂
    exact hsep (h₁.trans h₂.symm)
  have hs : rgTorusShapeNorm (rgKasteleynModeTorus T) ≤ H :=
    (rgKasteleynModeTorus_shapeNorm T).trans_le hT
  have hv : rgTorusVolume (rgKasteleynModeTorus T) = rgTorusVolume T :=
    rgKasteleynModeBasis_volume T.basis
  have hgrid (u v : FourierTorus)
      (hu : IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y) p₁ u)
      (hv' : IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y) p₂ v) :
      let S := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T * dispersionPressure D)
      let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y) D u v
      C⁻¹ * S ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ C * S := by
    have h := hdet z (rgKasteleynModeTorus T) hs hN (rgKasteleynModeShift T y) u v hu hv'
    dsimp only at h ⊢
    rw [hv] at h
    exact h
  rcases hp with hp | hp <;> rcases hm with hm | hm
  · exact (hdistinct (hp.trans hm.symm)).elim
  · exact hgrid data.plusMode data.minusMode (hp ▸ data.plusMode_nearest) (hm ▸ data.minusMode_nearest)
  · have h := hgrid data.minusMode data.plusMode (hm ▸ data.minusMode_nearest) (hp ▸ data.plusMode_nearest)
    dsimp only at h ⊢
    have he : deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y) D data.minusMode data.plusMode =
        deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y) D data.plusMode data.minusMode := by
      simp only [deletedDeterminant]
      rw [Finset.pair_comm]
    rw [he] at h
    exact h
  · exact (hdistinct (hp.trans hm.symm)).elim

set_option backward.isDefEq.respectTransparency false in
/-- The five shared obligations at one actual torus and character. The datum
is common to the zero-source and insertion readouts (Proposition 5.37 [`prop:last-mode-source-formula`]; Lemma 5.38 [`lem:deleted-determinant-comparison`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). This is a proof-input bundle. -/
structure OneInsertionRgActualInputs
    {Ξ : Type} [TopologicalSpace Ξ] (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : RGAdmissible Ξ) (Dsp : RgDispersionFamily Ξ) (Δ : RgBulkScalarFamily Ξ)
    (cutOf : RgCutoffFamily Ξ) (a c ρ M Cdet Cmark Cflow κ : ℝ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ D.tori)
    (w : NormalizedLiquidWeight) (y : Fin 3 → ℂ)
    (data : WitnessLastModeZeroSource T y (Dsp β ξ w.toLiquidHoneycombWeights)
      (Δ β ξ w.toLiquidHoneycombWeights)
      (firstIntegratedInsertionBerezin D β ξ T hT
        (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y 1) ρ)
    (A : ℕ → E →L[ℂ] E) (η : ℝ) : Prop where
  zeroSource : Nonempty (WitnessLastModeZeroSource T y (Dsp β ξ w.toLiquidHoneycombWeights)
    (Δ β ξ w.toLiquidHoneycombWeights)
    (firstIntegratedInsertionBerezin D β ξ T hT
      (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y 1) ρ)
  action : ‖data.action‖ ≤ M
  determinant :
    let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      (Dsp β ξ w.toLiquidHoneycombWeights) data.plusMode data.minusMode
    let S := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T *
      dispersionPressure (Dsp β ξ w.toLiquidHoneycombWeights))
    Cdet⁻¹ * S ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ Cdet * S
  endpointFlow : ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (q : ℝ)
    (Q : Algebra (Fintype.card (TorusFirstTreesSlowModeIndex T
      (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y))),
    HasBalancedSingleInsertionRepresentative (cutOf β ξ T w.toLiquidHoneycombWeights y) y a c x Q q →
    ∃ (Γ force : ℕ → E) (scalar : ℕ → ℂ), WitnessEndpointFlowBounds A Γ force scalar η Cflow q
  lastMode : ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (q : ℝ)
    (Q : Algebra (Fintype.card (TorusFirstTreesSlowModeIndex T
      (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y))),
    HasBalancedSingleInsertionRepresentative (cutOf β ξ T w.toLiquidHoneycombWeights y) y a c x Q q →
    ∃ Cq : ℂ, ∃ Rq : Algebra 2,
      firstIntegratedInsertionBerezin D β ξ T hT (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y Q =
        data.prefactor * berezin 2 (NormedSpace.exp data.action * (algebraMap ℂ (Algebra 2) Cq + Rq)) ∧
      ‖Cq‖ ≤ Cmark * q ∧ witnessLastModeAlgebraMass Rq ≤ Cmark * q * (T.scale : ℝ)^(-κ) ∧
      (∀ U : Finset (Fin 4), (monomialBasis 2).coord U Rq ≠ 0 → U.card = 2 ∨ U.card = 4)

/-- Uniform family of actual-data obligations, with one common datum per
 torus and character. -/
def OneInsertionRgActualFamilyInputs
    {Ξ : Type} [TopologicalSpace Ξ] (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : RGAdmissible Ξ) (K : Set NormalizedLiquidWeight)
    (Dsp : RgDispersionFamily Ξ) (Δ : RgBulkScalarFamily Ξ)
    (cutOf : RgCutoffFamily Ξ) (a c ρ M Cdet Cmark Cflow κ : ℝ) : Prop :=
  ∀ᶠ β : ℝ in atTop, β ∈ D.betaRange → ∃ N : ℕ,
    ∀ (ξ : Ξ), ξ ∈ D.parameterRange → ∀ (T : RGTorusShape) (hT : T ∈ D.tori),
    N ≤ (T.scale : ℕ) → ∀ w ∈ K, ∀ (y : Fin 3 → ℂ), IsUnitTwist y →
    ∃ data : WitnessLastModeZeroSource T y (Dsp β ξ w.toLiquidHoneycombWeights)
      (Δ β ξ w.toLiquidHoneycombWeights)
      (firstIntegratedInsertionBerezin D β ξ T hT
        (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y 1) ρ,
    ∃ (A : ℕ → E →L[ℂ] E) (η : ℝ),
      OneInsertionRgActualInputs E D Dsp Δ cutOf a c ρ M Cdet Cmark Cflow κ β ξ T hT w y data A η

set_option backward.isDefEq.respectTransparency false in
/-- The actual-data obligations imply the conditional unnormalized insertion bound. -/
theorem oneInsertionRgBound_of_actualInputs
    {Ξ : Type} [TopologicalSpace Ξ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : RGAdmissible Ξ) (K : Set NormalizedLiquidWeight)
    (Dsp : RgDispersionFamily Ξ) (Δ : RgBulkScalarFamily Ξ)
    (cutOf : RgCutoffFamily Ξ) (a c ρ M Cdet Cmark Cflow κ : ℝ)
    (hc : 0 < c) (hCdet : 0 < Cdet) (hCmark : 0 ≤ Cmark) (hκ : 0 ≤ κ)
    (h : OneInsertionRgActualFamilyInputs E D K Dsp Δ cutOf a c ρ M Cdet Cmark Cflow κ) :
    OneInsertionRgBound D K Dsp Δ cutOf a c := by
  apply oneInsertionRgBound_of_endpointFlow_and_torusLastMode (E := E) D K Dsp Δ cutOf
    a c ρ M Cdet Cmark Cflow κ hc hCdet hCmark hκ
  filter_upwards [h] with β hβ hβmem
  obtain ⟨N, hN⟩ := hβ hβmem
  refine ⟨N, ?_⟩
  intro ξ hξ T hT hNT w hw y hy
  obtain ⟨data, A, η, inputs⟩ := hN ξ hξ T hT hNT w hw y hy
  refine ⟨data, A, η, inputs.action, inputs.determinant, ?_⟩
  intro x q Q hQ
  obtain ⟨Γ, force, scalar, hflow⟩ := inputs.endpointFlow x q Q hQ
  exact ⟨Γ, force, scalar, hflow, fun _ => inputs.lastMode x q Q hQ⟩

end TiltedIsing.Impl.Transfer
