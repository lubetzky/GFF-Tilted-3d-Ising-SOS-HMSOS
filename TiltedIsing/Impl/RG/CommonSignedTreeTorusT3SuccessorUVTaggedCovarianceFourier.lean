-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedImageTransport
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVNativeMultiplier
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeLongRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteFourier
import Mathlib.Tactic

/-! # Fourier character readout of the tagged native covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51
open scoped InnerProductSpace

/-- At every compensator value the absorbed part uses the original
physical site gauge. The plateau is required only where the
unabsorbed diagonal is nonzero. -/
theorem uvTaggedSiteCovariance_eq_fourier_of_plateau
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (z : ℂ)
    (hslow : ∀ i, physicalTorusUVIntegratedDiagonal G O 0 i ≠ 0 →
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    (b w : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    let n : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let x := torusFirstStepModeQuotientEquiv T
      (rgBerezinCoordinateIndex T b - rgBerezinCoordinateIndex T w)
    let g i := physicalTorusUVIntegratedDiagonal G O 0 i / uvTaggedImageDenominator G S O z i
    uvTaggedSiteCovariance G S O cut r G.sites z b w =
      witnessMovingPhysicalSiteCovariance T S.family S.member G.twist b w +
        torusFirstStepModeGauge G.twist * n⁻¹ * ∑ i, g i * (G.grid i).2 x := by
  classical
  intro n x g
  let f := lastModeFourierNormalization T
  have hf : f ≠ 0 := by
    unfold f lastModeFourierNormalization
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
  let m := torusFirstStepModeQuotientEquiv T
  let X j := m (rgBerezinCoordinateIndex T j)
  let E := physicalTorusUVSiteLift cut G.twist r G.sites
  let D := (firstBulkDualGeneratorMap G.modes).comp
    (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
      (r * Real.sqrt cut.cutoff.d.val) G.sites G.grid (movingNativeChart O).shell.p)
  let C := torusFirstStepGeneratorColorEquiv G.modes
  let B i := (C (D (E (blackVector b)))).1 i
  let W i := (C (D (E (whiteVector w)))).2 i
  change _ + ∑ a, ∑ i, B a * Matrix.diagonal g a i * W i = _
  congr 1
  have hdiag (a : Fin G.modes) : (∑ i, B a * Matrix.diagonal g a i * W i) =
      B a * g a * W a := by
    rw [Finset.sum_eq_single a]
    · rw [Matrix.diagonal_apply_eq]
    · intro i _ hi
      simp [Matrix.diagonal_apply_ne _ hi.symm]
    · simp
  simp_rw [hdiag, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hz : physicalTorusUVIntegratedDiagonal G O 0 i = 0
  · simp [g, hz]
  obtain ⟨hb, hw⟩ := physicalTorusUVDualGrid_site G cut r hr
    (movingNativeChart O).shell.p hsep i (hslow i hz) b w
  change B i = -(f⁻¹ * torusFirstStepModeGauge G.twist) * (G.grid i).2 (X b) at hb
  change W i = -(f * n⁻¹) * (G.grid i).2 (-(X w)) at hw
  rw [hb, hw, show x = X b + -(X w) from by simp [x, X, m, sub_eq_add_neg], AddChar.map_add_eq_mul]
  field_simp [hf]

/-- The sampled multiplier of the tagged native covariance in the
original Berezin character. Its bare fast term is independent of the
compensator variable. -/
@[expose] noncomputable def uvTaggedNativeFastSample
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (z : ℂ)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) : ℂ :=
  movingFastCovarianceSymbol (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum G.twist η) +
    ∑ w : Fin 2, let i := G.grid.symm (w,η⁻¹)
      physicalTorusUVIntegratedDiagonal G O 0 i / uvTaggedImageDenominator G S O z i

/-- The tagged covariance uses the sampled multiplier on the original
character grid without a second flavour multiplicity. -/
theorem uvTaggedSiteCovariance_eq_nativeFourier_of_plateau
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (z : ℂ)
    (hslow : ∀ i, physicalTorusUVIntegratedDiagonal G O 0 i ≠ 0 →
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    (b w : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    let N : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let x := torusFirstStepModeQuotientEquiv T
      (rgBerezinCoordinateIndex T b - rgBerezinCoordinateIndex T w)
    uvTaggedSiteCovariance G S O cut r G.sites z b w =
      torusFirstStepModeGauge G.twist * N⁻¹ *
        ∑ η, uvTaggedNativeFastSample G S O z η * η (-x) := by
  classical
  intro N x
  rw [uvTaggedSiteCovariance_eq_fourier_of_plateau G S O cut r hr hsep z hslow b w]
  let g i := physicalTorusUVIntegratedDiagonal G O 0 i / uvTaggedImageDenominator G S O z i
  let P := sourceFastSetup S.family S.member
  let Γ := torusFirstStepModePeriodLattice T
  let C : AddChar (HexCoord ⧸ Γ) ℂ → ℂ :=
    fun η => movingFastCovarianceSymbol P (torusFirstStepActualModeMomentum G.twist η)
  let gauge := torusFirstStepModeGauge G.twist
  change gauge * (N⁻¹ * ∑ i, C ((torusFirstStepCharacterModeIndex T).symm i) *
      (torusFirstStepCharacterModeIndex T).symm i (-x)) +
    gauge * N⁻¹ * (∑ i, g i * (G.grid i).2 x) = gauge * N⁻¹ * _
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
  exact Finset.sum_congr rfl fun _ _ => (add_mul _ _ _).symm

/-- At the physical compensator value the sampled multiplier is the
original native fast symbol. -/
theorem uvTaggedNativeFastSample_one
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    uvTaggedNativeFastSample G S O 1 η =
      physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O 0
        (torusFirstStepActualModeMomentum G.twist η) := by
  simpa only [uvTaggedNativeFastSample, uvTaggedImageDenominator, physicalTorusUVJetFactor,
    one_mul] using physicalTorusUVOriginalCharacter_eq_nativeFastSymbol G S O hO 0 η

/-- A normalized spectral bound at one compensator value gives a
Gram realization of the actual tagged native covariance at that value.
The covariance keeps the site gauge and its original Berezin indices. -/
theorem uvTaggedSiteCovariance_gram_of_spectralMass
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (z : ℂ)
    (hslow : ∀ i, physicalTorusUVIntegratedDiagonal G O 0 i ≠ 0 →
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    (B : ℝ) (hB : 0 ≤ B) :
    let Γ := torusFirstStepModePeriodLattice T
    let H := EuclideanSpace ℂ (AddChar (HexCoord ⧸ Γ) ℂ)
    let N := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let m := uvTaggedNativeFastSample G S O z
    let C := uvTaggedSiteCovariance G S O cut r G.sites z
    (N : ℝ)⁻¹ * (∑ χ : AddChar (HexCoord ⧸ Γ) ℂ, ‖m χ‖) ≤ B →
    ∃ U V : Fin N → H,
      (∀ a b, C a b = ⟪U a,V b⟫_ℂ) ∧
      (∀ a, ‖U a‖ ≤ Real.sqrt B) ∧ ∀ b, ‖V b‖ ≤ Real.sqrt B := by
  classical
  intro Γ H N m C hmass
  let Q := HexCoord ⧸ Γ
  let x (i : Fin N) := torusFirstStepModeQuotientEquiv T (rgBerezinCoordinateIndex T i)
  let φ := torusFirstStepModeGauge G.twist
  let a (i : Fin N) (χ : AddChar Q ℂ) := φ * χ (-x i)
  let b (i : Fin N) (χ : AddChar Q ℂ) := χ (x i)
  have hφ : ‖φ‖ = 1 := by
    unfold φ torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using (Complex.norm_exp_I_mul_ofReal (-(G.twist 2).arg))
  have ha (i : Fin N) (χ : AddChar Q ℂ) : ‖a i χ‖ ≤ 1 := by
    simp only [a, norm_mul, hφ, χ.norm_apply, mul_one, le_rfl]
  have hb (i : Fin N) (χ : AddChar Q ℂ) : ‖b i χ‖ ≤ 1 := (χ.norm_apply _).le
  obtain ⟨U,V,hUV,hU,hV⟩ := finiteSpectral_gram_of_mass (N : ℝ)⁻¹ B
    (inv_nonneg.mpr (Nat.cast_nonneg _)) hB m a b (fun _ => 1) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => zero_le_one) (fun i χ _ => ha i χ) (fun i χ _ => hb i χ) hmass
  refine ⟨U,V,?_,fun i => by simpa using hU i,fun i => by simpa using hV i⟩
  intro i j'
  have hval : C i j' = φ * (N : ℂ)⁻¹ * ∑ χ : AddChar Q ℂ, m χ * χ (-(x i-x j')) := by
    have h := uvTaggedSiteCovariance_eq_nativeFourier_of_plateau G S O cut r hr hsep z hslow i j'
    simpa only [C, φ, N, m, x, map_sub] using h
  rw [hval, ← hUV, Complex.ofReal_inv, Complex.ofReal_natCast,
    mul_comm φ ((N : ℂ)⁻¹), mul_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro χ _
  rw [neg_sub, show x j' - x i = -x i + x j' by abel, AddChar.map_add_eq_mul]
  simp only [a, b]
  ring

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
