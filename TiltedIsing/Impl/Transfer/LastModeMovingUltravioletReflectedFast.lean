-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletConjugateCharacter
public import TiltedIsing.Impl.Transfer.WitnessMovingSpatialCovariance
public import TiltedIsing.Impl.Transfer.WitnessMarkedTorusExpansion
import TiltedIsing.Impl.RG.InfraredCutoffReality
import TiltedIsing.Impl.RG.TorusFirstStepActualExternalSpatial
import Mathlib.Tactic

/-! # Conjugation of the moving fast covariance on the physical torus -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge MeasureTheory
open scoped ComplexConjugate

private theorem ultraviolet_movingFastCovarianceSymbol_reflect
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (k : ℝ × ℝ) :
    movingFastCovarianceSymbol (sourceFastSetup F z) (-k) =
      conj (movingFastCovarianceSymbol (sourceFastSetup F z) k) := by
  let P := sourceFastSetup F z
  have hμ : P.mu (-k) = conj (P.mu k) := by
    simpa only [P, sourceFastSetup, dressedDispersionSourceFamilySetup, Complex.star_def] using
      dressedSourceSetupAt_mu_conjugation F.toSmall.toSourceFamily.source
        F.toSmall.toSourceFamily.s₀ (F.toSmall.sourceParameter z).val _ k
  have hχ : physicalDispersionCutoff P (-k) = physicalDispersionCutoff P k :=
    F.physicalCutoff_even z k
  unfold movingFastCovarianceSymbol
  rw [show (sourceFastSetup F z).mu (-k) = _ from hμ,
    show physicalDispersionCutoff (sourceFastSetup F z) (-k) = _ from hχ]
  simp only [map_eq_zero]
  split_ifs <;> simp [P]

/-- The moving planar fast covariance is real at every lattice
displacement. Reflecting the integration variable conjugates both the
symbol and the Fourier character (§5.4.1 [`sec:infrared-scales`]; Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem lastMode_movingFastSpatialMatrixElement_conj
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (x : HexCoord) :
    conj (dressedSourceFastSpatialMatrixElement F z x) =
      dressedSourceFastSpatialMatrixElement F z x := by
  unfold dressedSourceFastSpatialMatrixElement
  rw [map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj, ← integral_neg_eq_self
    (dressedSourceFastCoefficientIntegrand F z x)]
  congr 1
  apply integral_congr_ae
  filter_upwards with k
  have hk : -k ∈ physicalMomentumFundamentalSquare ↔ k ∈ physicalMomentumFundamentalSquare := by
    simp only [physicalMomentumFundamentalSquare, Set.mem_prod, Set.mem_Icc, Prod.fst_neg,
      Prod.snd_neg, neg_le_neg_iff, neg_le]
    tauto
  unfold dressedSourceFastCoefficientIntegrand
  by_cases h : k ∈ physicalMomentumFundamentalSquare
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hk.mpr h), map_mul,
      ultraviolet_movingFastCovarianceSymbol_reflect]
    congr 1
    rw [physicalMomentumCharacter, physicalMomentumCharacter, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_I]; ring
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hk.mp h), map_zero]

private theorem ultraviolet_localImage_conj
    {T : RGTorusShape} (y : Fin 3 → ℂ)
    (h₀ : y 0 = 1) (h₁ : ‖y 1‖ = 1) (h₂ : ‖y 2‖ = 1)
    (f : HexCoord → ℂ) (hf : ∀ r, conj (f r) = f r)
    (value : (Fin 3 → ℂ) → (HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ)
    (himage : ∀ z r, let Γ := torusFirstStepModePeriodLattice T
      let η := torusFirstStepOrientationCharacter z
      η r * value z (r : HexCoord ⧸ Γ) =
        firstStepTwistedImageSum Γ (η⁻¹.compAddMonoidHom Γ.subtype) f r)
    (x : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    value (fun i => conj (y i)) x = conj (value y x) := by
  let Γ := torusFirstStepModePeriodLattice T
  let η := torusFirstStepOrientationCharacter y
  have hη (r : HexCoord) : conj (η r) = (η r)⁻¹ :=
    (Complex.inv_eq_conj (torusFirstStepOrientationCharacter_norm y r)).symm
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective Γ x
  have h := himage y r
  have h' := himage (fun i => conj (y i)) r
  dsimp only at h h'
  rw [lastMode_ultravioletOrientationCharacter_conj y h₀ h₁ h₂, inv_inv] at h'
  have him : firstStepTwistedImageSum Γ (η.compAddMonoidHom Γ.subtype) f r =
      conj (firstStepTwistedImageSum Γ (η⁻¹.compAddMonoidHom Γ.subtype) f r) := by
    rw [firstStepTwistedImageSum, firstStepTwistedImageSum, Complex.conj_tsum]
    apply tsum_congr
    intro γ
    simp only [AddChar.compAddMonoidHom_apply, AddSubgroup.subtype_apply, AddChar.inv_apply',
      map_mul, map_inv₀, hη, inv_inv, hf]
  rw [him, ← h, map_mul, hη, AddChar.inv_apply'] at h'
  exact mul_left_cancel₀ (inv_ne_zero (η.val_isUnit r).ne_zero) h'

/-- Inverting the character conjugates the actual moving fast quotient
covariance at the same displacement, including the lift phase. The
image formula also covers Brillouin boundary modes (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem lastMode_movingFastQuotient_conj
    {T : RGTorusShape} (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (y : Fin 3 → ℂ) (h₀ : y 0 = 1) (h₁ : ‖y 1‖ = 1) (h₂ : ‖y 2‖ = 1)
    (x : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    witnessMovingFastQuotient F z (fun i => conj (y i)) x =
      conj (witnessMovingFastQuotient F z y x) :=
  ultraviolet_localImage_conj y h₀ h₁ h₂
    (dressedSourceFastSpatialMatrixElement F z) (lastMode_movingFastSpatialMatrixElement_conj F z)
    (witnessMovingFastQuotient F z) (witnessMovingFastQuotient_eq_localImageSum F z) x

/-- The actual external convolution lines at the prescribed first-step
profile conjugate with the physical character, for both multipliers
(the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem lastMode_actualExternalQuotientValue_conj
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (hprofile : cut.profile = firstParametersProfile)
    (y : Fin 3 → ℂ) (h₀ : y 0 = 1) (h₁ : ‖y 1‖ = 1) (h₂ : ‖y 2‖ = 1)
    (j : Fin 2) (x : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    torusFirstStepActualExternalQuotientValue cut (fun i => conj (y i)) j x =
      conj (torusFirstStepActualExternalQuotientValue cut y j x) := by
  refine ultraviolet_localImage_conj y h₀ h₁ h₂
    (firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) j)
    ?_ (fun z => torusFirstStepActualExternalQuotientValue cut z j) ?_ x
  · apply firstIntegrationExternalKernel_real
    intro q
    simp [hprofile, firstParametersProfile, infraredExternalCutoffProfile_even]
  · exact fun z => torusFirstStep_actualExternal_eq_localImageSum cut z j

/-- The signed ordinary pattern coefficient conjugates with the physical
character, since the underlying coefficient and the patch sign are real
(Theorem 5.15 [`thm:torus-first-step`]). -/
theorem lastMode_witnessOrdinaryCoef_conj
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (P : RGTorusPattern T) :
    witnessOrdinaryCoef D β ξ hT w (fun i => conj (y i)) P =
      conj (witnessOrdinaryCoef D β ξ hT w y P) := by
  simp only [witnessOrdinaryCoef, torusFirstTreesPatchInputSign, rgTorusLabelledCoefficient,
    map_mul, map_pow, map_neg, map_one, Complex.conj_ofReal, map_prod, rgBerezinEdgeCoefficient]
  congr 2
  apply Finset.prod_congr rfl
  intro e _
  congr 1
  unfold rgBerezinLiquidEdgeWeight
  split_ifs <;> exact (Complex.conj_ofReal _).symm

/-- The actual fast covariance in signed physical site coordinates
conjugates entrywise with the physical character. The site positions
and the matrix order are fixed (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem lastMode_movingPhysicalSiteCovariance_conj
    (T : RGTorusShape) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (y : Fin 3 → ℂ) (h₀ : y 0 = 1) (h₁ : ‖y 1‖ = 1) (h₂ : ‖y 2‖ = 1) :
    witnessMovingPhysicalSiteCovariance T F z (fun i => conj (y i)) =
      (witnessMovingPhysicalSiteCovariance T F z y).map conj := by
  let y' (i : Fin 3) := conj (y i)
  have h := (torusFirstStepOrientationCharacter_generators y h₀ h₁ h₂).2
  have h' := (torusFirstStepOrientationCharacter_generators y'
    (by simp [y', h₀]) (by simpa [y'] using h₁) (by simpa [y'] using h₂)).2
  have hg : torusFirstStepModeGauge y' = conj (torusFirstStepModeGauge y) := by
    rw [show y' 0 = 1 by simp [y', h₀], mul_one,
      lastMode_ultravioletOrientationCharacter_conj y h₀ h₁ h₂, AddChar.inv_apply'] at h'
    rw [← h', Complex.inv_eq_conj (torusFirstStepOrientationCharacter_norm y (0, 1)),
      h, h₀, mul_one]
  ext i j
  simp only [witnessMovingPhysicalSiteCovariance, Matrix.of_apply, Matrix.map_apply, map_mul]
  rw [show torusFirstStepModeGauge (fun i => conj (y i)) = _ from hg,
    lastMode_movingFastQuotient_conj F z y h₀ h₁ h₂]

end TiltedIsing.Impl.Transfer
