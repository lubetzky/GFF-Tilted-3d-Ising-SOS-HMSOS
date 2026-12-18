-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesActualConvolution
public import TiltedIsing.Impl.RG.TorusFirstTreesQuotientGeometry
public import TiltedIsing.Impl.RG.TorusFirstTreesKernelCriterion
import Mathlib.Tactic

/-! # Physical distances in the Kasteleyn grid coordinates

The actual site-to-mode map reflects one lattice coordinate. Its image
period lattice must also be used when applying the twisted-grid estimates
to a physical torus (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped BigOperators ENNReal

/-- A lift in physical coordinates projects to its reflected lift in
the actual Kasteleyn quotient. -/
theorem torusFirstStepModeQuotientEquiv_mk (T : RGTorusShape) (x : HexCoord) :
    torusFirstStepModeQuotientEquiv T (x : HexCoord ⧸ rgPeriodLattice T.basis) =
      (torusFirstStepModeCoordinates x : HexCoord ⧸ torusFirstStepModePeriodLattice T) :=
  rfl

private theorem modeCoordinates_radius (x : HexCoord) :
    momentumNorm (((torusFirstStepModeCoordinates x).1 : ℝ),
        ((torusFirstStepModeCoordinates x).2 : ℝ)) =
      momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) := by
  simp [torusFirstStepModeCoordinates, momentumNorm]

/-- The distance obtained by minimizing over the actual Fourier lifts is
exactly the physical torus distance. -/
theorem torusFirstStep_modeDistance_eq (T : RGTorusShape)
    (q : HexCoord ⧸ rgPeriodLattice T.basis) :
    infraredTorusDistance (torusFirstStepModePeriodLattice T)
        (torusFirstStepModeQuotientEquiv T q) =
      infraredTorusDistance (rgPeriodLattice T.basis) q := by
  let e := torusFirstStepModeQuotientEquiv T
  let R := torusFirstStepModeCoordinates
  apply le_antisymm
  · obtain ⟨x, hx, hmin⟩ := infraredTorusDistance_attained (rgPeriodLattice T.basis) q
    rw [hmin, ← modeCoordinates_radius x, ← hx, torusFirstStepModeQuotientEquiv_mk]
    exact infraredTorusDistance_le_lift _ (R x)
  · obtain ⟨x, hx, hmin⟩ :=
      infraredTorusDistance_attained (torusFirstStepModePeriodLattice T) (e q)
    have hy : (R.symm x : HexCoord ⧸ rgPeriodLattice T.basis) = q := by
      apply e.injective
      change torusFirstStepModeQuotientEquiv T _ = _
      rw [torusFirstStepModeQuotientEquiv_mk, R.apply_symm_apply]
      exact hx
    change _ ≤ infraredTorusDistance (torusFirstStepModePeriodLattice T) (e q)
    rw [hmin, ← hy]
    exact (infraredTorusDistance_le_lift _ (R.symm x)).trans_eq (by
      have h := (modeCoordinates_radius (R.symm x)).symm
      change _ = momentumNorm (((R (R.symm x)).1 : ℝ), ((R (R.symm x)).2 : ℝ)) at h
      rwa [R.apply_symm_apply] at h)

/-- Spatial costs between physical endpoints are preserved on the actual
mode lattice. The map acts on positions and keeps the two colour labels. -/
theorem torusFirstStep_modeEdgeCost_eq (T : RGTorusShape)
    (x y : HexCoord ⧸ rgPeriodLattice T.basis) :
    torusFirstTreesQuotientEdgeCost (torusFirstStepModePeriodLattice T)
        (torusFirstStepModeQuotientEquiv T x) (torusFirstStepModeQuotientEquiv T y) =
      torusFirstTreesQuotientEdgeCost (rgPeriodLattice T.basis) x y := by
  unfold torusFirstTreesQuotientEdgeCost
  rw [← map_sub, torusFirstStep_modeDistance_eq]

/-- The plane wave of the signed momentum used by the actual convolution
carries the physical orientation phase and the inverse quotient character.
The sign is the one in the eigenvalue of the actual Berezin kernel. -/
theorem torusFirstStep_actualMode_planeWave {T : RGTorusShape}
    (y : Fin 3 → ℂ) (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ)
    (x : HexCoord) :
    Complex.exp (Complex.I *
      (momentumPairing (torusFirstStepActualModeMomentum y η) (x.1, x.2) : ℂ)) =
      torusFirstStepOrientationCharacter y x *
        η (-(x : HexCoord ⧸ torusFirstStepModePeriodLattice T)) := by
  let Γ := torusFirstStepModePeriodLattice T
  let τ := torusFirstStepOrientationCharacter y
  let α := infraredShiftedCharacter Γ τ η
  have hα (z : HexCoord) : ‖α z‖ = 1 := by
    simp only [α, infraredShiftedCharacter, AddChar.div_apply, AddChar.compAddMonoidHom_apply,
      map_neg, norm_mul, η.norm_apply, mul_one]
    exact torusFirstStepOrientationCharacter_norm y z
  have hm := (infraredCharacterMomentum_apply α hα x).symm
  calc
    _ = Complex.exp (-Complex.I *
      (momentumPairing (infraredCharacterMomentum α) (x.1, x.2) : ℂ)) := by
      congr 1
      change Complex.I * (momentumPairing (-infraredCharacterMomentum α) (x.1, x.2) : ℂ) = _
      simp [momentumPairing]
      ring
    _ = α x := hm
    _ = _ := by
      change τ x * η ((QuotientAddGroup.mk' Γ) (-x)) = _
      rw [map_neg]
      rfl

/-- In a local chart the actual fast diagonal eigenvalues give a spatial
Fourier sum with the orientation character as its change-of-gauge factor.
The inverse-volume normalization is the one of the finite Fourier basis. -/
theorem torusFirstStep_actualFastChartCovariance_eq {T : RGTorusShape}
    (cutoff : FirstIntegrationCutoff) (y : Fin 3 → ℂ) (x : HexCoord) :
    let Γ := torusFirstStepModePeriodLattice T
    let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let I := torusFirstStepCharacterModeIndex T
    (n : ℂ)⁻¹ * (∑ η : AddChar (HexCoord ⧸ Γ) ℂ,
        firstIntegrationFastMultiplier cutoff (torusFirstStepActualModeMomentum y η) *
          Complex.exp (Complex.I *
            (momentumPairing (torusFirstStepActualModeMomentum y η) (x.1, x.2) : ℂ))) =
      torusFirstStepOrientationCharacter y x * ((n : ℂ)⁻¹ *
        ∑ i : Fin n, torusFirstTreesActualFastModeCovariance cutoff y i i *
          (I.symm i) (-(x : HexCoord ⧸ Γ))) := by
  intro Γ n I
  simp_rw [torusFirstStep_actualMode_planeWave]
  rw [mul_left_comm (torusFirstStepOrientationCharacter y x)]
  congr 1
  rw [← I.sum_comp (fun i => torusFirstTreesActualFastModeCovariance cutoff y i i *
    I.symm i (-(x : HexCoord ⧸ Γ))), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro η _
  simp only [torusFirstTreesActualFastModeCovariance, Matrix.diagonal_apply_eq, I, Equiv.symm_apply_apply]
  ring

/-- Negating the spatial lift equals negating the momentum in the Fourier pairing. -/
theorem torusFirstStep_momentumPairing_neg_both (p : ℝ × ℝ) (x : HexCoord) :
    momentumPairing p (↑(-x).1, ↑(-x).2) =
      momentumPairing (-p) (↑x.1, ↑x.2) := by
  simp [momentumPairing]

/-- Reflecting the planar kernel and the lift inverts the image character. -/
theorem torusFirstStep_reflectedImageCovariance
    (Γ : AddSubgroup HexCoord) (τ : AddChar HexCoord ℂ)
    (f : HexCoord → ℂ) (x : HexCoord) :
    infraredTorusImageCovariance Γ τ (fun z => f (-z)) (-x) =
      firstStepTwistedImageSum Γ ((τ⁻¹).compAddMonoidHom Γ.subtype) f x := by
  rw [infraredTorusImageCovariance_eq_image_sum]
  unfold firstStepTwistedImageSum
  rw [← (Equiv.neg Γ).tsum_eq (fun γ : Γ => τ γ.val * f (-(-x + γ.val)))]
  apply tsum_congr
  intro γ
  simp [AddChar.inv_apply, add_comm]

/-- In the gauge of a local lift the fast covariance of the actual
Berezin convolution is the twisted periodization of the planar kernel.
The inverse orientation character is forced by the sign of the actual
mode momentum (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstStep_actualFastCovariance_eq_localImageSum {T : RGTorusShape}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (x : HexCoord) :
    let Γ := torusFirstStepModePeriodLattice T
    let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let τ := torusFirstStepOrientationCharacter y
    let I := torusFirstStepCharacterModeIndex T
    τ x * ((n : ℂ)⁻¹ * ∑ i : Fin n,
      torusFirstTreesActualFastModeCovariance D.cutoff y i i *
        I.symm i (-(x : HexCoord ⧸ Γ))) =
      firstStepTwistedImageSum Γ ((τ⁻¹).compAddMonoidHom Γ.subtype)
        (firstIntegrationFastKernel D.cutoff) x := by
  intro Γ n τ I
  let f := firstIntegrationFastKernel D.cutoff
  obtain ⟨a, ha, hf⟩ := firstIntegrationFastKernel_weightedSummable D.cutoff D.insideFourierBoundary
  have hf₀ : Summable (fun z => ‖f z‖) :=
    hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun z => by
      apply le_mul_of_one_le_left (norm_nonneg _)
      apply Real.one_le_exp
      exact mul_nonneg ha.le (Real.sqrt_nonneg _)
  have hfr : Summable (fun z => ‖f (-z)‖) := hf₀.comp_injective (Equiv.neg HexCoord).injective
  have hfourier (p : ℝ × ℝ) (hp : |p.1| ≤ Real.pi ∧ |p.2| ≤ Real.pi) :
      (∑' z : HexCoord, f (-z) *
        Complex.exp (-Complex.I * (momentumPairing p (z.1, z.2) : ℂ))) =
      firstIntegrationFastMultiplier D.cutoff (-p) := by
    rw [← (Equiv.neg HexCoord).tsum_eq (fun z : HexCoord => f (-z) *
      Complex.exp (-Complex.I * (momentumPairing p (z.1, z.2) : ℂ)))]
    simp_rw [Equiv.neg_apply, neg_neg, torusFirstStep_momentumPairing_neg_both]
    apply firstStepFastKernel_lattice_fourier D.cutoff D.insideFourierBoundary hf₀
    apply Set.mem_prod.mpr
    exact ⟨Set.mem_Icc.mpr (abs_le.mp (by simpa only [Prod.fst_neg, abs_neg] using hp.1)),
      Set.mem_Icc.mpr (abs_le.mp (by simpa only [Prod.snd_neg, abs_neg] using hp.2))⟩
  have hcard : Fintype.card (HexCoord ⧸ Γ) = n :=
    Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv.symm
  rw [← torusFirstStep_actualFastChartCovariance_eq (T := T) D.cutoff y x,
    ← torusFirstStep_reflectedImageCovariance Γ τ f x,
    infraredTorusImageCovariance_fourier_of_lattice_fourier Γ τ
      (torusFirstStepOrientationCharacter_norm y) (fun z => f (-z)) hfr
      (fun p => firstIntegrationFastMultiplier D.cutoff (-p)) hfourier, hcard]
  congr 1
  apply Finset.sum_congr rfl
  intro η _
  simp only [torusFirstStepActualModeMomentum, Γ, τ, torusFirstStep_momentumPairing_neg_both]

/-- Fast covariance on a displacement in the actual mode quotient,
in the original periodic field coordinates of the Berezin polynomial. -/
@[expose] noncomputable def torusFirstStepActualFastQuotientValue {T : RGTorusShape}
    (D : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (q : HexCoord ⧸ torusFirstStepModePeriodLattice T) : ℂ :=
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  (n : ℂ)⁻¹ * ∑ i : Fin n, torusFirstTreesActualFastModeCovariance D y i i *
    (torusFirstStepCharacterModeIndex T).symm i (-q)

/-- The periodic-coordinate value and its local-gauge image sum have the
same modulus. The lift phase has modulus one for every orientation twist. -/
theorem torusFirstStep_actualFastQuotient_norm_eq {T : RGTorusShape}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (q : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    ‖torusFirstStepActualFastQuotientValue D.cutoff y q‖ =
      ‖torusFirstStepFastKernel Γ (θ.compAddMonoidHom Γ.subtype) D.cutoff q‖ := by
  intro Γ θ
  let x := infraredTorusImageEquiv Γ (q, 0)
  have hx : (x : HexCoord ⧸ Γ) = q := infraredTorusImageEquiv_quotient Γ q 0
  have h := torusFirstStep_actualFastCovariance_eq_localImageSum (T := T) D y x
  change torusFirstStepOrientationCharacter y x *
      torusFirstStepActualFastQuotientValue D.cutoff y (x : HexCoord ⧸ Γ) =
    firstStepTwistedImageSum Γ (θ.compAddMonoidHom Γ.subtype)
      (firstIntegrationFastKernel D.cutoff) x at h
  have himage : firstStepTwistedImageSum Γ (θ.compAddMonoidHom Γ.subtype)
      (firstIntegrationFastKernel D.cutoff) x =
      torusFirstStepFastKernel Γ (θ.compAddMonoidHom Γ.subtype) D.cutoff q := by
    change (∑' γ : Γ, θ γ.val * firstIntegrationFastKernel D.cutoff (x + γ.val)) = _
    rw [← infraredTorusImageCovariance_eq_image_sum Γ θ]
    exact infraredTorusImageCovariance_lift Γ θ _ q
  rw [hx, himage] at h
  simpa only [norm_mul, torusFirstStepOrientationCharacter_norm, one_mul] using congrArg norm h

/-- The actual diagonal convolution has the same weighted `ℓ¹` fast
kernel bound as the planar multiplier, uniformly in the normalized
orientation phases and in the torus (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstStep_actualFastQuotient_weightedNorm_le_of_summable {T : RGTorusShape}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (a : ℝ) (ha : 0 ≤ a)
    (hf : Summable (fun x : HexCoord => firstIntegrationSpatialWeight a x *
      ‖firstIntegrationFastKernel D.cutoff x‖)) :
    firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) a
        (torusFirstStepActualFastQuotientValue D.cutoff y) ≤
      firstStepPlanarWeightedNorm a (firstIntegrationFastKernel D.cutoff) := by
  let Γ := torusFirstStepModePeriodLattice T
  let θ := (torusFirstStepOrientationCharacter y)⁻¹
  have hθ (γ : Γ) : ‖θ.compAddMonoidHom Γ.subtype γ‖ = 1 := by
    change ‖torusFirstStepOrientationCharacter y (-γ.val)‖ = 1
    exact torusFirstStepOrientationCharacter_norm y _
  have h := torusFirstStep_twistedKernel_weightedNorms Γ (θ.compAddMonoidHom Γ.subtype)
    hθ a ha (firstIntegrationFastKernel D.cutoff) hf
  change firstStepTorusWeightedNorm Γ a
    (torusFirstStepFastKernel Γ (θ.compAddMonoidHom Γ.subtype) D.cutoff) ≤ _ at h
  unfold firstStepTorusWeightedNorm at h ⊢
  simp_rw [torusFirstStep_actualFastQuotient_norm_eq D y]
  exact h

/-- Finite-grid covariance evaluated at physical quotient displacements.
The reflection is also applied to the period lattice. -/
@[expose] noncomputable def torusFirstStepActualFastPhysicalValue {T : RGTorusShape}
    (D : FirstIntegrationCutoff) (y : Fin 3 → ℂ) (q : HexCoord ⧸ rgPeriodLattice T.basis) : ℂ :=
  torusFirstStepActualFastQuotientValue D y (torusFirstStepModeQuotientEquiv T q)

/-- The actual fast term supplies a finite contraction row budget on
physical honeycomb sites, uniformly in the orientation phases. -/
theorem torusFirstStep_actualFastPhysical_row_le {T : RGTorusShape}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (a : ℝ) (ha : 0 ≤ a)
    (hf : Summable (fun x : HexCoord => firstIntegrationSpatialWeight a x *
      ‖firstIntegrationFastKernel D.cutoff x‖))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
    (∑' z, torusFirstTreesKernelEdge (rgPeriodLattice T.basis) a
      (torusFirstStepActualFastPhysicalValue D.cutoff y) x z) ≤
      ENNReal.ofReal (firstStepPlanarWeightedNorm a (firstIntegrationFastKernel D.cutoff)) := by
  let e := torusFirstStepModeQuotientEquiv T
  let Γ := rgPeriodLattice T.basis
  let Γ' := torusFirstStepModePeriodLattice T
  let k := torusFirstStepActualFastQuotientValue (T := T) D.cutoff y
  have hnorm : firstStepTorusWeightedNorm Γ a (k ∘ e) =
      firstStepTorusWeightedNorm Γ' a k := by
    unfold firstStepTorusWeightedNorm
    rw [← e.toEquiv.sum_comp
      (fun q => Real.exp (a * Real.sqrt (infraredTorusDistance Γ' q)) * ‖k q‖)]
    apply Finset.sum_congr rfl
    intro q _
    change Real.exp (a * Real.sqrt (infraredTorusDistance Γ q)) * ‖k (e q)‖ =
      Real.exp (a * Real.sqrt (infraredTorusDistance Γ' (e q))) * ‖k (e q)‖
    rw [torusFirstStep_modeDistance_eq T q]
  rw [torusFirstTrees_kernelEdge_row_eq]
  unfold torusFirstTreesKernelDisplacementWeight
  rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => by positivity)]
  change ENNReal.ofReal (firstStepTorusWeightedNorm Γ a (k ∘ e)) ≤ _
  rw [hnorm]
  exact ENNReal.ofReal_le_ofReal (torusFirstStep_actualFastQuotient_weightedNorm_le_of_summable
    (T := T) D y a ha hf)

/-- The shifted grid used by the patch Gram estimate gives the actual
mode covariance up to a unitary lift phase. The boundary character of
this grid is the inverse orientation character. -/
theorem torusFirstStep_fastGrid_eq_actualFastQuotient_at_lift {T : RGTorusShape}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (x z : HexCoord) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := torusFirstStepOrientationCharacter y
    torusFirstStepFastGridCovariance D.cutoff Γ τ⁻¹ x z =
      τ (x - z) * torusFirstStepActualFastQuotientValue D.cutoff y
        ((x - z : HexCoord) : HexCoord ⧸ Γ) := by
  intro Γ τ
  let f := firstIntegrationFastKernel D.cutoff
  obtain ⟨a, ha, hf⟩ := firstIntegrationFastKernel_weightedSummable D.cutoff D.insideFourierBoundary
  have hf₀ : Summable (fun x => ‖f x‖) :=
    hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun x =>
      le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _)))
  have hτ (x : HexCoord) : ‖τ⁻¹ x‖ = 1 := torusFirstStepOrientationCharacter_norm y (-x)
  rw [firstStepFastGridCovariance_eq_image D.cutoff Γ τ⁻¹ hτ D.insideFourierBoundary hf₀]
  have he :
      infraredTorusImageCovariance Γ τ⁻¹ f (x - z) =
        firstStepTwistedImageSum Γ ((τ⁻¹).compAddMonoidHom Γ.subtype) f (x - z) := by
    rw [infraredTorusImageCovariance_eq_image_sum]
    rfl
  rw [he]
  exact (torusFirstStep_actualFastCovariance_eq_localImageSum (T := T) D y (x - z)).symm

/-- The phase in a physical pair is the character of the white site
divided by the character of the black site. Each patch Gram form uses
the negative, reflected coordinates of its original sites. -/
theorem torusFirstStep_fastGrid_eq_actualFastPhysicalPair {T : RGTorusShape}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (b w : HexCoord) :
    let R := torusFirstStepModeCoordinates
    let Γ := torusFirstStepModePeriodLattice T
    let τ := torusFirstStepOrientationCharacter y
    torusFirstStepFastGridCovariance D.cutoff Γ τ⁻¹ (R (-b)) (R (-w)) =
      (τ (R w) * (τ (R b))⁻¹) *
        torusFirstStepActualFastPhysicalValue D.cutoff y
          ((w - b : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis) := by
  intro R Γ τ
  have h := torusFirstStep_fastGrid_eq_actualFastQuotient_at_lift (T := T) D y (R (-b)) (R (-w))
  dsimp only at h
  have he : R (-b) - R (-w) = R (w - b) := by
    rw [map_sub, map_neg, map_neg, neg_sub_neg]
  rw [he] at h
  have hphase : τ (R (w - b)) = τ (R w) * (τ (R b))⁻¹ := by
    rw [map_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
  rw [torusFirstStepActualFastPhysicalValue, torusFirstStepModeQuotientEquiv_mk]
  rw [← hphase]
  exact h

end TiltedIsing.Impl.RG
