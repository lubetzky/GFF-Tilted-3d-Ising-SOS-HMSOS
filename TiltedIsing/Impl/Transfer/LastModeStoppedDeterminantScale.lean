-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeStoppedDeletedDeterminant
public import TiltedIsing.Impl.Transfer.DeletedDeterminantCompactBare
public import TiltedIsing.Impl.RG.DressedDispersionFixedSpatialSource
import TiltedIsing.Impl.RG.DressedDispersionSourceUniformGeometry
import TiltedIsing.Impl.RG.DressedDispersionSourceAdaptedShells
import TiltedIsing.Impl.RG.DressedDispersionSourceUniformGlobalGevrey
import TiltedIsing.Impl.RG.DressedDispersionSourceShellData
import TiltedIsing.Impl.Transfer.DeletedDeterminantDressedUpper
import Mathlib.Tactic

/-! # Uniform geometry for the stopped determinant -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge
open scoped ContDiff

/-- The source Euclidean torus distance is at most twice the quotient
distance used for the shifted grid (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem momentumTorusDistance_le_two_fourierDist (x y : ℝ × ℝ) :
    momentumTorusDistance x y ≤ 2 * dist (rgFourierProjection x) (rgFourierProjection y) := by
  obtain ⟨u, hu, hn⟩ := exists_rgFourierProjection_norm_eq_dist
    (rgFourierProjection x) (rgFourierProjection y)
  have h₁ : (u.1 : AddCircle (2 * Real.pi)) = (x.1 - y.1 : ℝ) := by
    simpa only [rgFourierProjection, Prod.fst_sub, AddCircle.coe_sub] using congrArg Prod.fst hu
  have h₂ : (u.2 : AddCircle (2 * Real.pi)) = (x.2 - y.2 : ℝ) := by
    simpa only [rgFourierProjection, Prod.snd_sub, AddCircle.coe_sub] using congrArg Prod.snd hu
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at h₁ h₂
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, hnn⟩ := h₂
  rw [zsmul_eq_mul] at hm hnn
  have hrep : u = (x.1 - y.1 - 2 * Real.pi * ((-m : ℤ) : ℝ),
      x.2 - y.2 - 2 * Real.pi * ((-n : ℤ) : ℝ)) := by
    apply Prod.ext
    · simp only [Int.cast_neg]
      linarith only [hm]
    · simp only [Int.cast_neg]
      linarith only [hnn]
  have hdist : momentumTorusDistance x y ≤ momentumNorm u := by
    apply csInf_le
    · exact ⟨0, by rintro r ⟨a, b, rfl⟩; exact momentumNorm_nonneg _⟩
    · exact ⟨-m, -n, congrArg momentumNorm hrep⟩
  rw [← hn]
  refine hdist.trans ?_
  have h₁ := norm_fst_le u
  have h₂ := norm_snd_le u
  rw [Real.norm_eq_abs] at h₁ h₂
  unfold momentumNorm
  apply (Real.sqrt_le_left (by positivity)).2
  nlinarith [sq_abs u.1, sq_abs u.2,
    mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ ‖u‖ + |u.1| by positivity),
    mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ ‖u‖ + |u.2| by positivity)]

/-- Any exact-zero family with outer scale at least `s` has a common separation
of `2 * s` in the grid metric. The source small-scale cap controls the bare
separation, which in turn controls the separation of the moved zero pair. -/
theorem rgDressedFourierDispersion_separation_of_scaleFloor
    (F : DressedDispersionSourceExactZeroFamily) (s : ℝ) (hs : s ≤ F.s₀.1)
    (z : DressedSourceParameter F.s₀.1 F.bStar) :
    2 * s ≤ dist
      (rgFourierProjection (physicalDispersionPlusCenter (F.physicalSetup z)))
      (rgFourierProjection (physicalDispersionMinusCenter (F.physicalSetup z))) := by
  let b := dressedSourceBareZeroSeparation F.source
  let G := dressedSourcePointEstimate F.source
  have hsmall : s ≤ b / (8 * (G.pointBound + 1)) :=
    hs.trans (F.toSmall.s₀_small.trans (dressedDispersionSourceSmallScale_spec F.source).2.2.2.2)
  have hs' : 8 * s ≤ b := by
    by_cases h : s ≤ 0
    · linarith [ (dressedSourceBareZeroSeparation_spec F.source).1 ]
    · have hden : 0 < 8 * (G.pointBound + 1) := by have := G.pointBound_pos; positivity
      have hprod := (le_div_iff₀ hden).mp hsmall
      nlinarith only [hprod, mul_nonneg (le_of_lt (lt_of_not_ge h)) G.pointBound_pos.le]
  have hsep : b / 2 ≤ momentumTorusDistance
      (physicalDispersionPlusCenter (F.physicalSetup z))
      (physicalDispersionMinusCenter (F.physicalSetup z)) :=
    dressedDispersionSourceFamilySmall_zeroSeparation F.toSmall z
  have hdist := hsep.trans (momentumTorusDistance_le_two_fourierDist
    (physicalDispersionPlusCenter (F.physicalSetup z))
    (physicalDispersionMinusCenter (F.physicalSetup z)))
  linarith only [hs', hdist]

/-- The exact-zero scale cap bounds the inverse chart, so a common positive
outer scale and a common Hessian bound give uniform simple-zero neighborhoods
for the actual dressed symbols (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgDressedFourierDispersion_localLower_of_scaleFloor_and_hessian
    (F : DressedDispersionSourceExactZeroFamily) (s J : ℝ)
    (hs : 0 < s) (hsF : s ≤ F.s₀.1) (hJ : 0 < J)
    (z : DressedSourceParameter F.s₀.1 F.bStar)
    (hessian : ∀ k, ‖iteratedFDeriv ℝ 2 (physicalDressedDispersion (F.physicalSetup z)) k‖ ≤ J)
    (q : FourierTorus) :
    let P := F.physicalSetup z
    let d := min (dist q (rgFourierProjection (physicalDispersionPlusCenter P)))
      (dist q (rgFourierProjection (physicalDispersionMinusCenter P)))
    d < s / J → s * d ≤ ‖rgDressedFourierDispersion P q‖ := by
  let C := dressedSourceChartControl F.source
  have hcap := hsF.trans (F.toFast.s₀_small.trans (dressedSourceFastScale_spec F.source).2.2.2.1)
  have hden : 0 < 8 * C.matrixBound * ((dressedSourcePointEstimate F.source).pointBound + 1) := by
    exact mul_pos (mul_pos (by norm_num) C.matrixBound_pos)
      (add_pos (dressedSourcePointEstimate F.source).pointBound_pos one_pos)
  have hmul := (le_div_iff₀ hden).mp (show s ≤ 1 / _ by simpa [one_div] using hcap)
  have hM : 8 * C.matrixBound * s ≤ 1 := by
    nlinarith only [hmul, mul_nonneg (mul_nonneg hs.le C.matrixBound_pos.le)
      (dressedSourcePointEstimate F.source).pointBound_pos.le]
  have hc : 2 * s ≤ dressedSourceAdaptedLinearLowerConstant F.toSmall := by
    rw [dressedSourceAdaptedLinearLowerConstant, ← one_div]
    apply (le_div_iff₀ (mul_pos (by norm_num) C.matrixBound_pos)).2
    nlinarith only [hM]
  intro P d hd
  let p₁ := physicalDispersionPlusCenter P
  let p₂ := physicalDispersionMinusCenter P
  let f := physicalDressedDispersion P
  have hsmooth : ContDiff ℝ ∞ f := by
    obtain ⟨_, _, _, _, h, _⟩ := F.toSmall.physicalDressedDispersion_uniformGevreyTwo
    exact h z
  have hminus : p₂ = -p₁ := by
    simp [p₁, p₂, physicalDispersionPlusCenter, physicalDispersionMinusCenter,
      physicalDispersionPoint]
  have hsym : ∀ k, f (-k) = star (f k) :=
    dressedDispersionSourceFamily_dressedConjugation F.toSmall.toSourceFamily z
  have hplusDeriv : HasFDerivAt f (physicalDispersionLinearPlusCLM P) p₁ :=
    F.toSmall.plus_hasFDerivAt z
  have hplusNorm (v : ℝ × ℝ) :
      2 * s * ‖v‖ ≤ ‖physicalDispersionLinearPlusCLM P v‖ := by
    rw [physicalDispersionLinearPlusCLM_apply]
    exact (mul_le_mul hc (momentumProductNorm_le v) (norm_nonneg _) (dressedSourceAdaptedLinearLowerConstant_pos _).le).trans
      (dressedSourceAdaptedLinearLowerBound F.toSmall z v)
  have hlocal (p : ℝ × ℝ) (hp : p = p₁ ∨ p = p₂)
      (hq : dist q (rgFourierProjection p) = d) :
      s * d ≤ ‖rgDressedFourierDispersion P q‖ := by
    obtain ⟨v, hv, hvnorm⟩ := exists_rgFourierProjection_norm_eq_dist q (rgFourierProjection p)
    have hvd := hvnorm.trans hq
    have hproj : rgFourierProjection (p + v) = q := by
      have h : rgFourierProjection (p + v) = rgFourierProjection p + rgFourierProjection v := by
        apply Prod.ext <;> simp [rgFourierProjection]
      rw [h, hv]
      abel
    have hz : f p = 0 := by
      change physicalDressedDispersion P p = 0
      rw [← rgDressedFourierDispersion_projection]
      apply (rgDressedFourierDispersion_zero_iff F z _).2
      rcases hp with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hderiv : 2 * s * ‖v‖ ≤ ‖fderiv ℝ f p v‖ := by
      rcases hp with rfl | rfl
      · rw [hplusDeriv.fderiv]
        exact hplusNorm v
      · have h := hasFDerivAt_reflectedConjugate f p₁ _ hplusDeriv hsym
        rw [hminus, h.fderiv]
        simpa [sourceNegId, Complex.conjLIE_apply] using hplusNorm (-v)
    have hrem := infrared_quadratic_taylor_bound hsmooth J hJ.le hessian p v
    rw [hz, sub_zero] at hrem
    have hscaled : J * d ≤ s := by
      have h := (lt_div_iff₀ hJ).mp hd
      linarith only [h]
    have herror : J * ‖v‖ ^ 2 ≤ s * ‖v‖ := by
      rw [hvd, pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hscaled (hvd ▸ norm_nonneg v)
    have htri : ‖fderiv ℝ f p v‖ ≤ ‖f (p + v)‖ + ‖f (p + v) - fderiv ℝ f p v‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (f (p + v)) (f (p + v) - fderiv ℝ f p v)
    rw [← hproj, rgDressedFourierDispersion_projection, ← hvd]
    change s * ‖v‖ ≤ ‖f (p + v)‖
    linarith only [hderiv, hrem, herror, htri]
  rcases le_total (dist q (rgFourierProjection p₁)) (dist q (rgFourierProjection p₂)) with h | h
  · exact hlocal p₁ (Or.inl rfl) (min_eq_left h).symm
  · exact hlocal p₂ (Or.inr rfl) (min_eq_right h).symm

/-- Uniform deleted determinants at the exact stopped pair, from a common
positive outer scale, a third-order jet bound and small perturbations of
the compact bare family (Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem lastMode_stoppedDeletedDeterminant_comparison_of_scaleFloor_and_perturbation
    {I : Type*} (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (w : I → K) (F : I → DressedDispersionSourceExactZeroFamily)
    (s J H : ℝ) (hs : 0 < s) (hJ : 0 < J) (hH : 0 < H)
    (hscale : ∀ i, s ≤ (F i).s₀.1)
    (hjet : ∀ i (z : DressedSourceParameter (F i).s₀.1 (F i).bStar) k (j : ℕ), j ≤ 3 →
      ‖iteratedFDeriv ℝ j (physicalDressedDispersion ((F i).physicalSetup z)) k‖ ≤ J) :
    ∃ ε > 0, ∃ C > 0, ∃ N₀ : ℕ,
      ∀ (i : I) (z : DressedSourceParameter (F i).s₀.1 (F i).bStar),
        let P := (F i).physicalSetup z
        let v := (w i).val.toLiquidHoneycombWeights
        dist (rgFourierProjection (physicalDispersionPlusCenter P))
          (rgFourierProjection (liquidRootPlus v)) ≤ s / J / 2 →
        dist (rgFourierProjection (physicalDispersionMinusCenter P))
          (rgFourierProjection (liquidRootMinus v)) ≤ s / J / 2 →
        (∀ k, ‖physicalDressedDispersion P k - kasteleynSymbol v k‖ ≤ ε) →
        ∀ {β δ : ℝ} {Dk : FourierTorus → ℂ}
          (M : LastModeMatchedDispersion β v Dk δ), M.physical = P →
        ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
          rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
          (∀ flavor, IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
            (rgFourierProjection (M.infrared.shell.p flavor)) (S.mode flavor)) →
          let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
            Dk (S.mode 0) (S.mode 1)
          let W := (T.scale : ℝ) ^ 2 * Real.exp (rgTorusVolume T * dispersionPressure Dk)
          C⁻¹ * W ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ C * W := by
  classical
  obtain ⟨ε, hε, c, hc, hlower⟩ :=
    rgDressedFourierDispersion_globalLower_of_barePerturbation K hK (div_pos hs hJ) hs
  let Good := {iz : Σ i : I, DressedSourceParameter (F i).s₀.1 (F i).bStar |
    let P := (F iz.1).physicalSetup iz.2
    let v := (w iz.1).val.toLiquidHoneycombWeights
    dist (rgFourierProjection (physicalDispersionPlusCenter P))
      (rgFourierProjection (liquidRootPlus v)) ≤ s / J / 2 ∧
    dist (rgFourierProjection (physicalDispersionMinusCenter P))
      (rgFourierProjection (liquidRootMinus v)) ≤ s / J / 2 ∧
    ∀ k, ‖physicalDressedDispersion P k - kasteleynSymbol v k‖ ≤ ε}
  let P (iz : Good) := (F iz.val.1).physicalSetup iz.val.2
  have hlo (iz : Good) := hlower (w iz.val.1).val (w iz.val.1).property (P iz)
    iz.property.1 iz.property.2.1 iz.property.2.2
    (fun q => rgDressedFourierDispersion_localLower_of_scaleFloor_and_hessian
      (F iz.val.1) s J hs (hscale iz.val.1) hJ iz.val.2
      (fun k => hjet iz.val.1 iz.val.2 k 2 (by norm_num)) q)
  have hsm (iz : Good) : ContDiff ℝ 3 (physicalDressedDispersion (P iz)) := by
    obtain ⟨_, _, _, _, h, _⟩ := (F iz.val.1).toSmall.physicalDressedDispersion_uniformGevreyTwo
    exact (h iz.val.2).of_le (by simp)
  have hzero (iz : Good) := rgDressedFourierDispersion_zero_iff (F iz.val.1) iz.val.2
  have hhi (iz : Good) := rgDressedFourierDispersion_globalUpper_of_fderivBound (P iz)
    hJ.le ((hsm iz).differentiable (by norm_num))
    (fun k => by simpa [P] using hjet iz.val.1 iz.val.2 k 1 (by norm_num))
    ((hzero iz _).2 (Or.inl rfl)) ((hzero iz _).2 (Or.inr rfl))
  obtain ⟨C,hC,N₀,hdet⟩ := rgDressedDeletedDeterminant_comparison_of_commonBounds P H hH
    (show 0 < 2 * s by positivity) hc hJ.le hJ
    (fun iz => rgDressedFourierDispersion_separation_of_scaleFloor
      (F iz.val.1) s (hscale iz.val.1) iz.val.2)
    hlo hhi (fun iz => rgDressedFourierDispersion_continuous (F iz.val.1) iz.val.2) hsm
    (fun iz k j hj => hjet iz.val.1 iz.val.2 k j hj)
  refine ⟨ε, hε, C, hC, N₀, ?_⟩
  intro i z _ _ hp hm hdiff β δ Dk M hPhys T y S hshape hN hNear
  let iz : Good := ⟨⟨i, z⟩, hp, hm, hdiff⟩
  have hsShape : rgTorusShapeNorm (rgKasteleynModeTorus T) ≤ H :=
    (rgKasteleynModeTorus_shapeNorm T).trans_le hshape
  have hv : rgTorusVolume (rgKasteleynModeTorus T) = rgTorusVolume T :=
    rgKasteleynModeBasis_volume T.basis
  have hplus := hNear 0
  have hminus := hNear 1
  rw [M.center_eq.1, M.plus_eq, hPhys] at hplus
  rw [M.center_eq.2, M.minus_eq, hPhys] at hminus
  have h := hdet iz (rgKasteleynModeTorus T) hsShape hN (rgKasteleynModeShift T y)
    (S.mode 0) (S.mode 1) hplus hminus
  dsimp only at h ⊢
  rw [hv] at h
  have hsymbol : rgDressedFourierDispersion (P iz) = Dk :=
    (congrArg rgDressedFourierDispersion hPhys).symm.trans M.symbol_eq.symm
  rw [hsymbol] at h
  exact h

end TiltedIsing.Impl.Transfer
