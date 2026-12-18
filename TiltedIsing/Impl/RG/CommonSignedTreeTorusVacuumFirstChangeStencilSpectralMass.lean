-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSpectralMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVNativeInterior
import TiltedIsing.Impl.RG.InfraredTorusRemainderGram
import all TiltedIsing.Impl.RG.FirstStepFamilyKasteleynSource
import all TiltedIsing.Impl.RG.GeneralFamilyMovingChartJoint
import Mathlib.Tactic

/-! # Small spectral mass of the complete stencil remainder -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- The full bare stencil times the absorbed fast multiplier equals
one outside the native cutoff wherever the bare symbol is nonzero.
Inside the exceptional momentum set the residual multiplier has
modulus at most two. This is the decomposition used at a complete
interior patch row. -/
theorem physicalVacuumFirstChange_stencilRemainder_support_and_bound
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (hO : S2PhysicalChart F z O)
    (I E : ℝ) (hI : 0 < I) (hE : 0 ≤ E)
    (hmap : ‖O.A.symm.toContinuousLinearMap‖ ≤ I)
    (hderiv : ∀ q, ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ E)
    (hcapD : E * (2 * I)^2 * O.shell.dStar.val ≤ 1/8)
    (hcapJ : (1 + 4 * I) * O.shell.dStar.val ≤ 1/16)
    (j : Fin 2) :
    let P := sourceFastSetup F z
    let f k := P.mu k * physicalTorusUVNativeFastSymbol P O j k - 1
    (∀ k, ‖f k‖ ≤ 2) ∧
    ∀ k, P.mu k ≠ 0 → physicalTorusUVNativeLowPass O j k = 0 → f k = 0 := by
  intro P f
  refine ⟨fun k => ?_,?_⟩
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_one, ← one_add_one_eq_two]
    exact add_le_add
      (physicalTorusUVNativeFast_interior_le_of_chartBounds F z O hO I E hI hE
        hmap hderiv hcapD hcapJ j k) le_rfl
  · intro k hμ hν
    dsimp only [f, physicalTorusUVNativeFastSymbol]
    simp [hν,hμ]

/-- The only extra sites that can support the stencil remainder are
the two bare zero momenta. A radius covering the bare-to-moving
displacements and the adapted low-pass support controls both. -/
theorem physicalVacuumFirstChange_stencilRemainder_chartSupport
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (weight : LiquidHoneycombWeights)
    (hμ : (sourceFastSetup F z).mu = kasteleynSymbol weight)
    (I R : ℝ) (hI : 0 < I) (hmap : ‖O.A.symm.toContinuousLinearMap‖ ≤ I)
    (hR : Real.sqrt 2 * I * O.shell.dStar.val ≤ R)
    (hPlus : momentumNorm (physicalTorusChartDifference (liquidRootPlus weight) (O.shell.p 0)) ≤ R)
    (hMinus : momentumNorm (physicalTorusChartDifference (liquidRootMinus weight) (O.shell.p 1)) ≤ R)
    (j : Fin 2) (k : ℝ × ℝ)
    (hk : ∀ w, R < momentumNorm (physicalTorusChartDifference k (O.shell.p w))) :
    (sourceFastSetup F z).mu k ≠ 0 ∧ physicalTorusUVNativeLowPass O j k = 0 := by
  refine ⟨?_,?_⟩
  · rw [hμ]
    intro hzero
    rcases (kasteleynSymbol_zero_iff_periodic_roots weight k).mp hzero with ⟨m,n,he⟩ | ⟨m,n,he⟩
    · have h := hk 0
      rw [he, sourcePeriod, physicalTorusChartDifference_addPeriod] at h
      exact h.not_ge hPlus
    · have h := hk 1
      rw [he, sourcePeriod, physicalTorusChartDifference_addPeriod] at h
      exact h.not_ge hMinus
  · unfold physicalTorusUVNativeLowPass
    apply Finset.sum_eq_zero
    intro w _
    let q := physicalTorusChartDifference k (O.shell.p w)
    let l : ℕ := if j = 0 then 0 else 1
    let t := infraredScale (movingNativeChart O).shell l
    have ht : 0 < t := div_pos (movingNativeScale O.shell.dStar).property (by positivity)
    have ht₂ : 2*t ≤ O.shell.dStar.val := by
      change 2 * ((O.shell.dStar.val/2) / (2 : ℝ)^l) ≤ _
      by_cases hj : j = 0 <;> simp [l,hj] <;> linarith [O.shell.dStar.property]
    have hq : momentumNorm q ≤ (Real.sqrt 2 * I) * momentumNorm (O.A q) := by
      refine (momentumNorm_le_sqrt_two_mul_productNorm q).trans ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      calc
        ‖q‖ = ‖O.A.symm (O.A q)‖ := by rw [ContinuousLinearEquiv.symm_apply_apply]
        _ ≤ ‖O.A.symm.toContinuousLinearMap‖ * ‖O.A q‖ :=
          O.A.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ I * momentumNorm (O.A q) :=
          mul_le_mul hmap (momentumProductNorm_le _) (norm_nonneg _) hI.le
    have hscale : O.shell.dStar.val ≤ momentumNorm (O.A q) := by
      apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt 2 * I by positivity)
      exact hR.trans ((hk w).le.trans hq)
    have hnorm : momentumNorm ((movingNativeChart O).A (t⁻¹ • q)) = momentumNorm (O.A q) / t := by
      change momentumNorm (O.A (t⁻¹ • q)) = _
      rw [map_smul]
      exact (momentumNorm_scale _ _ (inv_pos.mpr ht)).trans (by ring)
    apply (nativeAdaptedInfraredCutoff_spec (movingNativeChart O) l).2.2
    rw [hnorm]
    exact (le_div_iff₀ ht).mpr (ht₂.trans hscale)

/-- The bare zeros lie inside the same moving-chart balls after
allowing the support cap in the radius. -/
theorem physicalVacuumFirstChange_bareZeroDisplacement_le
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (hO : S2PhysicalChart F z O)
    (weight : LiquidHoneycombWeights) (hchart : F.source.chart = kasteleynFamilyChart weight)
    (d : ℝ) (hd : d < Real.pi)
    (hscale : firstStepFamilyMovingSupportConstant F.source * F.s₀.val ≤ d) (w : Fin 2) :
    let root := if w = 0 then liquidRootPlus weight else liquidRootMinus weight
    momentumNorm (physicalTorusChartDifference root (O.shell.p w)) ≤ Real.sqrt 2 * d := by
  intro root
  let P := sourceFastSetup F z
  have hzero : physicalDispersionAdaptedCutoff P 0 ≠ 0 := by
    have h := F.toSmall.plusCutoff_one_nearCenter z (0 : ℝ × ℝ)
      (by rw [show momentumNorm (0 : ℝ × ℝ) = 0 by norm_num [momentumNorm]]
          exact le_min zero_le_one (div_nonneg F.s₀.property.le
            (mul_nonneg (by norm_num) (dressedSourceChartControl F.source).matrixBound_pos.le)))
    change physicalDispersionAdaptedCutoff P 0 = 1 at h
    rw [h]
    exact one_ne_zero
  have hm := movingPoint_add_mem_staticBall F z w 0 hzero
  have hp : Complex.equivRealProd (F.source.chart.p w) = root := by
    rw [hchart]
    dsimp only [kasteleynFamilyChart,kasteleynFamilyPoint,root]
    split <;> ext <;> simp [Complex.equivRealProd,physicalPlaneToComplex]
  have hpt : movingFirstStepFermiPoints F z w = O.shell.p w :=
    (congrFun hO.2.1 w).symm
  rw [add_zero, hp, hpt] at hm
  let q := root - O.shell.p w
  have hq : ‖q‖ ≤ d := by
    rw [show q = -(O.shell.p w - root) by dsimp [q]; abel,norm_neg]
    exact hm.trans hscale
  have hx : |q.1| < Real.pi := by
    exact (le_max_left _ _).trans_lt (by simpa only [Prod.norm_def,Real.norm_eq_abs] using hq.trans_lt hd)
  have hy : |q.2| < Real.pi := by
    exact (le_max_right _ _).trans_lt (by simpa only [Prod.norm_def,Real.norm_eq_abs] using hq.trans_lt hd)
  have hroot : O.shell.p w + q = root := by dsimp [q]; abel
  rw [← hroot, physicalTorusChartDifference_add_interior_shell _ _
    (abs_lt.mp hx).1 (abs_lt.mp hx).2 (abs_lt.mp hy).1 (abs_lt.mp hy).2]
  exact (momentumNorm_le_sqrt_two_mul_productNorm q).trans
    (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _))

/-- A complete native stencil needs a squared Fourier Gram budget
proportional to the area of its exceptional momentum set. The two
balls cover the low-pass support and the bare zero sites. The
geometry lower bound and the chart radius are stated explicitly.
The estimate holds on every shifted grid. -/
theorem physicalVacuumFirstChange_stencilRemainder_gridMass_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O)
    (H a I E R : ℝ) (hH : 0 < H) (ha : 0 < a) (hI : 0 < I) (hE : 0 ≤ E)
    (hR : 0 < R) (hshape : rgTorusShapeNorm T ≤ H)
    (hmap : ‖O.A.symm.toContinuousLinearMap‖ ≤ I)
    (hderiv : ∀ q, ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ E)
    (hcapD : E * (2*I)^2 * O.shell.dStar.val ≤ 1/8)
    (hcapJ : (1+4*I) * O.shell.dStar.val ≤ 1/16)
    (hsize : a ≤ (T.scale : ℝ) * R) (j : Fin 2) :
    let P := sourceFastSetup S.family S.member
    let Γ := torusFirstStepModePeriodLattice T
    let m k := P.mu k * physicalTorusUVNativeFastSymbol P O j k - 1
    let point := torusFirstStepActualModeMomentum G.twist
    (∀ k, (∀ w, R < momentumNorm (physicalTorusChartDifference k (O.shell.p w))) →
      P.mu k ≠ 0 ∧ physicalTorusUVNativeLowPass O j k = 0) →
    (Fintype.card (HexCoord ⧸ Γ) : ℝ)⁻¹ * (∑ χ : AddChar (HexCoord ⧸ Γ) ℂ, ‖m (point χ)‖) ≤
      4 * (4 / (H⁻¹)^2) * (2*H/Real.pi+a⁻¹)^2 * R^2 := by
  classical
  intro P Γ m point hsupport
  obtain ⟨hm,hzero⟩ := physicalVacuumFirstChange_stencilRemainder_support_and_bound
    S.family S.member O hO I E hI hE hmap hderiv hcapD hcapJ j
  let v : ℝ := (Fintype.card (HexCoord ⧸ Γ) : ℝ)⁻¹
  let K := (4 / (H⁻¹)^2) * (2*H/Real.pi+a⁻¹)^2
  let f (q : ℝ × ℝ) : ℂ := if momentumNorm q ≤ R then 2 else 0
  have hmass (w : Fin 2) : v * (∑ χ : AddChar (HexCoord ⧸ Γ) ℂ,
      ‖f (physicalTorusChartDifference (point χ) (O.shell.p w))‖) ≤ K * R^2 * 2 := by
    let τ := G.flavorTwist O w
    have hq (χ : AddChar (HexCoord ⧸ Γ) ℂ) :
        infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ) =
          physicalTorusChartDifference (point χ⁻¹) (O.shell.p w) := by
      have h := physicalTorusUVGridMomentum_eq_chartDifference G O (G.grid.symm (w,χ))
      simp only [Equiv.apply_symm_apply] at h
      change finiteVolumeBBFGridMomentum Γ (G.flavorTwist O) (w,χ) = _
      exact h
    have hN : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.property
    have hφ (q : ℝ × ℝ) : ‖f q‖ ≤ 2 := by
      unfold f
      split <;> norm_num
    have hz (q : ℝ × ℝ) (hq : R < momentumNorm q) : f q = 0 := by
      simp [f,hq.not_ge]
    have hh := infraredTorus_basis_symbol_mass Γ (physicalTorusPeriodBasis T) H H⁻¹
      (T.scale : ℝ) R a 2 hH.le (inv_pos.mpr hH) hN hR ha (by norm_num) hsize
      (physicalTorusPeriodBounds T H hH hshape).1
      (physicalTorusPeriodBounds T H hH hshape).2
      τ (finiteVolumeBBFFlavorTwist_norm_eq_one O.shell.p
        (torusFirstStepOrientationCharacter G.twist)⁻¹
        (fun x => by simp [torusFirstStepOrientationCharacter_norm]) w)
      f hφ (fun q hq => hz q (by linarith [hR.le]))
    simp_rw [hq] at hh
    let G₀ (χ : AddChar (HexCoord ⧸ Γ) ℂ) :=
      ‖f (physicalTorusChartDifference (point χ) (O.shell.p w))‖
    change v * (∑ χ, G₀ ((Equiv.inv _) χ)) ≤ _ at hh
    rw [Equiv.sum_comp] at hh
    exact hh
  have hdom (χ : AddChar (HexCoord ⧸ Γ) ℂ) : ‖m (point χ)‖ ≤
      ∑ w : Fin 2, ‖f (physicalTorusChartDifference (point χ) (O.shell.p w))‖ := by
    by_cases hh : ∃ w : Fin 2, momentumNorm (physicalTorusChartDifference (point χ) (O.shell.p w)) ≤ R
    · obtain ⟨w,hw⟩ := hh
      have hnorm : ‖f (physicalTorusChartDifference (point χ) (O.shell.p w))‖ = 2 := by
        simp [f,hw]
      apply (hm (point χ)).trans
      rw [← hnorm]
      exact Finset.single_le_sum (f := fun w => ‖f (physicalTorusChartDifference (point χ) (O.shell.p w))‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ w)
    · push Not at hh
      have hloc := hsupport (point χ) hh
      rw [show m (point χ) = 0 from hzero _ hloc.1 hloc.2, norm_zero]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => hdom χ) (by positivity)).trans ?_
  rw [Finset.sum_comm,Fin.sum_univ_two,mul_add]
  exact (add_le_add (hmass 0) (hmass 1)).trans_eq (by dsimp only [K]; ring)

end TiltedIsing.Impl.RG.Packet3

