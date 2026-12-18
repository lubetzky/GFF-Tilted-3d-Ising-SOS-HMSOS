-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeLipschitzSobolev

import Mathlib.Tactic

/-! # Fixed mode family for the local negative Sobolev conclusion

Each zero-extended Dirichlet sine mode is made integral zero using the same fixed bump, then
normalized by its frequency. The Palm theorem is applied directly to these fixed Lipschitz
tests and the resulting coefficient bounds are summed for s>2 (§6.1 [`sec:quantitative-coordinate-change`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers

/-- The common compact containing a rectangle and the fixed representative bump support. -/
def coordinateChangeRectangleFixedModeCompact (U : CorrectionRectangle) : Set DiagonalPoint :=
  (Set.Icc U.lower.1 U.upper.1 ×ˢ Set.Icc U.lower.2 U.upper.2) ∪
    tsupport coordinateChangeFixedUnitIntegralBump

/-- The fixed mode support compact is indeed compact. -/
theorem coordinateChangeRectangleFixedModeCompact_isCompact
    (U : CorrectionRectangle) :
    IsCompact (coordinateChangeRectangleFixedModeCompact U) := by
  apply (isCompact_Icc.prod isCompact_Icc).union
  exact coordinateChangeFixedUnitIntegralBump_properties.2.1.isCompact

/-- A normalized, fixed, integral-zero mode. The normalization is exactly undone by the
spectral coefficient scale in the local H^{-s} norm. -/
noncomputable def coordinateChangeRectangleMeanZeroSineModeNormalized
    (U : CorrectionRectangle) (j : ℕ × ℕ) : DiagonalPoint → ℝ :=
  fun x => coordinateChangeRectangleMeanZeroSineMode U j x /
    (coordinateChangeRectangleSineC1Constant U * Real.sqrt (U.eigenvalue j))

/-- The common normalized Lipschitz bound of the mean-zero family. -/
noncomputable def coordinateChangeRectangleMeanZeroSineTestLipschitzConstant
    (U : CorrectionRectangle) : ℝ :=
  coordinateChangeRectangleMeanZeroSineScaleConstant U /
    coordinateChangeRectangleSineC1Constant U

private theorem coordinateChangeRectangleSineC1Constant_pos
    (U : CorrectionRectangle) :
    0 < coordinateChangeRectangleSineC1Constant U := by
  have hw : 0 < U.upper.1 - U.lower.1 := sub_pos.mpr U.width_pos
  have hh : 0 < U.upper.2 - U.lower.2 := sub_pos.mpr U.height_pos
  dsimp [coordinateChangeRectangleSineC1Constant]
  positivity

private theorem coordinateChangeRectangleFixedMode_window_subset
    (U : CorrectionRectangle) :
    U.window ⊆ Set.Icc U.lower.1 U.upper.1 ×ˢ Set.Icc U.lower.2 U.upper.2 := by
  intro x hx
  change x.1 ∈ Set.Ioc U.lower.1 U.upper.1 ∧
    x.2 ∈ Set.Ioc U.lower.2 U.upper.2 at hx
  exact ⟨⟨le_of_lt hx.1.1, hx.1.2⟩, ⟨le_of_lt hx.2.1, hx.2.2⟩⟩

/-- Every normalized mode vanishes outside the one fixed compact support. -/
theorem coordinateChangeRectangleMeanZeroSineModeNormalized_support
    (U : CorrectionRectangle) (j : ℕ × ℕ) :
    Function.support (coordinateChangeRectangleMeanZeroSineModeNormalized U j) ⊆
      coordinateChangeRectangleFixedModeCompact U := by
  apply Function.support_subset_iff'.mpr
  intro x hxK
  have hxRect : x ∉
      (Set.Icc U.lower.1 U.upper.1 ×ˢ Set.Icc U.lower.2 U.upper.2) := by
    intro hx
    exact hxK (Or.inl hx)
  have hxBumpClosure : x ∉ tsupport coordinateChangeFixedUnitIntegralBump := by
    intro hx
    exact hxK (Or.inr hx)
  have hxBumpSupport : x ∉ Function.support coordinateChangeFixedUnitIntegralBump := by
    intro hx
    exact hxBumpClosure (by simpa [tsupport] using subset_closure hx)
  have hbump : coordinateChangeFixedUnitIntegralBump x = 0 := by
    by_contra hne
    have hx' : x ∈ Function.support coordinateChangeFixedUnitIntegralBump := by
      simpa [Function.mem_support] using hne
    exact hxBumpSupport hx'
  have hxwindow : x ∉ U.window := by
    intro hx
    exact hxRect (coordinateChangeRectangleFixedMode_window_subset U hx)
  have hmode : coordinateChangeRectangleZeroSineMode U j x = 0 := by
    rw [coordinateChangeRectangleZeroSineMode_eq_indicator]
    simp [hxwindow]
  simp [coordinateChangeRectangleMeanZeroSineModeNormalized,
    coordinateChangeRectangleMeanZeroSineMode, hmode, hbump]

/-- Continuity of every fixed normalized test. -/
theorem coordinateChangeRectangleMeanZeroSineModeNormalized_continuous
    (U : CorrectionRectangle) (j : ℕ × ℕ) :
    Continuous (coordinateChangeRectangleMeanZeroSineModeNormalized U j) := by
  have hmode := coordinateChangeRectangleZeroSineMode_continuous_hasCompactSupport U j
  have hbump := coordinateChangeFixedUnitIntegralBump_properties.1.continuous
  have hraw : Continuous (coordinateChangeRectangleMeanZeroSineMode U j) := by
    exact hmode.1.sub (continuous_const.mul hbump)
  exact hraw.div_const
    (coordinateChangeRectangleSineC1Constant U * Real.sqrt (U.eigenvalue j))

/-- The fixed normalized test has integral zero. -/
theorem coordinateChangeRectangleMeanZeroSineModeNormalized_integral
    (U : CorrectionRectangle) (j : ℕ × ℕ) :
    ∫ x, coordinateChangeRectangleMeanZeroSineModeNormalized U j x = 0 := by
  let d := coordinateChangeRectangleSineC1Constant U * Real.sqrt (U.eigenvalue j)
  have hd : d ≠ 0 := by
    dsimp [d]
    exact (mul_ne_zero
      (ne_of_gt (coordinateChangeRectangleSineC1Constant_pos U))
      (ne_of_gt (Real.sqrt_pos.2 (U.eigenvalue_pos j))))
  have hmodeInt := coordinateChangeRectangleZeroSineMode_integrable U j
  have hbumpInt := coordinateChangeFixedUnitIntegralBump_integrable
  have hrawInt : Integrable (coordinateChangeRectangleMeanZeroSineMode U j) volume := by
    unfold coordinateChangeRectangleMeanZeroSineMode
    exact hmodeInt.sub
      (hbumpInt.const_mul (coordinateChangeRectangleZeroSineModeIntegral U j))
  have hfun : (fun x => coordinateChangeRectangleMeanZeroSineMode U j x / d) =
      (fun x => d⁻¹ * coordinateChangeRectangleMeanZeroSineMode U j x) := by
    funext x
    rw [div_eq_mul_inv]
    ring
  change ∫ x, coordinateChangeRectangleMeanZeroSineMode U j x / d = 0
  rw [hfun, integral_const_mul, coordinateChangeRectangleMeanZeroSineMode_integral]
  simp [d]

/-- The normalized mode family has the fixed Lipschitz bound used by Palm conditioning. -/
theorem coordinateChangeRectangleMeanZeroSineModeNormalized_lipschitz
    (U : CorrectionRectangle) (j : ℕ × ℕ) :
    ∀ x y,
      |coordinateChangeRectangleMeanZeroSineModeNormalized U j x -
        coordinateChangeRectangleMeanZeroSineModeNormalized U j y| ≤
        coordinateChangeRectangleMeanZeroSineTestLipschitzConstant U *
          max |x.1 - y.1| |x.2 - y.2| := by
  let d := coordinateChangeRectangleSineC1Constant U * Real.sqrt (U.eigenvalue j)
  let Craw := coordinateChangeRectangleMeanZeroSineModeLipschitzConstant U j
  let Cmode := coordinateChangeRectangleMeanZeroSineScaleConstant U
  let C1 := coordinateChangeRectangleSineC1Constant U
  have hC1 : 0 < C1 := coordinateChangeRectangleSineC1Constant_pos U
  have hroot : 0 < Real.sqrt (U.eigenvalue j) :=
    Real.sqrt_pos.2 (U.eigenvalue_pos j)
  have hd : 0 < d := by dsimp [d, C1]; positivity
  have hmodeBound : (Craw : ℝ) ≤ Cmode * Real.sqrt (U.eigenvalue j) := by
    exact coordinateChangeRectangleMeanZeroSineMode_lipschitzConstant_le U j
  intro x y
  have hLip := coordinateChangeRectangleMeanZeroSineMode_lipschitz U j
  have hdist := hLip.dist_le_mul x y
  rw [Real.dist_eq] at hdist
  have hxy : dist x y = max |x.1 - y.1| |x.2 - y.2| := by
    rw [dist_eq_norm, Prod.norm_def]
    simp [Real.norm_eq_abs, max_comm]
  rw [hxy] at hdist
  have hmax : 0 ≤ max |x.1 - y.1| |x.2 - y.2| := by positivity
  have hraw :
      |coordinateChangeRectangleMeanZeroSineMode U j x -
        coordinateChangeRectangleMeanZeroSineMode U j y| ≤
        (Cmode * Real.sqrt (U.eigenvalue j)) *
          max |x.1 - y.1| |x.2 - y.2| := by
    exact hdist.trans (mul_le_mul_of_nonneg_right hmodeBound hmax)
  have hratio :
      (Cmode * Real.sqrt (U.eigenvalue j)) / d =
        coordinateChangeRectangleMeanZeroSineTestLipschitzConstant U := by
    dsimp [d, Cmode, C1, coordinateChangeRectangleMeanZeroSineTestLipschitzConstant]
    field_simp [ne_of_gt hC1, ne_of_gt hroot]
  have hscaled :
      |coordinateChangeRectangleMeanZeroSineModeNormalized U j x -
        coordinateChangeRectangleMeanZeroSineModeNormalized U j y| =
      |coordinateChangeRectangleMeanZeroSineMode U j x -
        coordinateChangeRectangleMeanZeroSineMode U j y| / d := by
    dsimp [coordinateChangeRectangleMeanZeroSineModeNormalized, d]
    rw [show coordinateChangeRectangleMeanZeroSineMode U j x / d -
        coordinateChangeRectangleMeanZeroSineMode U j y / d =
        (coordinateChangeRectangleMeanZeroSineMode U j x -
          coordinateChangeRectangleMeanZeroSineMode U j y) / d by ring]
    rw [abs_div, abs_of_pos hd]
  rw [hscaled]
  calc
    _ ≤ ((Cmode * Real.sqrt (U.eigenvalue j)) *
        max |x.1 - y.1| |x.2 - y.2|) / d :=
      div_le_div_of_nonneg_right hraw hd.le
    _ = coordinateChangeRectangleMeanZeroSineTestLipschitzConstant U *
        max |x.1 - y.1| |x.2 - y.2| := by
      rw [← hratio]
      ring

/-- A normalized mean-zero mode is Lipschitz and compactly supported. -/
theorem coordinateChangeRectangleMeanZeroSineModeNormalized_admissible
    (U : CorrectionRectangle) (j : ℕ × ℕ) :
    HasCompactSupport (coordinateChangeRectangleMeanZeroSineModeNormalized U j) ∧
      (∫ x, coordinateChangeRectangleMeanZeroSineModeNormalized U j x = 0) ∧
      Continuous (coordinateChangeRectangleMeanZeroSineModeNormalized U j) ∧
      (∀ x y,
        |coordinateChangeRectangleMeanZeroSineModeNormalized U j x -
          coordinateChangeRectangleMeanZeroSineModeNormalized U j y| ≤
          coordinateChangeRectangleMeanZeroSineTestLipschitzConstant U *
            max |x.1 - y.1| |x.2 - y.2|) := by
  constructor
  · apply HasCompactSupport.of_support_subset_isCompact
      (coordinateChangeRectangleFixedModeCompact_isCompact U)
      (coordinateChangeRectangleMeanZeroSineModeNormalized_support U j)
  constructor
  · exact coordinateChangeRectangleMeanZeroSineModeNormalized_integral U j
  constructor
  · exact coordinateChangeRectangleMeanZeroSineModeNormalized_continuous U j
  · exact coordinateChangeRectangleMeanZeroSineModeNormalized_lipschitz U j

/-- Explicit Good core for the physical fixed-mode reference pairing. -/
def coordinateChangeReferenceFixedModeGoodCore
    (L : StationaryErgodicLozengeLaw) (U : CorrectionRectangle)
    (k : ℕ+) (ε : ℝ) : Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching :=
  physicalPalmSection ∩
    coordinateChangeReferenceLipschitzSuccessEvent L
      (coordinateChangeRectangleFixedModeCompact U) k
      (coordinateChangeRectangleMeanZeroSineTestLipschitzConstant U) ε

/-- The fixed-mode Good core and its success event have the same restricted Palm mass. -/
theorem coordinateChangeReferenceFixedModeGoodCore_mass_eq
    (L : StationaryErgodicLozengeLaw) (U : CorrectionRectangle)
    (k : ℕ+) (ε : ℝ) :
    ((L.measure.restrict physicalPalmSection).real
      (coordinateChangeReferenceFixedModeGoodCore L U k ε)) =
      ((L.measure.restrict physicalPalmSection).real
        (coordinateChangeReferenceLipschitzSuccessEvent L
          (coordinateChangeRectangleFixedModeCompact U) k
          (coordinateChangeRectangleMeanZeroSineTestLipschitzConstant U) ε)) := by
  let μ := L.measure.restrict physicalPalmSection
  have hleft : μ (coordinateChangeReferenceFixedModeGoodCore L U k ε) =
      L.measure (physicalPalmSection ∩
        coordinateChangeReferenceLipschitzSuccessEvent L
          (coordinateChangeRectangleFixedModeCompact U) k
          (coordinateChangeRectangleMeanZeroSineTestLipschitzConstant U) ε) := by
    dsimp [μ, coordinateChangeReferenceFixedModeGoodCore]
    rw [Measure.restrict_apply' physicalPalmSection_measurable]
    congr 1
    ext M
    simp [and_assoc, and_left_comm, and_comm]
  have hright : μ (coordinateChangeReferenceLipschitzSuccessEvent L
      (coordinateChangeRectangleFixedModeCompact U) k
      (coordinateChangeRectangleMeanZeroSineTestLipschitzConstant U) ε) =
      L.measure (physicalPalmSection ∩
        coordinateChangeReferenceLipschitzSuccessEvent L
          (coordinateChangeRectangleFixedModeCompact U) k
          (coordinateChangeRectangleMeanZeroSineTestLipschitzConstant U) ε) := by
    dsimp [μ]
    rw [Measure.restrict_apply' physicalPalmSection_measurable]
    simp [Set.inter_comm]
  simp only [Measure.real]
  rw [hleft, hright]

/-- Every point of the fixed-mode Good core lies in the Palm section and obeys the
coordinate-change pairing bound. -/
theorem coordinateChangeReferenceFixedModeGoodCore_subset
    (L : StationaryErgodicLozengeLaw) (U : CorrectionRectangle)
    (k : ℕ+) (ε : ℝ) :
    coordinateChangeReferenceFixedModeGoodCore L U k ε ⊆
      physicalPalmSection ∩
        coordinateChangeReferenceLipschitzSuccessEvent L
          (coordinateChangeRectangleFixedModeCompact U) k
          (coordinateChangeRectangleMeanZeroSineTestLipschitzConstant U) ε :=
  Set.Subset.rfl

/-- The local fixed-rectangle error tends to zero in probability for every s>2, using only
the direct Lipschitz Palm clause. -/
theorem coordinateChangeReferenceCoordinate_fixedModeSobolevClause
    (L : StationaryErgodicLozengeLaw)
    (hvar : HmsosDiagonalHeightSecondMoment L)
    (U : CorrectionRectangle) (s : ℝ) (hs : 2 < s) :
    ∃ Cloc : ℝ, 0 ≤ Cloc ∧ ∀ δ : ℝ, 0 < δ →
      Filter.Tendsto
        (fun n : ℕ => ((L.measure.restrict physicalPalmSection).real
          {M | ∑' j : ℕ × ℕ, (1 + U.eigenvalue j) ^ (-s) *
            ((coordinateChangeRectangleSineC1Constant U *
                Real.sqrt (U.eigenvalue j)) *
              (TiltedIsing.testPairing (coordinateChangePalmReferenceHeightMeasure L)
                  ⟨n + 1, Nat.succ_pos n⟩
                  (coordinateChangeProductTest
                    (coordinateChangeRectangleMeanZeroSineModeNormalized U j))
                  (physicalPalmReferenceHeight M) -
                coordinateChangeReferenceIntegral M (coordinateChangeAlpha L)
                  (coordinateChangeRectangleMeanZeroSineModeNormalized U j)
                  ((n : ℝ) + 1))) ^ 2 < δ}) /
            lozengeOrientationDensity L 2)
        atTop (𝓝 1) := by
  let K := coordinateChangeRectangleFixedModeCompact U
  let Ctest := coordinateChangeRectangleMeanZeroSineTestLipschitzConstant U
  let F : ℕ × ℕ → DiagonalPoint → ℝ :=
    coordinateChangeRectangleMeanZeroSineModeNormalized U
  let scale : ℕ × ℕ → ℝ := fun j =>
    coordinateChangeRectangleSineC1Constant U * Real.sqrt (U.eigenvalue j)
  have hC1 : 0 < coordinateChangeRectangleSineC1Constant U :=
    coordinateChangeRectangleSineC1Constant_pos U
  have hCmean : 0 < coordinateChangeRectangleMeanZeroSineScaleConstant U := by
    dsimp [coordinateChangeRectangleMeanZeroSineScaleConstant]
    have harea : 0 ≤ U.measure.real Set.univ := ENNReal.toReal_nonneg
    positivity
  have hCtest : 0 < Ctest := by
    dsimp [Ctest, coordinateChangeRectangleMeanZeroSineTestLipschitzConstant]
    exact div_pos hCmean hC1
  have hK : IsCompact K := coordinateChangeRectangleFixedModeCompact_isCompact U
  obtain ⟨Cloc, hCloc, hreference⟩ :=
    coordinateChangeReferenceCoordinate_lipschitzTestClause
      L hvar K hK Ctest hCtest
  have hF (j : ℕ × ℕ) : Continuous (F j) := by
    dsimp [F]
    exact coordinateChangeRectangleMeanZeroSineModeNormalized_continuous U j
  have hcompact (j : ℕ × ℕ) : HasCompactSupport (F j) := by
    dsimp [F]
    apply HasCompactSupport.of_support_subset_isCompact hK
    exact coordinateChangeRectangleMeanZeroSineModeNormalized_support U j
  have hzero (j : ℕ × ℕ) : ∫ x, F j x = 0 := by
    dsimp [F]
    exact coordinateChangeRectangleMeanZeroSineModeNormalized_integral U j
  have hsupport (j : ℕ × ℕ) (x : DiagonalPoint) (hx : x ∉ K) : F j x = 0 := by
    have hsupp := coordinateChangeRectangleMeanZeroSineModeNormalized_support U j
    have hnot : x ∉ Function.support (F j) := by
      intro hmem
      exact hx (by simpa [F, K] using hsupp hmem)
    simpa [Function.mem_support] using hnot
  have hLip (j : ℕ × ℕ) (x y : DiagonalPoint) :
      |F j x - F j y| ≤ Ctest * max |x.1 - y.1| |x.2 - y.2| := by
    dsimp [F, Ctest]
    exact coordinateChangeRectangleMeanZeroSineModeNormalized_lipschitz U j x y
  have hscale_nonneg (j : ℕ × ℕ) : 0 ≤ scale j := by
    dsimp [scale]
    positivity
  have hscale_bound (j : ℕ × ℕ) :
      scale j ≤ coordinateChangeRectangleSineC1Constant U *
        Real.sqrt (U.eigenvalue j) := by
    rfl
  let Good : ℝ → ℕ → Set TiltedIsing.Impl.Dimers.PlaneHoneycombMatching :=
    fun ε n => coordinateChangeReferenceFixedModeGoodCore L U
      ⟨n + 1, Nat.succ_pos n⟩ ε
  have hGood_mass : ∀ ε, 0 < ε →
      Filter.Tendsto
        (fun n => ((L.measure.restrict physicalPalmSection).real (Good ε n)) /
          lozengeOrientationDensity L 2) atTop (𝓝 1) := by
    intro ε hε
    have hmass := hreference ε hε
    have hmassEq (n : ℕ) :
        ((L.measure.restrict physicalPalmSection).real (Good ε n)) =
          ((L.measure.restrict physicalPalmSection).real
            (coordinateChangeReferenceLipschitzSuccessEvent L K
              (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) Ctest ε)) := by
      simpa [Good, K, Ctest] using
        coordinateChangeReferenceFixedModeGoodCore_mass_eq L U
          ⟨n + 1, Nat.succ_pos n⟩ ε
    exact hmass.congr' (Filter.Eventually.of_forall fun n => by
      rw [← hmassEq n])
  have hGood_subset : ∀ ε n, 0 < ε →
      Good ε n ⊆ physicalPalmSection ∩
        coordinateChangeReferenceLipschitzSuccessEvent L K
          ⟨n + 1, Nat.succ_pos n⟩ Ctest ε := by
    intro ε n hε
    simpa [Good, K, Ctest] using
      coordinateChangeReferenceFixedModeGoodCore_subset L U
        ⟨n + 1, Nat.succ_pos n⟩ ε
  refine ⟨Cloc, hCloc, ?_⟩
  intro δ hδ
  have hprob := coordinateChangeSobolevEnergy_tendstoInProbability_of_lipschitzFamily
    L K U s Ctest Cloc hs hCtest hCloc F scale
    hF hcompact hzero hsupport hLip hscale_nonneg hscale_bound
    Good hGood_mass hGood_subset δ hδ
  simpa [F, scale, K, Ctest, Good] using hprob

end TiltedIsing.Impl.Transfer

end
