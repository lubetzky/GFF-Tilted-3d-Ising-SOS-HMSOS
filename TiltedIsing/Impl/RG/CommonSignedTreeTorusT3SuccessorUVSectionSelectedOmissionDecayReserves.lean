-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionSelectedOmissionProfileAtReserves
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionExceptionalPinProfiles
import Mathlib.Tactic

/-! # Uniform decay reserves for selected omission profiles -/

public section

open Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

namespace TiltedIsing.Impl.RG.Packet3

/-- The shape bound converts the long omission's systole reserve into the selected rate. -/
theorem s8SelectedOmissionLongReserve_of_receiver
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) {Nseed : ℕ} {β rate : ℝ}
    (x : S8ReceiverTuple S Nseed β)
    (hRateBound : rate ≤ S.κ.val * Real.sqrt (2 * S.H.val)) :
    let d := (s8DatumOfTuple S x).toPhysicalDatum
    let sc := S.s.val / 2
    let N := (d.T.scale : ℝ)
    Real.exp (-((S.κ.val * Real.sqrt (48 * S.H.val ^ 2)) *
        Real.sqrt (sc * (vacuumTreeSystole d.T / 4)))) ≤
      Real.exp (-rate * Real.sqrt (N * sc)) := by
  classical
  let d := (s8DatumOfTuple S x).toPhysicalDatum
  let sc : ℝ := S.s.val / 2
  let N : ℝ := d.T.scale
  have hH : 0 < S.H.val := S.H.property
  have hκ : 0 < S.κ.val := S.κ.property
  have hsc : 0 < sc := by dsimp [sc]; exact half_pos S.s.property
  have hN : 0 < N := by
    dsimp [N, d]
    exact_mod_cast x.p.T.scale.2
  have h24H : 0 < 24 * S.H.val := by positivity
  have hSystole : N / (24 * S.H.val) ≤ vacuumTreeSystole d.T / 4 := by
    dsimp [N, d]
    exact vacuumTreeSystole_quarter_ge (F.D.slice β) x.p.hT
      ((F.D.shapeConstant_bound β x.p.hβ).trans S.shape)
  have hSystoleScaled : sc * (N / (24 * S.H.val)) ≤
      sc * (vacuumTreeSystole d.T / 4) :=
    mul_le_mul_of_nonneg_left hSystole hsc.le
  have hRoot : Real.sqrt (sc * (N / (24 * S.H.val))) ≤
      Real.sqrt (sc * (vacuumTreeSystole d.T / 4)) :=
    Real.sqrt_le_sqrt hSystoleScaled
  have h48 : Real.sqrt (48 * S.H.val ^ 2) =
      Real.sqrt (2 * S.H.val) * Real.sqrt (24 * S.H.val) := by
    calc
      _ = Real.sqrt ((2 * S.H.val) * (24 * S.H.val)) := by
        congr 1
        ring
      _ = _ := Real.sqrt_mul (by positivity : 0 ≤ 2 * S.H.val) (24 * S.H.val)
  have hCancel : Real.sqrt (24 * S.H.val) *
      Real.sqrt (N / (24 * S.H.val)) = Real.sqrt N := by
    rw [← Real.sqrt_mul (le_of_lt h24H) (N / (24 * S.H.val))]
    congr 1
    field_simp [ne_of_gt h24H]
  have hSplit : Real.sqrt (sc * (N / (24 * S.H.val))) =
      Real.sqrt sc * Real.sqrt (N / (24 * S.H.val)) :=
    Real.sqrt_mul hsc.le (N / (24 * S.H.val))
  have hNsc : Real.sqrt (N * sc) = Real.sqrt N * Real.sqrt sc :=
    Real.sqrt_mul hN.le sc
  have hFactor : Real.sqrt (48 * S.H.val ^ 2) *
      Real.sqrt (sc * (N / (24 * S.H.val))) =
      Real.sqrt (2 * S.H.val) * Real.sqrt (N * sc) := by
    rw [h48, hSplit]
    calc
      (Real.sqrt (2 * S.H.val) * Real.sqrt (24 * S.H.val)) *
          (Real.sqrt sc * Real.sqrt (N / (24 * S.H.val))) =
          Real.sqrt (2 * S.H.val) *
            (Real.sqrt (24 * S.H.val) * Real.sqrt (N / (24 * S.H.val))) *
              Real.sqrt sc := by ring
      _ = Real.sqrt (2 * S.H.val) * Real.sqrt N * Real.sqrt sc := by rw [hCancel]
      _ = Real.sqrt (2 * S.H.val) * (Real.sqrt N * Real.sqrt sc) := by ring
      _ = Real.sqrt (2 * S.H.val) * Real.sqrt (N * sc) := by rw [← hNsc]
  have hRateRoot : rate * Real.sqrt (N * sc) ≤
      (S.κ.val * Real.sqrt (2 * S.H.val)) * Real.sqrt (N * sc) :=
    mul_le_mul_of_nonneg_right hRateBound (Real.sqrt_nonneg _)
  have hExponent : rate * Real.sqrt (N * sc) ≤
      (S.κ.val * Real.sqrt (48 * S.H.val ^ 2)) *
        Real.sqrt (sc * (vacuumTreeSystole d.T / 4)) := by
    calc
      _ ≤ (S.κ.val * Real.sqrt (2 * S.H.val)) * Real.sqrt (N * sc) := hRateRoot
      _ = (S.κ.val * Real.sqrt (48 * S.H.val ^ 2)) *
          Real.sqrt (sc * (N / (24 * S.H.val))) := by
        calc
          _ = S.κ.val *
              (Real.sqrt (2 * S.H.val) * Real.sqrt (N * sc)) := by ring
          _ = S.κ.val *
              (Real.sqrt (48 * S.H.val ^ 2) *
                Real.sqrt (sc * (N / (24 * S.H.val)))) := by rw [← hFactor]
          _ = _ := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left hRoot
          (mul_nonneg hκ.le (Real.sqrt_nonneg _))
  apply Real.exp_le_exp.mpr
  nlinarith [hExponent]

/-- A single scale floor supplies both the long geometric reserve and the exceptional
reserve, uniformly over every selected receiver above that floor. -/
theorem s8SelectedOmissionDecayReserves_of_scaleFloor
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (Nseed : ℕ) {η rate : ℝ}
    (hη : 0 < η) (hRate : 0 ≤ rate)
    (hRateBound : rate ≤ S.κ.val * Real.sqrt (2 * S.H.val))
    (hExceptionalFloor :
      (4 * rate ^ 2 * (S.s.val / 2)) / (η ^ 2 * F.D.cstar ^ 2) ≤
        (Nseed : ℝ)) :
    ∀ᶠ β : ℝ in atTop,
      ∀ x : S8ReceiverTuple S Nseed β,
          let d := (s8DatumOfTuple S x).toPhysicalDatum
          let sc := S.s.val / 2
          let N := (d.T.scale : ℝ)
          Real.exp (-((S.κ.val * Real.sqrt (48 * S.H.val ^ 2)) *
              Real.sqrt (sc * (vacuumTreeSystole d.T / 4)))) ≤
              Real.exp (-rate * Real.sqrt (N * sc)) ∧
            Real.exp (-(η / 2) * ((F.D.slice β).cstar * N)) ≤
              Real.exp (-rate * Real.sqrt (N * sc)) := by
  have hExceptional := selectedOmissionExceptionalReserve_of_scaleFloor
    S Nseed hη hRate hExceptionalFloor
  filter_upwards [hExceptional] with β hExceptionalβ
  intro x
  have hLong := s8SelectedOmissionLongReserve_of_receiver S x hRateBound
  have hExcβ := hExceptionalβ x
  dsimp only at hExcβ
  have hExcβ' : Real.exp (-(η / 2) *
      ((F.D.slice β).cstar * ((s8DatumOfTuple S x).toPhysicalDatum.T.scale : ℝ))) ≤
      Real.exp (-rate * Real.sqrt
        (((s8DatumOfTuple S x).toPhysicalDatum.T.scale : ℝ) * (S.s.val / 2))) := by
    convert hExcβ using 1
    all_goals ring_nf
  dsimp only
  exact ⟨hLong, hExcβ'⟩

end TiltedIsing.Impl.RG.Packet3
