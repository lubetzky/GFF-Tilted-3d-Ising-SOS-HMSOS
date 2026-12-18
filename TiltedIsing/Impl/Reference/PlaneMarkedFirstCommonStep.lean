-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneMarkedWeightedCarry
public import TiltedIsing.Impl.Reference.PlaneMarkedConnectedDifference
import TiltedIsing.Impl.Reference.PositionPlaneSourceStep
import Mathlib.Tactic

/-! # Fixed-ratio comparison of centered marked plane shells -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The marked plane shell difference at common ratios contracts the centered
marked difference up to the unary and connected prices, and charges a change
of the ordinary input to the marked input mass. The local output rows are common. Different relevant input rows pay a
one-step Taylor price. -/
theorem selectedPositionPlaneMarkedShell_differenceMass_le_of_weighted
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ‖(nativeDivisor D g j)⁻¹‖ ≤ 201/200 →
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ρ : ℝ, 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      ∀ {I C : Fin 2 → Type} (labels : NativePositionWordLabels I)
        (contacts : NativePositionWordLabels C) (U V : NativePositionWords labels) (a : ∀ m, C m → ℂ),
      (∀ n l k, (labels.directions n l k).length ≤ 2) →
      (∀ n l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U n l).variation) < ⊤) →
      (∀ n l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V n l).variation) < ⊤) →
      let E (m : Fin 2) := ∑' l, max
        (nativePositionPlaneLabelMass κ ρ R (labels.directions m l) (U m l))
        (nativePositionPlaneLabelMass κ ρ R (labels.directions m l) (V m l))
      let Δ (m : Fin 2) := nativeJetPlaneFamilyMass (labels.degree m) κ ρ R R
        (labels.directions m) ((U - V) m)
      ENNReal.ofReal θ * E 0 ≤ 1/2 →
      let new := nativePositionShellWordLabels labels contacts
      let rows := nativePositionShellRowsP labels contacts D g j
      let T := ENNReal.ofReal (nativePositionPlaneTrimConstant κ)
      nativeJetPlaneFamilyMass (new.degree 1) κ ρ (R/2) (R/2) (new.directions 1)
        (rows U a 1 - rows V a 1) ≤
      ((3/5 : ℝ≥0∞) + ENNReal.ofReal (512*Γ/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) +
        64*T*ENNReal.ofReal θ*E 0) * Δ 1 + 256*T*ENNReal.ofReal θ*E 1*Δ 0 +
        32*T*nativePositionPlaneRelevantMass labels κ ρ R 1 (U - V) := by
  classical
  obtain ⟨Γu, κu, hΓu, hκu, hUnary⟩ := nativePositionShellRowsP_unary_differenceMass_le P
  obtain ⟨θ, Γc, κc, hθ, hΓc, hκc, hConnected⟩ :=
    selectedPositionPlaneMarkedConnectedSeries_difference_mass_le P
  refine ⟨θ, max Γu Γc, min κu κc, hθ, hΓu.trans (le_max_left ..), lt_min hκu hκc, ?_⟩
  intro i g j D R hz hDiv κ hκ hcap ρ hρ hρΓ I C labels contacts U V a
    hDirs hU hV E Δ hE new rows T
  let Γ := max Γu Γc
  let A := (24/25 : ℝ) * ρ
  let d (m : Fin 2) := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
  have hA : 0 < A := by dsimp [A]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hRoot : Real.sqrt (1/2 : ℝ) ≤ 71/100 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 71/100)]
    norm_num
  have hReserve : ρ * Real.sqrt (1/2) + A/4 ≤ A := by
    dsimp only [A]
    nlinarith [mul_le_mul_of_nonneg_left hRoot hρ.le]
  have hSqrt (x : ℝ) (hx : x ≤ Γ) : Real.sqrt x ≤ A/4 := by
    have hMon := Real.sqrt_le_sqrt hx
    dsimp only [A]
    linarith [Real.sqrt_nonneg Γ]
  have hGram : Γu ≤ (A/4)^2 := by
    have h := hSqrt Γu (le_max_left ..)
    nlinarith [Real.sq_sqrt (zero_le_one.trans hΓu), Real.sqrt_nonneg Γu]
  have hConn : ρ * Real.sqrt (1/2) + 4 * Real.sqrt Γc ≤ A := by
    have hc := Real.sqrt_le_sqrt (le_max_right Γu Γc)
    dsimp only [A]
    nlinarith [mul_le_mul_of_nonneg_left hRoot hρ.le]
  have hdA (m : Fin 2) : A * Real.sqrt ‖d m‖ ≤ ρ := by
    have hd : ‖d m‖ ≤ 201/200 := by
      dsimp only [d]
      split
      · simp only [norm_one]; norm_num
      · exact hDiv
    have h : Real.sqrt ‖d m‖ ≤ 25/24 := by
      rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 25/24)]
      linarith
    calc
      _ ≤ A * (25/24) := mul_le_mul_of_nonneg_left h hA.le
      _ = ρ := by dsimp only [A]; ring
  let price (m : Fin 2) (l : I m)
      (μ : VectorMeasure ((Fin (labels.degree m l) ⊕ Fin m.val) → ℝ × ℝ) ℂ) :=
    ENNReal.ofReal (A^(labels.degree m l) * (Real.sqrt R)^(labels.degree m l) *
      R^(ordinaryJetOrder (labels.directions m l) + m.val) / R^2) *
      ∫⁻ x, referencePlanar_steinerWeight κ (R • x)
        ∂((d m ^ (labels.degree m l/2)) • μ).variation
  have hPrice (m : Fin 2) (l : I m) (μ : VectorMeasure _ ℂ) :
      price m l μ ≤ nativePositionPlaneLabelMass κ ρ R (labels.directions m l) μ :=
    nativePositionPlane_smul_labelMass_le (labels.even m l) _ A ρ R hA.le hR
      (d m) (hdA m) _ _
  have hActivity (m : Fin 2) :
      (∑' l, max (price m l (U m l)) (price m l (V m l))) ≤ E m :=
    ENNReal.tsum_le_tsum fun l => max_le_max (hPrice m l _) (hPrice m l _)
  have hDifference (m : Fin 2) : (∑' l, price m l (U m l - V m l)) ≤ Δ m :=
    ENNReal.tsum_le_tsum fun l => hPrice m l _
  have hSmall := (mul_le_mul' (le_refl (ENNReal.ofReal θ)) (hActivity 0)).trans hE
  let mass (l : NativePositionShellLabel labels (C := C) 1) :=
    nativePositionPlaneLabelMass κ ρ (R/2) (new.directions 1 l) (rows U a 1 l - rows V a 1 l)
  let wick (r : ℕ) := ∑' p : NativePositionShellTuple I 1 r,
    ∑' l : NativePositionWickBranch labels 1 p, mass (.wick r p l.1.val l.1.property l.2)
  have hSplit : (∑' l, mass l) = (∑' l : I 1, ∑' b, mass (.carry l b)) +
      wick 0 + ∑' n, wick (n+1) := by
    rw [nativePositionShellLabel_tsum]
    change (∑' l : I 1, ∑' b, mass (.carry l b)) + ((∑' r, wick r) + ∑' c : C 1, mass (.contact c)) = _
    have hContact (c : C 1) : mass (.contact c) = 0 := by
      have hSame : rows U a 1 (.contact c) = rows V a 1 (.contact c) := rfl
      unfold mass
      rw [hSame, sub_self]
      simp [nativePositionPlaneLabelMass]
    simp only [hContact, tsum_zero, add_zero]
    rw [tsum_eq_zero_add' (f := wick) ENNReal.summable, add_assoc]
  have hCarry :
      (∑' l : I 1, ∑' b, mass (.carry l b)) ≤
        (3/5 : ℝ≥0∞) * nativePositionPlaneIrrelevantMass labels κ ρ R 1 (U - V) +
          32*T*nativePositionPlaneRelevantMass labels κ ρ R 1 (U - V) := by
    unfold nativePositionPlaneIrrelevantMass nativePositionPlaneRelevantMass
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro l
    let trim := nativePositionCarryTrim labels l
    have h := trim.marked_carry_difference_le_of_weighted
      (labels.positive 1 l) (labels.even 1 l) κ ρ R hκ hρ.le hR
      (U 1 l) (V 1 l) (hU 1 l) (hV 1 l) (nativeDivisor D g j)⁻¹ (hDiv.trans (by norm_num))
    have hRow (b : trim.Branch) :
        mass (.carry l b) =
          nativePositionPlaneLabelMass κ ρ (R/2) (trim.directions b)
            (trim.measure nativePositionTrimGeometryP ((nativeDivisor D g j)⁻¹ ^ (labels.degree 1 l/2) • U 1 l) b -
              trim.measure nativePositionTrimGeometryP ((nativeDivisor D g j)⁻¹ ^ (labels.degree 1 l/2) • V 1 l) b) := by
      simp only [mass, new, rows, nativePositionShellWordLabels, nativePositionShellRowsP,
        nativePositionShellCoefficients, trim, show (1 : Fin 2) ≠ 0 by decide, ite_false,
        inv_one, one_pow, one_smul] <;> rfl
    simp_rw [hRow]
    by_cases hl : 3 ≤ labels.degree 1 l/2 + (ordinaryJetOrder (labels.directions 1 l) + 1)
    · simpa only [NativePositionIrrelevantLabel, Fin.val_one, if_pos hl, mul_zero, add_zero,
        Pi.sub_apply, T] using h
    · simpa only [NativePositionIrrelevantLabel, Fin.val_one, if_neg hl, mul_zero, zero_add,
        Pi.sub_apply, T] using h
  have hIrr : nativePositionPlaneIrrelevantMass labels κ ρ R 1 (U - V) ≤ Δ 1 := by
    unfold nativePositionPlaneIrrelevantMass Δ nativeJetPlaneFamilyMass
    apply ENNReal.tsum_le_tsum
    intro l
    split_ifs <;> simp [nativePositionPlaneLabelMass]
  have hu := hUnary i g j hz κ hκ (hcap.trans (min_le_left ..)) labels contacts 1 U V a a
    ρ A hρ.le hA (by simpa using hReserve) hGram (hDirs 1) (hU 1) (hV 1)
  have hUnary' : wick 0 ≤ ENNReal.ofReal (512*Γu/A^2 * nativePositionPlaneTrimConstant κ) *
      (∑' l, price 1 l (U 1 l - V 1 l)) := hu
  have hc := hConnected i g j hz κ hκ (hcap.trans (min_le_right ..)) labels U V ρ A hρ.le
    hDirs hConn hU hV hSmall
  have hUnaryFactor : ENNReal.ofReal (512*Γu/A^2 * nativePositionPlaneTrimConstant κ) ≤
      ENNReal.ofReal (512*Γ/A^2 * nativePositionPlaneTrimConstant κ) := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith [le_max_left Γu Γc]) (sq_nonneg A))
      (nativePositionPlaneTrimConstant_nonneg κ)
  have hConnected' : (∑' n, wick (n+1)) ≤
      (8*T) * (32*ENNReal.ofReal θ*E 1*Δ 0 + 8*ENNReal.ofReal θ*E 0*Δ 1) := by
    apply (nativePositionShellRowsP_markedConnected_differenceMass_le labels contacts D g j κ ρ
      U V a a).trans
    refine hc.trans (mul_le_mul' le_rfl (add_le_add ?_ ?_))
    · exact mul_le_mul' (mul_le_mul' le_rfl (hActivity 1)) (hDifference 0)
    · exact mul_le_mul' (mul_le_mul' le_rfl (hActivity 0)) (hDifference 1)
  change (∑' l, mass l) ≤ _
  rw [hSplit]
  refine (add_le_add (add_le_add (hCarry.trans (add_le_add (mul_le_mul' le_rfl hIrr) le_rfl))
    (hUnary'.trans (mul_le_mul' hUnaryFactor (hDifference 1)))) hConnected').trans_eq ?_
  change _ = ((3/5 : ℝ≥0∞) + ENNReal.ofReal (512*Γ/A^2 * nativePositionPlaneTrimConstant κ) +
    64*T*ENNReal.ofReal θ*E 0)*Δ 1 + 256*T*ENNReal.ofReal θ*E 1*Δ 0 +
      32*T*nativePositionPlaneRelevantMass labels κ ρ R 1 (U - V)
  rw [mul_add, add_mul, add_mul, show (64 : ℝ≥0∞) = 8*8 by norm_num,
    show (256 : ℝ≥0∞) = 8*32 by norm_num]
  ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
