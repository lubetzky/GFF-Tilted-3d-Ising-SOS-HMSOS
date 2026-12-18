-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardOrdinaryShellAmplification
public import TiltedIsing.Impl.RG.WardOrdinaryPositiveStability
public import TiltedIsing.Impl.RG.WardOrdinaryUnaryStability
import TiltedIsing.Impl.Reference.PlaneRowsZero
import TiltedIsing.Impl.Reference.PositionOrdinaryLogReadout
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

private theorem ordinaryPretrimRow_zero {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (G : NativePositionShellGeometry) :
    wardOrdinaryPretrimRow labels G (0 : NativePositionWords labels) = 0 := by
  funext l
  rcases l with l | ⟨r, p, K⟩
  · rfl
  change nativePositionOrdinaryTupleRows labels G 0 p K.val = 0
  unfold nativePositionOrdinaryTupleRows NativePositionRetainedSubset.coefficient
  dsimp only
  apply Finset.sum_eq_zero
  intro H _
  unfold nativePositionPlacedHistoryRow nativePositionConnectedHistoryRow
  rw [referenceUV_coefficientProduct_eq_zero_of_exists _ 0 rfl, pinnedHistoryPushforward_zero]

private theorem cancel_four (x y : ℝ≥0∞) (h : 4*x ≤ 4*y) : x ≤ y :=
  (ENNReal.mul_le_mul_iff_right (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)).mp h

/-- Below the ordinary activity threshold a common torus shell
amplifies its signed incoming discrepancy by a finite constant
uniform in the period and the active depth. -/
theorem selectedWardOrdinaryShell_amplification_le_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      let T := (packet7InitialRadius D/2)*L
      ∀ [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
        {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U V : NativePositionWords labels)
        (ρ : ℝ), 0 < ρ → 16*Real.sqrt Γ ≤ ρ →
      ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 9/8 →
      (∀ l k, (labels.directions 0 l k).length ≤ 2) →
      (∀ l, IsFiniteMeasure (U 0 l).variation) → (∀ l, IsFiniteMeasure (V 0 l).variation) →
      let mass := nativeJetFamilyMass (labels.degree 0) T κ ρ R R (labels.directions 0)
      ENNReal.ofReal θ*(mass (U 0)+mass (V 0)) ≤ 1/2 →
      let out := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      nativeJetFamilyMass (out.degree 0) T κ ρ (R/2) (R/2) (out.directions 0)
        (nativePositionShellRowsT_withContacts labels D g j L U 0 -
          nativePositionShellRowsT_withContacts labels D g j L V 0) ≤ C * mass (U 0-V 0) := by
  obtain ⟨θ, Γp, κp, hθ, hΓp, hκp, hPos⟩ := selectedWardOrdinaryPositive_pretrimDifference_le_of_activity P
  obtain ⟨Γu, κu, hΓu, hκu, hUnary⟩ := selectedWardOrdinaryUnary_pretrimDifference_le P
  let Γ := max Γp Γu
  refine ⟨θ, Γ, min κp κu, hθ, hΓp.trans (le_max_left ..), lt_min hκp hκu, ?_⟩
  intro κ hκ hCap
  obtain ⟨C, hC, hTrim⟩ := wardOrdinaryShell_amplification_le_of_pretrimMass κ hκ
  refine ⟨C*42, ENNReal.mul_lt_top hC (by norm_num), ?_⟩
  intro i g j D R hz L hL T _ _ _ I labels U V ρ hρ hReserve hDiv hDirs hU hV mass hSmall out
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let a := (3/4:ℝ)*ρ
  let tor := wardOrdinaryPretrimRow labels (nativePositionShellGeometryT D g j L)
  let M := nativeJetFamilyMass (m := 0) (wardOrdinaryPretrimDegree labels) T κ a R R (wardOrdinaryPretrimDirs labels)
  let price := fun l : I 0 => nativeJetMass (m := 0) T κ ρ R R (labels.directions 0 l)
  let e (X Y : NativePositionWords labels) (l : I 0) := max (price l (X 0 l)) (price l (Y 0 l))
  have hFin : mass (U 0)+mass (V 0) < ⊤ := by
    by_contra! h
    rw [top_unique h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hθ).ne'] at hSmall
    exact (not_le_of_gt (by norm_num : (1/2 : ℝ≥0∞) < ⊤)) hSmall
  have hP (X Y : NativePositionWords labels) (hX : ∀ l, IsFiniteMeasure (X 0 l).variation)
      (hY : ∀ l, IsFiniteMeasure (Y 0 l).variation) (hs : ENNReal.ofReal θ * (mass (X 0)+mass (Y 0)) ≤ 1/2) :
      M (tor X-tor Y) ≤ 42 * mass (X 0-Y 0) := by
    have ha : 0 ≤ a := by dsimp only [a]; positivity
    have hAp : a + 4*Real.sqrt Γp ≤ ρ := by
      dsimp only [a]
      linarith [Real.sqrt_le_sqrt (le_max_left Γp Γu)]
    have hAu : Γu ≤ (ρ/4)^2 := by
      rw [← Real.sq_sqrt (zero_le_one.trans hΓu)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith [Real.sqrt_le_sqrt (le_max_right Γp Γu)]) 2
    have he : (∑' l, e X Y l) ≤ mass (X 0)+mass (Y 0) := by
      unfold mass nativeJetFamilyMass
      rw [← ENNReal.tsum_add]
      exact ENNReal.tsum_le_tsum fun l => max_le (le_self_add ..) (le_add_self ..)
    let w (l : WardOrdinaryPretrimLabel labels) :=
      ENNReal.ofReal ((a*Real.sqrt R)^(wardOrdinaryPretrimDegree labels l)*
        R^(ordinaryJetOrder (wardOrdinaryPretrimDirs labels l))) *
          ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(tor X l-tor Y l).variation
    let p (l : WardOrdinaryPretrimLabel labels) :=
      nativeJetMass T κ a R R (wardOrdinaryPretrimDirs labels l) (tor X l-tor Y l)
    have hFoo (l : WardOrdinaryPretrimLabel labels) : ENNReal.ofReal (4/R^2)*w l = 4*p l := by
      let d := wardOrdinaryPretrimDegree labels l
      let k := ordinaryJetOrder (wardOrdinaryPretrimDirs labels l)
      have hW : ENNReal.ofReal (4/R^2) * ENNReal.ofReal ((a*Real.sqrt R)^d*R^k) =
          4 * ENNReal.ofReal (a^d*(Real.sqrt R)^d*R^k/R^2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), mul_pow]
        congr 1
        ring
      simp only [w, p, nativeJetMass, Nat.add_zero, ← mul_assoc]
      rw [show ENNReal.ofReal (4/R^2)*ENNReal.ofReal
        ((a*Real.sqrt R)^(wardOrdinaryPretrimDegree labels l)*R^(ordinaryJetOrder (wardOrdinaryPretrimDirs labels l))) =
        _ from hW]
      simp only [Pi.smul_def, d, k]
    change (∑' l, p l) ≤ _
    rw [wardOrdinaryPretrimLabel_tsum]
    have hCarry (l : I 0) : p (.inl l) ≤ price l (X 0 l-Y 0 l) := by
      simp only [p, tor, price, wardOrdinaryPretrimDegree, wardOrdinaryPretrimDirs, wardOrdinaryPretrimRow,
        nativeJetMass, Nat.add_zero]
      apply mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      have haρ : a ≤ ρ := by dsimp only [a]; linarith
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha haρ _) (by positivity)) (by positivity)) (sq_nonneg R)
    have hu := hUnary i g j hz hL κ hκ.le (hCap.trans (min_le_right ..)) labels X Y
      a ρ ha hρ (by dsimp only [a]; linarith) hAu hDirs hX hY
    have hp := hPos i g j hz hL κ hκ.le (hCap.trans (min_le_left ..)) labels X Y
      a ρ ha hAp hDirs hX hY ((mul_le_mul' le_rfl he).trans hs)
    have hu' (l : I 0) : (∑' K, p (.inr ⟨0,nativePositionRootedTuple l Fin.elim0,K⟩)) ≤
        price l (X 0 l-Y 0 l) := by
      apply cancel_four
      have hUl := hu l
      change ENNReal.ofReal (4/R^2) * (∑' K, w (.inr ⟨0,nativePositionRootedTuple l Fin.elim0,K⟩)) ≤
        4 * price l (X 0 l-Y 0 l) at hUl
      simpa only [← ENNReal.tsum_mul_left, hFoo] using hUl
    have hp' : (∑' n : ℕ, ∑' h : I 0, ∑' v : Fin (n+1) → I 0, ∑' K,
        p (.inr ⟨n+1,nativePositionRootedTuple h v,K⟩)) ≤ 40 * mass (X 0-Y 0) := by
      apply cancel_four
      change ENNReal.ofReal (4/R^2) * (∑' n : ℕ, ∑' h : I 0, ∑' v : Fin (n+1) → I 0, ∑' K,
        w (.inr ⟨n+1,nativePositionRootedTuple h v,K⟩)) ≤ 160 * mass (X 0-Y 0) at hp
      rw [show 4*(40*mass (X 0-Y 0)) = 160*mass (X 0-Y 0) by rw [← mul_assoc]; norm_num]
      simpa only [← ENNReal.tsum_mul_left, hFoo] using hp
    change (_ + (_ + _)) ≤ 42 * (∑' l, price l (X 0 l-Y 0 l))
    exact (add_le_add (ENNReal.tsum_le_tsum hCarry) (add_le_add (ENNReal.tsum_le_tsum hu') hp')).trans_eq (by
      let D : ℝ≥0∞ := ∑' l, price l (X 0 l-Y 0 l)
      change D+(D+40*D) = 42*D
      ring)
  have hZ : ∀ l, IsFiniteMeasure ((0 : NativePositionWords labels) 0 l).variation := fun l => by
    change IsFiniteMeasure (0 : VectorMeasure ((Fin (labels.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ).variation
    rw [VectorMeasure.variation_zero]
    infer_instance
  have hmZ : mass ((0 : NativePositionWords labels) 0) = 0 := by
    simp [mass, nativeJetFamilyMass, nativeJetMass, Pi.zero_apply, VectorMeasure.variation_zero]
  have htZ : tor 0 = 0 := ordinaryPretrimRow_zero labels _
  have hAbs (X : NativePositionWords labels) (hX : ∀ l, IsFiniteMeasure (X 0 l).variation)
      (hXM : mass (X 0) ≤ mass (U 0)+mass (V 0)) : M (tor X) < ⊤ := by
    have hs : ENNReal.ofReal θ * (mass (X 0)+mass ((0 : NativePositionWords labels) 0)) ≤ 1/2 := by
      rw [hmZ, add_zero]
      exact (mul_le_mul' le_rfl hXM).trans hSmall
    have hb := hP X 0 hX hZ hs
    simp only [htZ, sub_zero, Pi.zero_apply] at hb
    exact hb.trans_lt (ENNReal.mul_lt_top (by norm_num) (hXM.trans_lt hFin))
  have h := hTrim labels D g j L ρ hρ U V hDiv
    (hAbs U hU (le_self_add ..)) (hAbs V hV (le_add_self ..))
  exact h.trans ((mul_le_mul' le_rfl (hP U V hU hV hSmall)).trans_eq (mul_assoc ..).symm)

end TiltedIsing.Impl.RG.Weak51.WardMerger
