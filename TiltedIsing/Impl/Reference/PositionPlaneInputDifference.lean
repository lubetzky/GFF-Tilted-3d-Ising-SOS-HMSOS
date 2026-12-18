-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryInputDifference
import TiltedIsing.Impl.Reference.PositionFrozenForcing
import TiltedIsing.Impl.Reference.PositionPlaneContactReplacement
import TiltedIsing.Impl.Reference.PositionPlanePeriodBound
import Mathlib.Tactic

/-! # The ordinary plane input bound at a common guarded coupling -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Two frozen inputs obey the same plane Lipschitz bound after the
two signed period comparisons, including their outgoing raw Taylor
contacts with the common kinetic subtraction. -/
theorem selectedPositionPlaneOrdinaryShell_uniform_inputDifference
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (j : ℕ) (κ κ' ρ : ℝ), 0 < κ → κ < κ' → κ' ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → nativeDivisor D g (j+1) ≠ 0 →
      ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16 → ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 201/200 →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (U V : NativePositionPlaneWords labels κ ρ R),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      (∀ m l, (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂((U m).val l).variation) < ⊤) →
      (∀ m l, (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂((V m).val l).variation) < ⊤) →
      let mass (Y : NativePositionPlaneWords labels κ ρ R) :=
        nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0) (Y 0).val
      mass U + mass V ≤ ENNReal.ofReal (1/(2*θ)) →
      let out := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let rows (Y : NativePositionPlaneWords labels κ ρ R) :=
        let input : NativePositionWords labels := fun m => (Y m).val
        let signed := fun m l =>
          nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
            nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) input m l -
          nativePositionKineticContacts D g (j+1) m l
        nativePositionShellRowsP labels nativePositionLocalWordLabels D g j input signed
      nativeJetPlaneFamilyMass (out.degree 0) κ ρ (R/2) (R/2) (out.directions 0)
        (rows U 0 - rows V 0) ≤
      C * nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0)
        ((U 0).val - (V 0).val) := by
  obtain ⟨θT, ΓT, κT, hθT, hΓT, hκT, hTorus⟩ :=
    selectedPositionTorusOrdinaryShell_uniform_inputDifference P
  obtain ⟨θF, ΓF, κF, hθF, hΓF, hκF, hFrozen⟩ :=
    selectedPositionOrdinaryShellRows_fixedInput_eventually_uniform P
  let θ := max θT θF
  let Γ := max ΓT ΓF
  have hθ : 0 < θ := hθT.trans_le (le_max_left ..)
  refine ⟨θ, Γ, min κT κF, hθ, hΓT.trans (le_max_left ..), lt_min hκT hκF, ?_⟩
  intro j κ κ' ρ hκ hReserve hCap hDegree
  have hDegreeT : 20 * Real.sqrt ΓT ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left ΓT ΓF)) (by norm_num)).trans hDegree
  have hDegreeF : 20 * Real.sqrt ΓF ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right ΓT ΓF)) (by norm_num)).trans hDegree
  have hρ : 0 < ρ :=
    (mul_pos (by norm_num) (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓF))).trans_le hDegreeF
  obtain ⟨C, hC, hBound⟩ := hTorus j κ ρ hκ (hReserve.le.trans (hCap.trans (min_le_left ..))) hDegreeT
  refine ⟨C, hC, ?_⟩
  intro i g D R hz hζ hd hDiv I labels U V hDirs hU hV mass hSmall out rows
  let t := packet7InitialRadius D/2
  let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let ht : 0 < t := packet7InitialRadius_half_pos D
  let A := (24/25 : ℝ)*ρ
  let a₀ := A/2
  have hA : 0 < A := by dsimp [A]; positivity
  have hGram : ΓF ≤ (A/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓF)]
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
    dsimp [A]
    linarith
  have hRoot : Real.sqrt (‖(nativeDivisor D g (j+1))⁻¹‖/2) ≤ 18/25 :=
    (Real.sqrt_le_left (by norm_num)).2 (by linarith)
  have hGuard : ρ * Real.sqrt (‖(nativeDivisor D g (j+1))⁻¹‖/2) + A/4 ≤ A ∧
      ρ * Real.sqrt (‖(nativeDivisor D g (j+1))⁻¹‖/2) + 4 * Real.sqrt ΓF ≤ A := by
    have h := mul_le_mul_of_nonneg_left hRoot hρ.le
    dsimp [A]
    constructor <;> linarith
  let input (Y : NativePositionPlaneWords labels κ ρ R) : NativePositionWords labels := fun m => (Y m).val
  let signed (Y : NativePositionPlaneWords labels κ ρ R) n l :=
    nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
      nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) (input Y) n l -
    nativePositionKineticContacts D g (j+1) n l
  let plane (Y : NativePositionPlaneWords labels κ ρ R) :=
    nativePositionShellRowsP labels nativePositionLocalWordLabels D g j (input Y) (signed Y) 0
  let torus (Y : NativePositionPlaneWords labels κ ρ R) (L : ℝ) :=
    if hL : 0 < L then
      haveI : Fact (0 < t*L) := ⟨mul_pos ht hL⟩
      haveI : Fact (0 < R*(t*L)) := ⟨mul_pos hR (mul_pos ht hL)⟩
      nativePositionShellRowsT_withContacts labels D g j L (input Y) 0
    else 0
  have hFrozenLimit (Y : NativePositionPlaneWords labels κ ρ R)
      (hSpatial : ∀ m l, (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂((Y m).val l).variation) < ⊤)
      (hSmallY : mass Y ≤ ENNReal.ofReal (1/(2*θ))) :
      Tendsto (fun L => nativeJetFamilyMassAt (out.degree 0) (t*L) κ ρ (R/2) (R/2)
        (out.directions 0) (torus Y L - plane Y)) atTop (𝓝 0) := by
    let finite (m : Fin 2) (l : I m) : IsFiniteMeasure ((input Y) m l).variation := by
      let : Nonempty (Fin (labels.degree m l) ⊕ Fin m.val) := ⟨.inl ⟨0, labels.positive m l⟩⟩
      constructor
      rw [← lintegral_one]
      exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ' (hκ.le.trans hReserve.le)
        (R • x)).trans_lt (hSpatial m l)
    letI := finite
    let price := nativeJetPlaneFamilyMass (labels.degree 0) κ A R R (labels.directions 0) (Y 0).val
    have hPrice : price ≤ mass Y := by
      unfold price mass nativeJetPlaneFamilyMass
      apply ENNReal.tsum_le_tsum
      intro l
      apply mul_le_mul' _ le_rfl
      apply ENNReal.ofReal_le_ofReal
      gcongr
      dsimp [A]
      linarith
    have hCapF : κ' ≤ κF := hCap.trans (min_le_right ..)
    have hSmallF : ENNReal.ofReal θF * price ≤ 1/2 := by
      calc
        _ ≤ ENNReal.ofReal θ * ENNReal.ofReal (1/(2*θ)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right ..)) (hPrice.trans hSmallY)
        _ = ENNReal.ofReal (1/2 : ℝ) := by
          rw [← ENNReal.ofReal_mul hθ.le]
          congr 1
          field_simp
        _ = _ := by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    have hPriceEq : (∑' l, ENNReal.ofReal (A^(labels.degree 0 l) *
        (Real.sqrt R)^(labels.degree 0 l) * R^(ordinaryJetOrder (labels.directions 0 l) + (0 : Fin 2).val) / R^2) *
        ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂((input Y) 0 l).variation) = price := rfl
    have hPeriod := hFrozen i j labels (input Y) κ κ' ρ a₀ A hκ hReserve hCapF hρ.le
      (half_pos hA) hA (by dsimp [a₀, A]; linarith) (by dsimp [a₀]; linarith) hGram
      (Y 0).property hDirs hSpatial (hPriceEq.trans_lt (hPrice.trans_lt (Y 0).property))
      (by rw [hPriceEq]; exact hSmallF) {g}
      (fun z hz' => by simpa only [Set.mem_singleton_iff.mp hz'] using hz)
      (fun z hz' => by simpa only [Set.mem_singleton_iff.mp hz'] using hDiv.trans (by norm_num : (201/200 : ℝ) ≤ 2))
      (fun z hz' => by simpa only [Set.mem_singleton_iff.mp hz'] using hGuard) ε hε
    filter_upwards [hPeriod, eventually_gt_atTop (0 : ℝ)] with L hL hp
    have h := hL g (mem_singleton g) hp
    have hPos : 0 < (R/2)*(t*L) := mul_pos (half_pos hR) (mul_pos ht hp)
    simpa only [torus, dite_eq_left hp, nativeJetFamilyMassAt, dite_eq_left hPos, plane, signed] using h
  let Δ := nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0)
    ((U 0).val - (V 0).val)
  have hPeriodBound : ∀ᶠ L in atTop, nativeJetFamilyMassAt (out.degree 0) (t*L) κ ρ (R/2) (R/2)
      (out.directions 0) (torus U L - torus V L) ≤ C * Δ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hp
    let : Fact (0 < t*L) := ⟨mul_pos ht hp⟩
    let : Fact (0 < R*(t*L)) := ⟨mul_pos hR Fact.out⟩
    let : Fact (0 < (R/2)*(t*L)) := ⟨mul_pos (half_pos hR) Fact.out⟩
    let lift := nativePositionPlaneWordsAtPeriod labels (t*L) κ ρ R hκ.le
    have hPlane (Z : NativePositionPlaneWords labels κ ρ R) :
        nativeJetFamilyMass (labels.degree 0) (t*L) κ ρ R R (labels.directions 0) ((lift Z 0).val) ≤ mass Z := by
      simpa only [lift, nativePositionPlaneWordsAtPeriod, nativeJetPlaneFamilyAtPeriod,
        nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R*(t*L))] using
        nativeJetFamilyMassAt_le_plane (labels.degree 0) (fun l => ⟨.inl ⟨0, labels.positive 0 l⟩⟩)
          (t*L) κ ρ R R hκ.le (labels.directions 0) (Z 0).val
    have hActivity := (add_le_add (hPlane U) (hPlane V)).trans (hSmall.trans
      (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity : 0 < 2*θT)
        (mul_le_mul_of_nonneg_left (le_max_left θT θF) (by norm_num)))))
    have h := hBound i g hz hζ hd (hDiv.trans (by norm_num)) hp labels (lift U) (lift V) hDirs hActivity
    have hΔ : nativeJetFamilyMass (labels.degree 0) (t*L) κ ρ R R (labels.directions 0)
        ((lift U 0).val - (lift V 0).val) ≤ Δ := by
      simpa only [lift, nativePositionPlaneWordsAtPeriod, nativeJetPlaneFamilyAtPeriod,
        nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R*(t*L))] using
        nativeJetFamilyMassAt_le_plane (labels.degree 0) (fun l => ⟨.inl ⟨0, labels.positive 0 l⟩⟩)
          (t*L) κ ρ R R hκ.le (labels.directions 0) ((U 0).val - (V 0).val)
    simpa only [torus, dite_eq_left hp, nativeJetFamilyMassAt, lift, nativePositionPlaneWordsAtPeriod,
      nativeJetPlaneFamilyAtPeriod, input, out, t, R, D,
      dite_eq_left (Fact.out : 0 < (R/2)*(t*L))] using h.trans (mul_le_mul' le_rfl hΔ)
  have hTransfer := nativeJetPlaneFamilyMass_sub_le_of_scaled_period_comparison (out.degree 0)
    (fun l => ⟨.inl ⟨0, out.positive 0 l⟩⟩) t κ ρ (R/2) (R/2) ht hκ.le (half_pos hR)
    (out.directions 0) (torus U) (torus V) (plane U) (plane V) (C * Δ)
    (hFrozenLimit U hU (le_self_add.trans hSmall)) (hFrozenLimit V hV (le_add_self.trans hSmall)) hPeriodBound
  exact hTransfer

end TiltedIsing.Impl.Reference.Packet7R1
