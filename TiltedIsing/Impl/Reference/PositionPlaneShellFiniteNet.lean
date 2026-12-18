-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneInputDifference
public import TiltedIsing.Impl.Reference.PositionPlaneParameterRadius
import TiltedIsing.Impl.Reference.PositionForcingFiniteNet
import TiltedIsing.Impl.Reference.PositionForcingParameters
import TiltedIsing.Impl.Reference.PositionPlaneContactReplacement
import Mathlib.Tactic

/-! # Propagation of finite nets through the signed ordinary plane shell -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- On a single set of guarded couplings, an incoming weighted finite net
and a totally bounded range of the ordinary shell parameters give a
weighted finite net of the actual outgoing prescribed plane rows. -/
theorem selectedPositionPlaneOrdinaryShell_finiteNet_of_input
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ)
      {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
      (κ κ' ρ : ℝ), 0 < κ → κ < κ' → κ' ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ∀ (K : Set ℂ) (Y : K → NativePositionPlaneWords labels κ ρ R)
        (a : K → ∀ m, NativePositionLocalLabel m → ℂ),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      (∀ g : K, ‖nativeStepRatio D g.val j‖ ≤ 1/2 ∧ nativeDivisor D g.val (j+1) ≠ 0 ∧
        ‖(nativeDivisor D g.val j)⁻¹‖ ≤ 17/16 ∧ ‖(nativeDivisor D g.val (j+1))⁻¹‖ ≤ 201/200) →
      (∀ (g : K) m l, (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂((Y g m).val l).variation) < ⊤) →
      let mass := nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0)
      (∀ g : K, mass (Y g 0).val ≤ ENNReal.ofReal (1/(4*θ))) →
      let parameter (g : K) : ℂ × ℂ × (NativePositionLocalLabel 0 → ℂ) :=
        (nativeStepRatio D g.val j, (nativeDivisor D g.val (j+1))⁻¹, a g 0)
      TotallyBounded (range parameter) →
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ Q : Finset K, ∀ g : K, ∃ q ∈ Q,
        mass ((Y g 0).val - (Y q 0).val) ≤ ε) →
      let out := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let rows (g : K) := nativePositionShellRowsP labels nativePositionLocalWordLabels
        D g.val j (fun m => (Y g m).val) (a g) 0
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ Q : Finset K, ∀ g : K, ∃ q ∈ Q,
        nativeJetPlaneFamilyMass (out.degree 0) κ ρ (R/2) (R/2) (out.directions 0)
          (rows g - rows q) ≤ ε := by
  obtain ⟨θI, ΓI, κI, hθI, hΓI, hκI, hInput⟩ :=
    selectedPositionPlaneOrdinaryShell_uniform_inputDifference P
  obtain ⟨θF, ΓF, κF, hθF, hΓF, hκF, hFrozen⟩ :=
    selectedPositionPlaneOrdinaryShell_uniform_parameterRadius P
  let θ := max θI θF
  let Γ := max ΓI ΓF
  have hθ : 0 < θ := hθI.trans_le (le_max_left ..)
  refine ⟨θ, Γ, min κI κF, hθ, hΓI.trans (le_max_left ..), lt_min hκI hκF, ?_⟩
  intro i j I labels κ κ' ρ hκ hReserve hCap hDegree D R K Y a hDirs hGuard hSpatial
    mass hMass parameter hParam hNet out rows ε hε
  have hDegreeI : 20 * Real.sqrt ΓI ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left ΓI ΓF)) (by norm_num)).trans hDegree
  have hDegreeF : 20 * Real.sqrt ΓF ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right ΓI ΓF)) (by norm_num)).trans hDegree
  have hρ : 0 < ρ :=
    (mul_pos (by norm_num) (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓF))).trans_le hDegreeF
  obtain ⟨C, hC, hBound⟩ := hInput j κ κ' ρ hκ hReserve (hCap.trans (min_le_left ..)) hDegreeI
  let A := (24/25 : ℝ)*ρ
  have hA : 0 < A := by dsimp [A]; positivity
  have hGram : ΓF ≤ (A/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓF)]
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
    dsimp [A]
    linarith
  let F (g : K) (Q : NativePositionPlaneWords labels κ ρ R) :=
    nativePositionShellRowsP labels nativePositionLocalWordLabels D g.val j (fun m => (Q m).val) (a g) 0
  let dY := fun X Z => nativeJetPlaneFamilyMass (m := (0 : Fin 2).val) (out.degree 0) κ ρ (R/2) (R/2) (out.directions 0) (X - Z)
  let dX (X Z : NativePositionPlaneWords labels κ ρ R) := mass ((X 0).val - (Z 0).val)
  let dPar (g q : K) := edist (parameter g) (parameter q)
  have hPrice (q : K) :
      nativeJetPlaneFamilyMass (labels.degree 0) κ A R R (labels.directions 0) (Y q 0).val ≤ mass (Y q 0).val := by
    unfold mass nativeJetPlaneFamilyMass
    apply ENNReal.tsum_le_tsum
    intro l
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    gcongr
    dsimp [A]
    linarith
  have hHalf (g q : K) : mass (Y g 0).val + mass (Y q 0).val ≤ ENNReal.ofReal (1/(2*θI)) := by
    refine (add_le_add (hMass g) (hMass q)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = 1/(2*θ) := by ring
      _ ≤ 1/(2*θI) := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num))
  have hInputs (g q v : K) : dY (F g (Y q)) (F g (Y v)) ≤ C * dX (Y q) (Y v) := by
    let signed (U : NativePositionWords labels) m l :=
      nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g.val j)
        nativePositionTrimGeometryP (nativeDivisor D g.val j) (nativeDivisor D g.val (j+1)) U m l -
        nativePositionKineticContacts D g.val (j+1) m l
    exact (nativePositionShellRowsP_sub_mass_le_of_common_contacts labels nativePositionLocalWordLabels
      D g.val j κ ρ (R/2) (fun m => (Y q m).val) (fun m => (Y v m).val) (a g)
      (signed (fun m => (Y q m).val)) (signed (fun m => (Y v m).val))).trans
      (hBound i g.val (hGuard g).1 (hGuard g).2.1 (hGuard g).2.2.1 (hGuard g).2.2.2
        labels (Y q) (Y v) hDirs (hSpatial q) (hSpatial v) (hHalf q v))
  have hParamGuard (g : K) :
      ρ * Real.sqrt (‖(nativeDivisor D g.val (j+1))⁻¹‖/2) + A/4 ≤ A ∧
      ρ * Real.sqrt (‖(nativeDivisor D g.val (j+1))⁻¹‖/2) + 4 * Real.sqrt ΓF ≤ A := by
    have hRoot : Real.sqrt (‖(nativeDivisor D g.val (j+1))⁻¹‖/2) ≤ 18/25 :=
      (Real.sqrt_le_left (by norm_num)).2 (by linarith [(hGuard g).2.2.2])
    have h := mul_le_mul_of_nonneg_left hRoot hρ.le
    dsimp [A]
    constructor <;> linarith
  let e := ε / (2*C+1)
  have hCoef : 2*C+1 < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by norm_num) hC, by norm_num⟩
  have he : 0 < e := ENNReal.div_pos_iff.mpr ⟨hε.ne', hCoef.ne⟩
  obtain ⟨Q, hQ⟩ := hNet e he
  have hParamNet := exists_parameter_finiteNet_of_totallyBounded_range K parameter hParam
  have hFrozenNet (q : K) (hq : q ∈ Q) :
      ∃ δ > 0, ∀ g v : K, dPar g v ≤ δ + δ → dY (F g (Y q)) (F v (Y q)) ≤ e := by
    let price := nativeJetPlaneFamilyMass (labels.degree 0) κ A R R (labels.directions 0) (Y q 0).val
    have hSmall : ENNReal.ofReal θF * price ≤ 1/2 := by
      calc
        _ ≤ ENNReal.ofReal θ * ENNReal.ofReal (1/(4*θ)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right ..)) ((hPrice q).trans (hMass q))
        _ = ENNReal.ofReal (1/4 : ℝ) := by
          rw [← ENNReal.ofReal_mul hθ.le]
          congr 1
          field_simp
        _ ≤ _ := by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]; norm_num
    have hWin m l : (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂((Y q m).val l).variation) < ⊤ := by
      let : Nonempty (Fin (labels.degree m l) ⊕ Fin m.val) := ⟨.inl ⟨0, labels.positive m l⟩⟩
      exact (lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ' κ hReserve.le
        (R • x)).trans_lt (hSpatial q m l)
    obtain ⟨r, hr, hLocal⟩ := hFrozen i j labels nativePositionLocalWordLabels (fun m => (Y q m).val)
      κ ρ A hκ (hReserve.le.trans (hCap.trans (min_le_right ..))) hρ.le hA hGram (Y q 0).property
      hDirs hWin ((hPrice q).trans_lt (Y q 0).property) hSmall K a (fun g => (hGuard g).1)
      (fun g => (hGuard g).2.2.2.trans (by norm_num)) hParamGuard e he
    refine ⟨ENNReal.ofReal (r/2), ENNReal.ofReal_pos.mpr (half_pos hr), fun g v h => hLocal g v ?_⟩
    change edist (parameter g) (parameter v) ≤ _ at h
    rw [edist_dist, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    linarith
  obtain ⟨Q', hQ'⟩ := exists_output_finiteNet_of_frozen_comparisons K Y F dX dY dPar C e e
    (nativeJetPlaneFamilyMass_sub_le (out.degree 0) κ ρ (R/2) (R/2) (out.directions 0))
    (fun g q => edist_comm (parameter g) (parameter q))
    (fun g q v => edist_triangle (parameter g) (parameter q) (parameter v))
    Q hQ hParamNet hFrozenNet (fun g q _ h => by
      have hSym : dX (Y q) (Y g) = dX (Y g) (Y q) := by
        unfold dX mass nativeJetPlaneFamilyMass
        apply tsum_congr
        intro l
        simp only [Pi.sub_apply]
        rw [← neg_sub ((Y g 0).val l) ((Y q 0).val l), VectorMeasure.variation_neg]
      exact ⟨(hInputs g g q).trans (mul_le_mul' le_rfl h),
        (hInputs g q g).trans (mul_le_mul' le_rfl (by rw [hSym]; exact h))⟩)
  have hEq : C*e + e + C*e = ε := by
    calc
      _ = e * (2*C+1) := by ring
      _ = ε := ENNReal.div_mul_cancel (by positivity) hCoef.ne
  exact ⟨Q', fun g => let ⟨q, hq, hd⟩ := hQ' g; ⟨q, hq, hd.trans_eq hEq⟩⟩

end TiltedIsing.Impl.Reference.Packet7R1
