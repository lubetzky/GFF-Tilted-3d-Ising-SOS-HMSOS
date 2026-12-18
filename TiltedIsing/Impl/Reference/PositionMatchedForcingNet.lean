-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneInputDifference
public import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import TiltedIsing.Impl.Reference.PositionFrozenForcing
import TiltedIsing.Impl.Reference.PositionForcingFiniteNet
import Mathlib.Tactic

/-! # Uniform forcing on a net of incoming ordinary plane rows -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- At one fixed depth, a finite net of the matched plane inputs
gives one period threshold for the signed same-input shell defect.
The torus and plane contacts are evaluated before taking variation. -/
theorem selectedPositionOrdinaryShellRows_eventually_uniform_of_inputNet
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ)
      {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
      (κ κ' ρ : ℝ), 0 < κ → κ < κ' → κ' ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let t := packet7InitialRadius D/2
      ∀ (K : Set ℂ) (Y : K → NativePositionPlaneWords labels κ ρ R),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      (∀ g : K, ‖nativeStepRatio D g.val j‖ ≤ 1/2 ∧ nativeDivisor D g.val (j+1) ≠ 0 ∧
        ‖(nativeDivisor D g.val j)⁻¹‖ ≤ 17/16 ∧ ‖(nativeDivisor D g.val (j+1))⁻¹‖ ≤ 201/200) →
      (∀ (g : K) m l, (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂((Y g m).val l).variation) < ⊤) →
      let mass := nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0)
      (∀ g : K, mass (Y g 0).val ≤ ENNReal.ofReal (1/(4*θ))) →
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ Q : Finset K, ∀ g : K, ∃ q ∈ Q,
        mass ((Y g 0).val - (Y q 0).val) ≤ ε) →
      let out := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let torus (L : ℝ) (hL : 0 < L) (g : K) :=
        haveI : Fact (0 < t*L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
        haveI : Fact (0 < R*(t*L)) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
        nativePositionShellRowsT_withContacts labels D g.val j L (fun m => (Y g m).val) 0
      let plane (g : K) :=
        let input : NativePositionWords labels := fun m => (Y g m).val
        let a := fun m l =>
          nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g.val j)
            nativePositionTrimGeometryP (nativeDivisor D g.val j) (nativeDivisor D g.val (j+1)) input m l -
          nativePositionKineticContacts D g.val (j+1) m l
        nativePositionShellRowsP labels nativePositionLocalWordLabels D g.val j input a 0
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ (g : K) (hL : 0 < L),
        nativeJetFamilyMassAt (out.degree 0) (t*L) κ ρ (R/2) (R/2) (out.directions 0)
          (torus L hL g - plane g) ≤ ε := by
  obtain ⟨θT, ΓT, κT, hθT, hΓT, hκT, hTorus⟩ :=
    selectedPositionTorusOrdinaryShell_uniform_inputDifference P
  obtain ⟨θI, ΓI, κI, hθI, hΓI, hκI, hPlane⟩ :=
    selectedPositionPlaneOrdinaryShell_uniform_inputDifference P
  obtain ⟨θF, ΓF, κF, hθF, hΓF, hκF, hFrozen⟩ :=
    selectedPositionOrdinaryShellRows_fixedInput_eventually_uniform P
  let θ := max θT (max θI θF)
  let Γ := max ΓT (max ΓI ΓF)
  have hθ : 0 < θ := hθT.trans_le (le_max_left ..)
  have hθI' : θI ≤ θ := (le_max_left ..).trans (le_max_right ..)
  have hθF' : θF ≤ θ := (le_max_right ..).trans (le_max_right ..)
  refine ⟨θ, Γ, min κT (min κI κF), hθ, hΓT.trans (le_max_left ..),
    lt_min hκT (lt_min hκI hκF), ?_⟩
  intro i j I labels κ κ' ρ hκ hReserve hCap hDegree D R t K Y hDirs hGuard hSpatial mass hMass hNet
    out torus plane ε hε
  have hDegree' (G : ℝ) (hG : G ≤ Γ) : 20 * Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hDegree
  have hDegreeF := hDegree' ΓF ((le_max_right ..).trans (le_max_right ..))
  have hρ : 0 < ρ :=
    (mul_pos (by norm_num) (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓF))).trans_le hDegreeF
  obtain ⟨CT, hCT, hBoundT⟩ := hTorus j κ ρ hκ
    (hReserve.le.trans (hCap.trans (min_le_left ..))) (hDegree' ΓT (le_max_left ..))
  obtain ⟨CP, hCP, hBoundP⟩ := hPlane j κ κ' ρ hκ hReserve
    (hCap.trans ((min_le_right ..).trans (min_le_left ..)))
    (hDegree' ΓI ((le_max_left ..).trans (le_max_right ..)))
  let C := CT + CP
  let e := ε / (C+1)
  have hCoeff : C+1 < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hCT, hCP⟩, by norm_num⟩
  have he : 0 < e := ENNReal.div_pos_iff.mpr ⟨hε.ne', hCoeff.ne⟩
  obtain ⟨Q, hQ⟩ := hNet e he
  have ht : 0 < t := packet7InitialRadius_half_pos D
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let T (L : ℝ) (g : K) (U : NativePositionPlaneWords labels κ ρ R) :=
    if hL : 0 < L then
      haveI : Fact (0 < t*L) := ⟨mul_pos ht hL⟩
      haveI : Fact (0 < R*(t*L)) := ⟨mul_pos hR (mul_pos ht hL)⟩
      nativePositionShellRowsT_withContacts labels D g.val j L (fun m => (U m).val) 0
    else 0
  let F (g : K) (U : NativePositionPlaneWords labels κ ρ R) :=
    let input : NativePositionWords labels := fun m => (U m).val
    let a := fun m l =>
      nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g.val j)
        nativePositionTrimGeometryP (nativeDivisor D g.val j) (nativeDivisor D g.val (j+1)) input m l -
      nativePositionKineticContacts D g.val (j+1) m l
    nativePositionShellRowsP labels nativePositionLocalWordLabels D g.val j input a 0
  let M (L : ℝ) := nativeJetFamilyMassAt (m := (0 : Fin 2).val) (out.degree 0)
    (t*L) κ ρ (R/2) (R/2) (out.directions 0)
  let G (L : ℝ) (g : K) U := M L (T L g U - F g U)
  let Δ (U V : NativePositionPlaneWords labels κ ρ R) := mass ((U 0).val - (V 0).val)
  let A := (24/25 : ℝ)*ρ
  have hA : 0 < A := by dsimp [A]; positivity
  have hGram : ΓF ≤ (A/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓF)]
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
    dsimp [A]
    linarith
  have hHalf (θ' : ℝ) (hθ' : 0 < θ') (hθ'θ : θ' ≤ θ) (g q : K) :
      mass (Y g 0).val + mass (Y q 0).val ≤ ENNReal.ofReal (1/(2*θ')) := by
    refine (add_le_add (hMass g) (hMass q)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = 1/(2*θ) := by ring
      _ ≤ 1/(2*θ') := one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hθ'θ (by norm_num))
  have hFrozenNet (q : K) (_ : q ∈ Q) :
      ∀ᶠ L : ℝ in atTop, ∀ g : K, G L g (Y q) ≤ e := by
    let U : NativePositionWords labels := fun m => (Y q m).val
    let finite (m : Fin 2) (l : I m) : IsFiniteMeasure (U m l).variation := by
      let : Nonempty (Fin (labels.degree m l) ⊕ Fin m.val) := ⟨.inl ⟨0, labels.positive m l⟩⟩
      constructor
      rw [← lintegral_one]
      exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ'
        (hκ.le.trans hReserve.le) (R • x)).trans_lt (hSpatial q m l)
    letI := finite
    let price := nativeJetPlaneFamilyMass (labels.degree 0) κ A R R (labels.directions 0) (Y q 0).val
    have hPrice : price ≤ mass (Y q 0).val := by
      unfold price mass nativeJetPlaneFamilyMass
      apply ENNReal.tsum_le_tsum
      intro l
      apply mul_le_mul' _ le_rfl
      apply ENNReal.ofReal_le_ofReal
      gcongr
      dsimp [A]
      linarith
    have hSmall : ENNReal.ofReal θF * price ≤ 1/2 := by
      calc
        _ ≤ ENNReal.ofReal θ * ENNReal.ofReal (1/(4*θ)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hθF') (hPrice.trans (hMass q))
        _ = ENNReal.ofReal (1/4 : ℝ) := by
          rw [← ENNReal.ofReal_mul hθ.le]
          congr 1
          field_simp
        _ ≤ _ := by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]; norm_num
    have hPriceEq : (∑' l, ENNReal.ofReal (A^(labels.degree 0 l) *
        (Real.sqrt R)^(labels.degree 0 l) * R^(ordinaryJetOrder (labels.directions 0 l) + (0 : Fin 2).val) / R^2) *
        ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U 0 l).variation) = price := rfl
    have hEach (g : ℂ) (hg : g ∈ K) :
        ρ * Real.sqrt (‖(nativeDivisor D g (j+1))⁻¹‖/2) + A/4 ≤ A ∧
        ρ * Real.sqrt (‖(nativeDivisor D g (j+1))⁻¹‖/2) + 4 * Real.sqrt ΓF ≤ A := by
      have hRoot : Real.sqrt (‖(nativeDivisor D g (j+1))⁻¹‖/2) ≤ 18/25 :=
        (Real.sqrt_le_left (by norm_num)).2 (by linarith [(hGuard ⟨g, hg⟩).2.2.2])
      have h := mul_le_mul_of_nonneg_left hRoot hρ.le
      dsimp [A]
      constructor <;> linarith
    have hPeriod := hFrozen i j labels U κ κ' ρ (A/2) A hκ hReserve
      (hCap.trans ((min_le_right ..).trans (min_le_right ..))) hρ.le
      (half_pos hA) hA (by dsimp [A]; linarith) (by linarith) hGram (Y q 0).property hDirs
      (hSpatial q) (hPriceEq.trans_lt (hPrice.trans_lt (Y q 0).property)) (by rw [hPriceEq]; exact hSmall)
      K (fun g hg => (hGuard ⟨g,hg⟩).1) (fun g hg => (hGuard ⟨g,hg⟩).2.2.2.trans (by norm_num))
      hEach e he
    filter_upwards [hPeriod, eventually_gt_atTop (0 : ℝ)] with L hL hp g
    have hPos : 0 < (R/2)*(t*L) := mul_pos (half_pos hR) (mul_pos ht hp)
    simpa only [G, M, T, F, dite_eq_left hp, nativeJetFamilyMassAt, dite_eq_left hPos] using hL g.val g.property hp
  have hInputNet : ∀ᶠ L : ℝ in atTop, ∀ g q : K,
      G L g (Y g) ≤ C * Δ (Y g) (Y q) + G L g (Y q) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hp g q
    let : Fact (0 < t*L) := ⟨mul_pos ht hp⟩
    let : Fact (0 < R*(t*L)) := ⟨mul_pos hR Fact.out⟩
    let : Fact (0 < (R/2)*(t*L)) := ⟨mul_pos (half_pos hR) Fact.out⟩
    let lift := nativePositionPlaneWordsAtPeriod labels (t*L) κ ρ R hκ.le
    have hPin (U : NativePositionPlaneWords labels κ ρ R) :
        nativeJetFamilyMass (labels.degree 0) (t*L) κ ρ R R (labels.directions 0) (lift U 0).val ≤
          mass (U 0).val := by
      simpa only [lift, nativePositionPlaneWordsAtPeriod, nativeJetPlaneFamilyAtPeriod, nativeJetFamilyMassAt,
        dite_eq_left (Fact.out : 0 < R*(t*L))] using
          nativeJetFamilyMassAt_le_plane (labels.degree 0) (fun l => ⟨.inl ⟨0, labels.positive 0 l⟩⟩)
            (t*L) κ ρ R R hκ.le (labels.directions 0) (U 0).val
    have hΔ : nativeJetFamilyMass (labels.degree 0) (t*L) κ ρ R R (labels.directions 0)
        ((lift (Y g) 0).val - (lift (Y q) 0).val) ≤ Δ (Y g) (Y q) := by
      simpa only [lift, nativePositionPlaneWordsAtPeriod, nativeJetPlaneFamilyAtPeriod, nativeJetFamilyMassAt,
        dite_eq_left (Fact.out : 0 < R*(t*L))] using
          nativeJetFamilyMassAt_le_plane (labels.degree 0) (fun l => ⟨.inl ⟨0, labels.positive 0 l⟩⟩)
            (t*L) κ ρ R R hκ.le (labels.directions 0) ((Y g 0).val - (Y q 0).val)
    have hOutT := hBoundT i g.val (hGuard g).1 (hGuard g).2.1 (hGuard g).2.2.1
      ((hGuard g).2.2.2.trans (by norm_num)) hp labels (lift (Y g)) (lift (Y q)) hDirs
      ((add_le_add (hPin (Y g)) (hPin (Y q))).trans (hHalf θT hθT (le_max_left ..) g q))
    have hT : M L (T L g (Y g) - T L g (Y q)) ≤ CT * Δ (Y g) (Y q) := by
      simpa only [M, T, dite_eq_left hp, nativeJetFamilyMassAt, lift, nativePositionPlaneWordsAtPeriod,
        nativeJetPlaneFamilyAtPeriod, out, R, t, D, dite_eq_left (Fact.out : 0 < (R/2)*(t*L))] using
        hOutT.trans (mul_le_mul' le_rfl hΔ)
    have hOutP := hBoundP i g.val (hGuard g).1 (hGuard g).2.1 (hGuard g).2.2.1
      (hGuard g).2.2.2 labels (Y q) (Y g) hDirs (hSpatial q) (hSpatial g) (hHalf θI hθI hθI' q g)
    have hSym : Δ (Y q) (Y g) = Δ (Y g) (Y q) := by
      unfold Δ mass nativeJetPlaneFamilyMass
      apply tsum_congr
      intro l
      simp only [Pi.sub_apply]
      rw [← neg_sub ((Y g 0).val l) ((Y q 0).val l), VectorMeasure.variation_neg]
    have hP : M L (F g (Y q) - F g (Y g)) ≤ CP * Δ (Y g) (Y q) :=
      (nativeJetFamilyMassAt_le_plane (out.degree 0) (fun l => ⟨.inl ⟨0, out.positive 0 l⟩⟩)
        (t*L) κ ρ (R/2) (R/2) hκ.le (out.directions 0) _).trans
        (hOutP.trans_eq (congrArg (CP * ·) hSym))
    have hTri := nativeJetFamilyMass_sub_le (m := (0 : Fin 2).val) (out.degree 0) (t*L) κ ρ (R/2) (R/2) (out.directions 0)
    have h₁ : G L g (Y g) ≤ M L (T L g (Y g) - T L g (Y q)) + M L (T L g (Y q) - F g (Y g)) := by
      simp only [G, M, nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < (R/2)*(t*L))]
      exact hTri (T L g (Y g)) (T L g (Y q)) (F g (Y g))
    have h₂ : M L (T L g (Y q) - F g (Y g)) ≤ G L g (Y q) + M L (F g (Y q) - F g (Y g)) := by
      simp only [G, M, nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < (R/2)*(t*L))]
      exact hTri (T L g (Y q)) (F g (Y q)) (F g (Y g))
    exact (h₁.trans (add_le_add hT (h₂.trans (add_le_add le_rfl hP)))).trans_eq (by
      dsimp [C]
      rw [add_mul]
      ac_rfl)
  obtain ⟨L₀, hL₀⟩ := exists_periodThreshold_of_forcing_finiteNet K Q Y Δ G C e e hQ hFrozenNet
    (hInputNet.mono fun _ h g q _ => h g q)
  refine ⟨L₀, fun L hL g hp => ?_⟩
  have hEq : C*e + e = ε := by
    calc
      _ = e*(C+1) := by ring
      _ = ε := ENNReal.div_mul_cancel (by positivity) hCoeff.ne
  simpa only [G, M, T, F, torus, plane, dite_eq_left hp] using (hL₀ L hL g).trans_eq hEq

end TiltedIsing.Impl.Reference.Packet7R1
