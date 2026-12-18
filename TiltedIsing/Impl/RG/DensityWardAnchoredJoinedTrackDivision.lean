-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardAnchoredJoinedTrackOrders
public import TiltedIsing.Impl.RG.DensityWardEarlierJoinMovingTrackRead
import TiltedIsing.Impl.RG.DensityTransferWordRescale
import TiltedIsing.Impl.Reference.SquareChartConnectedInputDivision
import all TiltedIsing.Impl.Reference.ReceivingContractions

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The joint terminal insertion uses the native field divisor. A
degree reserve chosen before the words pays this factor on every
retained fibre and keeps the same graph read and envelope. -/
theorem selectedWardAnchoredJoinedTrackOrders_of_divisorReserve
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κCap ρMin q : ℝ, 0 < κCap ∧ 0 < ρMin ∧ 0 < q ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Side := Ioi (0 : ℝ)
      let l : Filter Side := comap Subtype.val atTop
      let T (L : Side) := c/2*L.val
      let R := ((2 : ℝ)^j)⁻¹
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two j)
      ∀ κ ρ : ℝ, 0 ≤ κ → κ ≤ κCap → ρMin ≤ ρ → ‖nativeStepRatio D g j‖ ≤ 1/201 →
      ∀ {I H J : Type} {K : J → Type} [∀ a, Fintype (K a)] (e : (Σ a, K a) ≃ H)
        (ord : I → NativeEarlierJoinWord 0) (joint : H → NativeEarlierJoinWord 2)
        (O : Side → ∀ a, VM (ord a).degree 0) (U : Side → ∀ a, VM (joint a).degree 2)
        (E : I → ℝ≥0∞) (B : J → ℝ≥0∞),
      (∑' a, E a) < ⊤ → (∑' a, B a) < ⊤ →
      ENNReal.ofReal ((4 : ℝ)⁻¹ * q) * (∑' a, E a) ≤ (2 : ℝ≥0∞)⁻¹ →
      (∀ a, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(ord a).measure.variation) < ⊤ ∧
        Tendsto (fun L => earlierJoinBirthTorusMoment D κ R hR L (O L a - (ord a).measure)) l (𝓝 0)) →
      (∀ a, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(joint a).measure.variation) < ⊤ ∧
        Tendsto (fun L => earlierJoinBirthTorusMoment D κ R hR L (U L a - (joint a).measure)) l (𝓝 0)) →
      let mass (L : Side) {m : ℕ} (w : NativeEarlierJoinWord m) :=
        let : Fact (0 < R*T L) := ⟨mul_pos hR (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
        nativeJetMass (T L) κ ρ R R w.dirs w.measure
      (∀ᶠ L in l, (∀ a, mass L {ord a with measure := O L a} ≤ E a) ∧
        ∀ a, (∑ k, mass L {joint (e ⟨a,k⟩) with measure := U L (e ⟨a,k⟩)}) ≤ B a) →
      ∀ X : (L : Side) → (ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L.val),
      (∀ᶠ (L : Side) in l, WardJoinedTrackWindowRead D g L.val L.property j
        (fun a => {ord a with measure := O L a}) (fun a => {joint a with measure := U L a}) (X L)) →
      ∃ (μ : Side → ℕ → VectorMeasure (Pos 0 2) ℂ) (ν : ℕ → VectorMeasure (Pos 0 2) ℂ)
        (A : ℕ → ℝ≥0∞), (∑' r, A r) ≠ ⊤ ∧
        (∀ L r, (μ L r).variation univ ≤ A r) ∧
        (∀ r, Tendsto (fun L => (μ L r).etvDist (ν r)) l (𝓝 0)) ∧
        ∀ᶠ L in l, ∀ n r,
          let p := packet7C3WardPeriodicMode (T L) n
          p8IndexedFourierChildReadout (μ L r) (Sum.elim Fin.elim0 fun k => if k = 0 then -p else p) =
          ((L.val : ℂ)^2)⁻¹ * p8Graph c L.val (nativeReceivingCovariance D g L.val j)
            r (Fin.lastCases (rescaleEven (nativeDivisor D g j)⁻¹ (X L n))
              (fun _ : Fin r => p8Exponent D g L.val j)) scalarPart := by
  obtain ⟨κCap, ρMin, q, hκCap, hρMin, hq, hOrder⟩ := selectedWardAnchoredJoinedTrackOrders_of_wordTables P
  have hRoot : 0 < Real.sqrt 2 := by positivity
  refine ⟨κCap,ρMin * Real.sqrt 2,q,hκCap,mul_pos hρMin hRoot,hq,?_⟩
  intro i g j D c Side l T R hR κ ρ hκ hCap hρ hz I H J K hK e ord joint O U E B he hB
    hSmall hOrd hJoint mass hDom X hRead
  let ρ' := ρ / Real.sqrt 2
  have hρ' : ρMin ≤ ρ' := (le_div_iff₀ hRoot).mpr hρ
  have hρpos : 0 < ρ := (mul_pos hρMin hRoot).trans_le hρ
  have hWeight : ρ' ≤ ρ := div_le_self hρpos.le (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
  let d := (nativeDivisor D g j)⁻¹
  have hd : ‖d‖ ≤ 2 := (norm_nativeDivisor_inv_le_of_ratio D g j (hz.trans (by norm_num))).trans (by norm_num)
  let s (a : H) := d^((joint a).degree/2)
  let joint' (a : H) := {joint a with measure := s a • (joint a).measure}
  let U' (L : Side) (a : H) := s a • U L a
  have hJoint' (a : H) :
      (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(joint' a).measure.variation) < ⊤ ∧
      Tendsto (fun L => earlierJoinBirthTorusMoment D κ R hR L (U' L a - (joint' a).measure)) l (𝓝 0) := by
    let : Nonempty (Fin (joint a).degree ⊕ Fin 2) := ⟨.inr 0⟩
    refine ⟨?_,?_⟩
    · change (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(s a • (joint a).measure).variation) < ⊤
      rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
      exact ENNReal.mul_lt_top (by finiteness) (hJoint a).1
    · have hScale (L : Side) :
          earlierJoinBirthTorusMoment D κ R hR L (U' L a - (joint' a).measure) =
            ‖s a‖ₑ * earlierJoinBirthTorusMoment D κ R hR L (U L a - (joint a).measure) := by
        change earlierJoinBirthTorusMoment D κ R hR L (s a • U L a - s a • (joint a).measure) = _
        rw [← smul_sub]
        unfold earlierJoinBirthTorusMoment
        dsimp only
        rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
        rfl
      simpa only [hScale, mul_zero] using ENNReal.Tendsto.const_mul (a := ‖s a‖ₑ)
        (hJoint a).2 (Or.inr (by finiteness))
  refine hOrder i g j κ ρ' hκ hCap hρ' (hz.trans (by norm_num)) e ord joint' O U' E B
    he hB hSmall hOrd hJoint' ?_ (fun L n => rescaleEven d (X L n)) ?_
  · filter_upwards [hDom] with L hL
    let : Fact (0 < R*T L) := ⟨mul_pos hR (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
    refine ⟨fun a => le_trans ?_ (hL.1 a),fun a => le_trans ?_ (hL.2 a)⟩
    · unfold mass nativeJetMass
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by gcongr)) le_rfl
    · refine Finset.sum_le_sum fun k _ => ?_
      let a := e ⟨a,k⟩
      exact nativeSquareSource_inputDegreeReserve (T L) κ ρ R R 2 hR.le hρpos.le
        (by norm_num) d hd (joint a).dirs (U L a)
  · filter_upwards [hDom,hRead] with L hL hReadL
    unfold WardJoinedTrackWindowRead at hReadL ⊢
    let w : Window := ⟨D,L.val,L.property,0⟩
    have hUFin (a : H) : IsFiniteMeasure (U L a).variation := by
      let : Fact (0 < R*T L) := ⟨mul_pos hR (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
      let z := e.symm a
      have hz' : e ⟨z.1,z.2⟩ = a := e.apply_symm_apply a
      have hMass := (Finset.single_le_sum (f := fun k =>
        mass L {joint (e ⟨z.1,k⟩) with measure := U L (e ⟨z.1,k⟩)})
        (fun _ _ => bot_le) (Finset.mem_univ z.2)).trans (hL.2 z.1)
      rw [hz'] at hMass
      exact isFiniteMeasure_variation_of_nativeJetMass_lt_top (T L) κ ρ R R hκ hρpos hR
        (joint a).positive (joint a).dirs (U L a) (hMass.trans_lt ((ENNReal.le_tsum z.1).trans_lt hB))
    refine ⟨hReadL.1, ?_⟩
    intro n
    obtain ⟨hEven,hReadN⟩ := hReadL.2 n
    refine ⟨by rw [parityMap_rescaleEven, hEven], ?_⟩
    intro u
    let row (a : H) := {joint a with measure := U L a}
    let (a : H) : IsFiniteMeasure (row a).measure.variation := hUFin a
    exact earlierJoinEval_rescaled_masked_hasSum_of_read w j row
      (fun k => if k = 0 then -n else n) d (X L n) u (hReadN u)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
