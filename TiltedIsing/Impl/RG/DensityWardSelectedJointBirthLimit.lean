-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardJointSeedMajorant
import TiltedIsing.Impl.RG.SelectedFiniteWindowPlanePriceLimit
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMarkedTrim
import TiltedIsing.Impl.Reference.SquareChartSourceDegree
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import all TiltedIsing.Impl.RG.ReferencePlanarBandCoefficient

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

set_option backward.isDefEq.respectTransparency false in
/-- The actual joint Ward UV mark supplies the signed two-source birth
words and their weighted plane limits at any smaller receiving exponent.
The same calibration multiplies the plane and torus coefficient. -/
theorem selectedWardJointBirth_planeInputs
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ δ cap : ℝ, 0 < δ ∧ 0 < cap ∧
      ∀ κ ∈ Ioc 0 cap, ∀ i, let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let Side := Ioi (0 : ℝ)
        let l : Filter Side := comap Subtype.val atTop
        let T (L : Side) := c/2*L.val
        let I := Σ f : {f : ℕ // 2 ≤ f ∧ Even f}, Fin f.val → Bool × Bool
        let mass (L : Side) {f : ℕ} (μ : VM f 2) :=
          let : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
          ∫⁻ x, referenceUV_torusSteinerWeight (T L) κ x ∂μ.variation
        ∀ g ∈ ball (0 : ℂ) δ, ∀ w₁ w₂ : ℤˣ,
          ∃ (birth : I → NativeEarlierJoinWord 2) (A : Side → ∀ a, VM (birth a).degree 2)
            (E : I → ℝ≥0∞), (∑' a, E a) < ⊤ ∧
            (∀ a, Tendsto (fun L => mass L (A L a - (birth a).measure)) l (𝓝 0)) ∧
            (∀ a, (∫⁻ x, referencePlanar_steinerWeight κ x ∂(birth a).measure.variation) < ⊤) ∧
            (∀ᶠ L : Side in l,
              let : Fact (0 < 1*T L) := ⟨by
                rw [one_mul]
                exact mul_pos (packet7InitialRadius_half_pos D) L.property⟩
              ∀ a, nativeJetMass (T L) κ ρ 1 1 (birth a).dirs (A L a) ≤ E a) ∧
            ∀ᶠ L : Side in l, ∀ n : ℤ × ℤ,
              let window : Window := ⟨D,L.val,L.property,0⟩
              let Q := nativeReceivingLowModeProjection c L.val 0
              let a (n p : ℤ × ℤ) := if p = n then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
              let J := (packet7C3WardAbsorbedMarks D g L.val w₁ w₂ (a n) (a (-n)) 0).2.2
              parityMap _ J = J ∧ ∀ u : Finset (Fin (4*irDim c L.val)),
                HasSum (fun a => (basis (irDim c L.val)).coord u (Q
                  (earlierJoinEval window ![n,-n] {birth a with measure := A L a})))
                  ((basis (irDim c L.val)).coord u (Q J)) := by
  obtain ⟨δ, k, kp, B, hδ, hk, hkp, hB, hRows⟩ :=
    selectedWardSampledJointWords_weightedMaskedRead_and_steinerLimit P (8*ρ) (by positivity)
  refine ⟨δ,min k kp,hδ,lt_min hk hkp,?_⟩
  intro κ hκ i D c Side l T I mass g hg w₁ w₂
  obtain ⟨U,V,hLimit,hBudget,hRead⟩ := hRows i g hg w₁ w₂
  let G := packet7C3Parameters D
  let C : ℂ := 2 * (((c/2 : ℝ) : ℂ) * G.sqrtDisc)⁻¹ ^ 2 * (G.Z : ℂ)⁻¹ ^ 2 *
    (packet7C3WardInitialDensity D g w₁)⁻¹ * (packet7C3WardInitialDensity D g w₂)⁻¹
  let t (L : Side) : {x : ℝ // 1 ≤ x} := ⟨max 1 (T L),le_max_left ..⟩
  let birth (a : I) : NativeEarlierJoinWord 2 :=
    ⟨a.1.val,a.2,fun _ => [],a.1.property.2,zero_lt_two.trans_le a.1.property.1,
      fun _ => Nat.zero_le _, C • V a⟩
  let A (L : Side) (a : I) : VM (birth a).degree 2 := C • U a (t L)
  have hPull : Tendsto (Subtype.val : Side → ℝ) l atTop := tendsto_comap
  have hCo : map (Subtype.val : Side → ℝ) l = atTop := by
    apply map_comap_of_mem
    rw [Subtype.range_val_subtype]
    exact eventually_gt_atTop 0
  let : l.NeBot := Filter.NeBot.of_map (by rw [hCo]; infer_instance)
  have hTpos (L : Side) : 0 < T L := mul_pos (packet7InitialRadius_half_pos D) L.property
  let Tpos (L : Side) : Ioi (0 : ℝ) := ⟨T L,hTpos L⟩
  have hT : Tendsto (fun L => (Tpos L).val) l atTop :=
    (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr hPull
  have hSide : ∀ᶠ L : Side in l, 1 ≤ T L := hT.eventually_ge_atTop 1
  obtain ⟨M,_,hM,hMass⟩ := wardJointSeed_has_commonMajorant_of_degreeReserve k ρ B hB.lt_top U hBudget
  have hκk := hκ.2.trans (min_le_left k kp)
  have hκp := hκ.2.trans (min_le_right k kp)
  have hWord (L : Side) (hL : 1 ≤ T L) (a : I) :
      let : Fact (0 < 1*T L) := ⟨by rw [one_mul]; exact hTpos L⟩
      nativeJetMass (T L) κ ρ 1 1 (birth a).dirs (A L a) ≤ ‖C‖ₑ * M a := by
    intro hRT
    let : Fact (0 < T L) := ⟨hTpos L⟩
    let : Nonempty (Fin (birth a).degree ⊕ Fin 2) := ⟨.inr 0⟩
    have ht : (t L).val = T L := max_eq_right hL
    have hm := hMass (t L) a
    simp only [A, birth, nativeJetMass_smul_eq]
    apply mul_le_mul' le_rfl
    refine le_trans ?_ hm
    unfold nativeJetMass
    apply mul_le_mul' le_rfl
    simp only [one_mul, ht]
    exact lintegral_mono fun x => referenceTorus_torusSteinerWeight_mono (T L) hκk (fun i => 1 • x i)
  have hLim (a : I) : Tendsto (fun L => mass L (A L a - (birth a).measure)) l (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := ‖C‖ₑ) ((hLimit a).comp hPull) (Or.inr enorm_ne_top)
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hSide] with L hL
    let : Fact (0 < T L) := ⟨hTpos L⟩
    have hScale := congrArg (fun μ => mass L μ) (smul_sub C (U a (t L)) (V a))
    change mass L (C • U a (t L) - C • V a) ≤ _
    rw [← hScale]
    change (∫⁻ x, referenceUV_torusSteinerWeight (T L) κ x ∂(C • (U a (t L) - V a)).variation) ≤ _
    rw [weightedVariation_smul]
    simp only [Function.comp_apply]
    rw [dite_eq_left (show 1 ≤ packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L.val from hL)]
    exact mul_le_mul' le_rfl (lintegral_mono fun x =>
      referenceTorus_torusSteinerWeight_mono (T L) hκp x)
  have hPlane (a : I) : (∫⁻ x, referencePlanar_steinerWeight κ x ∂(birth a).measure.variation) < ⊤ := by
    let : Nonempty (Fin (birth a).degree ⊕ Fin 2) := ⟨.inr 0⟩
    have hVar : Tendsto (fun L => ((birth a).measure - A L a).variation univ) l (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hLim a) (fun _ => bot_le) ?_
      intro L
      let : Fact (0 < T L) := ⟨hTpos L⟩
      change ((birth a).measure - A L a).variation univ ≤ mass L (A L a - (birth a).measure)
      rw [← VectorMeasure.variation_neg ((birth a).measure - A L a), neg_sub, ← lintegral_one]
      exact lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (T L) κ hκ.1.le x
    let b := (ENNReal.ofReal (ρ^(birth a).degree))⁻¹ * (‖C‖ₑ * M a)
    have hp : ENNReal.ofReal (ρ^(birth a).degree) ≠ 0 := by positivity
    have hb : b < ⊤ := ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hp).lt_top
      (ENNReal.mul_lt_top enorm_lt_top ((ENNReal.le_tsum a).trans_lt hM))
    refine (show _ ≤ b from ?_).trans_lt hb
    simpa only [one_smul] using
      finiteWindowPlaneSteiner_mass_le_of_periodVariation Tpos hT 1 κ zero_lt_one hκ.1.le
        (fun L => A L a) (birth a).measure hVar b (by
          filter_upwards [hSide] with L hL
          have h := hWord L hL a
          have hs : ENNReal.ofReal (ρ^(birth a).degree) * mass L (A L a) ≤ ‖C‖ₑ * M a := by
            simpa only [nativeJetMass, Real.sqrt_one, one_pow, mul_one, div_one, one_mul, one_smul] using h
          have hh := mul_le_mul' (show (ENNReal.ofReal (ρ^(birth a).degree))⁻¹ ≤ _ from le_rfl) hs
          rw [← mul_assoc, ENNReal.inv_mul_cancel hp ENNReal.ofReal_ne_top, one_mul] at hh
          simpa only [one_mul, one_smul] using hh)
  refine ⟨birth,A,fun a => ‖C‖ₑ * M a,?_,hLim,hPlane,hSide.mono (fun L hL a => hWord L hL a),?_⟩
  · rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top enorm_lt_top hM
  · filter_upwards [hSide,hPull.eventually hRead] with L hL hAt n
    obtain ⟨_,hEven,hSum⟩ := hAt L.property hL n
    refine ⟨hEven,fun u => (hSum u).congr_fun fun a => ?_⟩
    obtain ⟨w,_,hw⟩ := coord_receivingProjection c L.val 0 u
    let window : Window := ⟨D,L.val,L.property,0⟩
    let Q := nativeReceivingLowModeProjection c L.val 0
    let Y := U a ⟨T L,hL⟩
    have ht : t L = ⟨T L,hL⟩ := Subtype.ext (max_eq_right hL)
    change (basis _).coord u (Q (finiteWindowTransferWord window a.2 (fun _ => [])
        ![n,-n] (C • U a (t L)))) =
      (basis _).coord u (Q (C • finiteWindowTransferWord window a.2 (fun _ => []) ![n,-n] Y))
    rw [ht]
    let : Fact (0 < 1*(t L).val) := ⟨by rw [one_mul]; exact zero_lt_one.trans_le (t L).property⟩
    have hFinite : IsFiniteMeasure (U a (t L)).variation :=
      isFiniteMeasure_variation_of_nativeJetMass_lt_top (t L).val k ρ 1 1 hk.le hρ zero_lt_one
        (zero_lt_two.trans_le a.1.property.1) (fun _ => []) (U a (t L))
        ((hMass (t L) a).trans_lt ((ENNReal.le_tsum a).trans_lt hM))
    let : IsFiniteMeasure Y.variation := by simpa only [Y, ht] using hFinite
    have hw' (Z : Alg (irDim c L.val)) : (basis _).coord u (Q Z) = w * (basis _).coord u Z := hw Z
    change _ = (basis _).coord u (Q (C • finiteWindowTransferWord window a.2 (fun _ => []) ![n,-n] Y))
    rw [hw',hw',map_smul,smul_eq_mul]
    exact congrArg (fun z => w * z)
      (finiteWindowTransferWord_coord_smul window a.2 (fun _ => []) ![n,-n] Y C u)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
