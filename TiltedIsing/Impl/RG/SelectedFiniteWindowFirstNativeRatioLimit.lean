-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryNativeOrderLimits
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryNativeRatioRead
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryNativeRatioRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryRatioCompact
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticContinuation
import all TiltedIsing.Impl.Reference.SelectedUVStart

/-! # The first absorbed auxiliary ratio has the native physical limit -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- On a selected small disc, removing the physical UV cutoff and then
taking the physical period to infinity sends the first absorbed ratio to
the actual first native ratio. The auxiliary period limit is already
part of the definition of `zAt`. -/
theorem selectedFiniteWindow_zAt_one_physicalLimits_eq_native
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let S := {L : ℝ // max 1 (c/2)⁻¹ ≤ L}
      let w (L : S) (N : ℕ) : Window :=
        ⟨D,L.val,zero_lt_one.trans_le ((le_max_left _ _).trans L.property),N⟩
      ∃ Z : S → ℂ,
        (∀ᶠ L in atTop, Tendsto (fun N => zAt (w L N) g 1) atTop (𝓝 (Z L))) ∧
        Tendsto Z atTop (𝓝 (nativeStepRatio D (g : ℂ) 1)) := by
  classical
  obtain ⟨d₁,hd₁,H₁⟩ := selectedFiniteWindowFirstKineticOrders_commonEnvelope P
  obtain ⟨d₂,hd₂,H₂⟩ := selectedFiniteWindowFirstKineticOrders_physicalPeriodLimits P
  obtain ⟨d₃,hd₃,H₃⟩ := selectedNativeFirstKineticOrders_tendsto_auxiliaryTupleSums P
  obtain ⟨d₄,hd₄,H₄⟩ := selectedNativeStepRatio_one_eq_of_kineticOrderLimits P
  obtain ⟨d₅,hd₅,H₅⟩ := selectedFiniteWindowFirstAuxiliaryVacuumLog_summable P
  let K := Icc (s.val/(4*(1+b*s.val))) (1/2 : ℝ)
  have hpos : K ⊆ Ioi 0 := fun _ hx => lt_of_lt_of_le
    (div_pos s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))) hx.1
  obtain ⟨γ,hγ,HZ⟩ := finiteWindow_zAt_zero_iteratedRatio_on_compact K isCompact_Icc hpos
  let d := min (min (min d₁ d₂) (min d₃ d₄)) (min d₅ (γ*s.val^2))
  have hd : 0 < d := lt_min (lt_min (lt_min hd₁ hd₂) (lt_min hd₃ hd₄))
    (lt_min hd₅ (mul_pos hγ (pow_pos s.property _)))
  refine ⟨d,hd,?_⟩
  intro i g hg D c S w
  have hg₁ : |g| < d₁ := hg.trans_le ((min_le_left _ _).trans
    ((min_le_left _ _).trans (min_le_left _ _)))
  have hg₂ : |g| < d₂ := hg.trans_le ((min_le_left _ _).trans
    ((min_le_left _ _).trans (min_le_right _ _)))
  have hg₃ : |g| < d₃ := hg.trans_le ((min_le_left _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hg₄ : ‖(g : ℂ)‖ < d₄ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hg.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hg₅ : |g| < d₅ := hg.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  let l := (atTop : Filter S).curry (atTop : Filter ℕ)
  let : Nonempty S := ⟨⟨_,le_rfl⟩⟩
  have : IsDirectedOrder S := ⟨fun x y =>
    ⟨⟨max x.val y.val,x.property.trans (le_max_left _ _)⟩,le_max_left _ _,le_max_right _ _⟩⟩
  let : l.NeBot := by
    apply Filter.neBot_iff.2
    intro he
    have hh : ∀ᶠ _ : S × ℕ in l, False := by rw [he]; simp
    exact (eventually_curry_iff.mp hh).exists.choose_spec.exists.choose_spec
  have hS : Tendsto (Subtype.val : S → ℝ) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro y
    let x : S := ⟨max (max 1 (c/2)⁻¹) y,le_max_left _ _⟩
    exact (eventually_ge_atTop x).mono fun _ h => (le_max_right _ _).trans h
  let Z₀ (x : S × ℕ) := zAt (w x.1 x.2) g 0
  let z₀ := nativeStepRatio D (g : ℂ) 0
  have hRatio : Tendsto Z₀ l (𝓝 z₀) := by
    have hgNorm : ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ := by
      have hh := norm_selected_div_discriminant_le P i (g : ℂ)
      rw [Complex.norm_real,Real.norm_eq_abs] at hh
      exact hh.trans_lt ((div_lt_iff₀ (pow_pos s.property _)).mpr
        (hg.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    refine eventually_curry_iff.mpr ?_
    filter_upwards [hS.eventually (HZ D (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
      g hgNorm ε hε)] with L hL
    simpa only [Z₀,z₀,dist_eq_norm] using hL (w L 0).pos
  obtain ⟨price,hPrice,hPrices₀⟩ := H₁ i g hg₁
  obtain ⟨E,A,B,v,hE,hWindows,hPeriod⟩ := H₂ i g hg₂
  let Side := {L : ℝ // 0 < L}
  let m : Filter Side := comap Subtype.val atTop
  let : m.NeBot := by
    apply comap_neBot_iff.mpr
    intro t ht
    obtain ⟨R,hR⟩ := mem_atTop_sets.mp ht
    exact ⟨⟨max 1 R,zero_lt_one.trans_le (le_max_left _ _)⟩,hR _ (le_max_right _ _)⟩
  let row (x : S × ℕ) (r : ℕ) (p : Fin (r+1) → AuxiliaryCompensatedWord) (L : Side) :=
    selectedAuxiliaryBareWordKineticRead D L (Z₀ x) (fun k => auxiliaryCompensatedColors (p k))
      (fun k => auxiliaryCompensatedMeasure (w x.1 x.2) g (c/2*L.val) (Z₀ x) (p k))
  let a (x : S × ℕ) (r : ℕ) (p : Fin (r+1) → AuxiliaryCompensatedWord) := limUnder m (row x r p)
  have hPrices : ∀ᶠ x : S × ℕ in l, ‖Z₀ x‖ ≤ 1/8 ∧ ∀ (L : Side), 1 ≤ L.val →
      2*Real.pi/c ≤ L.val → ∀ r,
        HasSum (fun p => row x r p L) (finiteWindowFirstKineticOrder (w x.1 x.2) g L.val r) ∧
        (∀ p, ‖row x r p L‖ₑ ≤ price r p) := by
    refine eventually_curry_iff.mpr ?_
    filter_upwards [hS.eventually hPrices₀] with L hL
    exact (hL (w L 0).pos).mono fun N hN => ⟨hN.1,fun B hB hBS r =>
      ⟨(hN.2.1 B hB hBS r).1,(hN.2.1 B hB hBS r).2.1⟩⟩
  have hAux : ∀ᶠ x : S × ℕ in l, ∀ r p, Tendsto (row x r p) m (𝓝 (a x r p)) := by
    filter_upwards [hPrices] with x hX r p
    obtain ⟨t,ht⟩ := selectedAuxiliaryCompensatedWindowTuple_period_tendsto
      P i ((le_max_left _ _).trans x.1.property) x.2 g r p (hX.1.trans_lt (by norm_num))
    change Tendsto (row x r p) m (𝓝 t) at ht
    rw [show a x r p = t from ht.limUnder_eq]
    exact ht
  have hTail : ∀ᶠ L in m, 1 ≤ L.val ∧ 2*Real.pi/c ≤ L.val :=
    tendsto_comap.eventually ((eventually_ge_atTop (1 : ℝ)).and (eventually_ge_atTop (2*Real.pi/c)))
  have hBound : ∀ᶠ x : S × ℕ in l, ∀ r p, ‖a x r p‖ₑ ≤ price r p := by
    filter_upwards [hPrices,hAux] with x hx ha r p
    exact le_of_tendsto (ha r p).enorm (hTail.mono fun L h => (hx.2 L h.1 h.2 r).2 p)
  have hMap : map (Subtype.val : Side → ℝ) m = atTop := by
    rw [Filter.map_comap_of_mem]
    exact (eventually_gt_atTop (0 : ℝ)).mono fun L hL => ⟨⟨L,hL⟩,rfl⟩
  have hNative (r : ℕ) : Tendsto (fun L : ℝ =>
      nativeKineticTestTwo c L (nativeCenteredLogCoefficient D (g : ℂ) 1 L 0 0 0 (r+1)))
      atTop (𝓝 (v r)) := by
    obtain ⟨t,ht,hNative⟩ := H₃ i g hg₃ hRatio r
    have hLimit (p : Fin (r+1) → AuxiliaryCompensatedWord) :
        Tendsto (fun x => a x r p) l (𝓝 (t p)) := by
      obtain ⟨Ap,hAp,hCutAp⟩ := ht p
      exact hCutAp.congr' (by
        filter_upwards [hAp,hAux] with x hX hAx
        exact tendsto_nhds_unique hX (hAx r p))
    have hP : (∑' p, price r p) ≠ ⊤ :=
      ((ENNReal.le_tsum (f := fun r => ∑' p, price r p) r).trans_lt hPrice).ne
    have hJoint := tendsto_tsum_of_enorm_le_envelope (fun x => a x r) t (price r) hP
      (hBound.mono fun _ h => h r) hLimit
    have hCutA : ∀ᶠ x : S × ℕ in l, Tendsto (fun L : ℝ => finiteWindowFirstKineticOrder
        (w x.1 x.2) g L r) atTop (𝓝 (A x.1 x.2 r)) :=
      eventually_curry_iff.mpr (hWindows.mono fun L hL => hL.1.mono fun N hN => (hN.1 r).1)
    have h' : Tendsto (fun L : S => B L r) atTop (𝓝 (∑' p, t p)) := by
      refine tendsto_sectionLimits_of_curry (F := fun x : S × ℕ => A x.1 x.2 r)
        (hJoint.congr' ?_) (hWindows.mono fun _ h => (h.2 r).1)
      filter_upwards [hPrices,hAux,hCutA] with x hx ha hA
      have h := tendsto_tsum_of_enorm_le_envelope (fun L p => row x r p L) (a x r) (price r)
        hP (hTail.mono fun L h => (hx.2 L h.1 h.2 r).2) (ha r)
      have h₀ : Tendsto (fun L : ℝ => finiteWindowFirstKineticOrder (w x.1 x.2) g L r)
          atTop (𝓝 (∑' p, a x r p)) := by
        change map (fun L : ℝ => finiteWindowFirstKineticOrder (w x.1 x.2) g L r) atTop ≤ _
        rw [← hMap,Filter.map_map]
        exact h.congr' (hTail.mono fun L hL => (hx.2 L hL.1 hL.2 r).1.tsum_eq)
      exact tendsto_nhds_unique h₀ hA
    rw [tendsto_nhds_unique h' (hPeriod r)] at hNative
    exact hNative
  have hVac := auxiliaryVacuumLog_eventually_on_periodSide D g (max 1 (c/2)⁻¹)
    (zero_lt_one.trans_le (le_max_left _ _)) (H₅ i g hg₅)
  let q := ((packet7C3Parameters D).sqrtDisc : ℂ)
  let Z (L : S) := -(∑' r, B L r)/q
  refine ⟨Z,?_,?_⟩
  · filter_upwards [hWindows,hVac] with L hL hV
    have hCut := tendsto_tsum_of_enorm_le_envelope (A L) (B L) E hE.ne
      (hL.1.mono fun _ h r => (h.1 r).2) (fun r => (hL.2 r).1)
    exact (hCut.neg.div_const q).congr' (by
      filter_upwards [hL.1,hV] with N hN hV
      exact (hN.2 hV).symm)
  · rw [H₄ i g hg₄ v hNative]
    exact (tendsto_tsum_of_enorm_le_envelope B v E hE.ne
      (hWindows.mono fun _ h r => (h.2 r).2) hPeriod).neg.div_const q

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
