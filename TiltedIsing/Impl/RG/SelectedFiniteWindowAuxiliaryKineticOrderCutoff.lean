-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticGeometric
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryPhysicalCutoffKinetic
import TiltedIsing.Impl.Reference.PositionKineticContactDifference
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryRatioCutoff
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryRatioCompact
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticContinuation
import all TiltedIsing.Impl.Reference.SelectedUVStart

/-! # Signed kinetic orders with auxiliary period removal before the UV cutoff -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The common signed word envelope passes each connected kinetic order
through cutoff removal after the auxiliary period has tended to infinity. -/
theorem selectedFiniteWindowFirstKineticOrders_cutoff_after_auxiliary_of_ratio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Q := packet7C3Parameters D
      ∃ E : ℕ → ℝ≥0∞, (∑' r, E r) < ⊤ ∧
        ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) (hSize : 1 ≤ (c/2)*L),
          let w (N : ℕ) : Window := ⟨D,L,zero_lt_one.trans_le hL,N⟩
          ∀ z : ℂ, Tendsto (fun N => zAt (w N) g 0) atTop (𝓝 z) →
          ∃ A : ℕ → ℕ → ℂ, ∃ B : ℕ → ℂ,
            (∀ᶠ N in atTop,
              (∀ r, Tendsto (fun V : ℝ => finiteWindowFirstKineticOrder (w N) g V r)
                atTop (𝓝 (A N r)) ∧ ‖A N r‖ₑ ≤ E r) ∧
              ((∀ᶠ V : ℝ in atTop, Summable (fun r => ‖scalarPart
                (stepLogCoefficient (Q.shellCovariance c V 0 (zAt (w N) g 0))
                  (substitute (gmt20NativeShellInput Q c V (zAt (w N) g 0)
                    (ordinary (w N) g 0 V))) r)‖)) →
                zAt (w N) g 1 = -(∑' r, A N r) / (Q.sqrtDisc : ℂ))) ∧
            ∀ r, Tendsto (fun N => A N r) atTop (𝓝 (B r)) := by
  classical
  obtain ⟨d,hd,H⟩ := selectedFiniteWindowFirstKineticOrders_commonEnvelope P
  refine ⟨d,hd,?_⟩
  intro i g hg D c Q
  obtain ⟨price,hE,hOrders⟩ := H i g hg
  let E (r : ℕ) := ∑' p, price r p
  refine ⟨E,hE,?_⟩
  filter_upwards [hOrders,selectedAuxiliaryCompensatedWindow_periodFirst_cutoff_tendsto P i]
    with L hOrdersL hCutL
  intro hL hSize w z hZ
  have hz₈ : ‖z‖ ≤ 1/8 := le_of_tendsto hZ.norm ((hOrdersL (w 0).pos).mono fun _ h => h.1)
  have hz : ‖z‖ < 1/4 := hz₈.trans_lt (by norm_num)
  let S := {V : ℝ // 0 < V}
  let l : Filter S := comap Subtype.val atTop
  let : l.NeBot := by
    apply comap_neBot_iff.mpr
    intro t ht
    obtain ⟨R,hR⟩ := mem_atTop_sets.mp ht
    exact ⟨⟨max 1 R,zero_lt_one.trans_le (le_max_left _ _)⟩,hR _ (le_max_right _ _)⟩
  let row (N r : ℕ) (p : Fin (r+1) → AuxiliaryCompensatedWord) (V : S) :=
    selectedAuxiliaryBareWordKineticRead D V (zAt (w N) g 0)
      (fun k => auxiliaryCompensatedColors (p k))
      (fun k => auxiliaryCompensatedMeasure (w N) g (c/2*V.val) (zAt (w N) g 0) (p k))
  let a (N r : ℕ) (p : Fin (r+1) → AuxiliaryCompensatedWord) := limUnder l (row N r p)
  have hAux : ∀ᶠ N in atTop, ∀ r p, Tendsto (row N r p) l (𝓝 (a N r p)) := by
    filter_upwards [hOrdersL (w 0).pos] with N hN r p
    obtain ⟨v,hv⟩ := selectedAuxiliaryCompensatedWindowTuple_period_tendsto
      P i hL N g r p (hN.1.trans_lt (by norm_num))
    change Tendsto (row N r p) l (𝓝 v) at hv
    rw [show a N r p = v from hv.limUnder_eq]
    exact hv
  choose v hv using fun r p => hCutL hL hSize g z hz hZ r p
  have hLimit (r : ℕ) (p : Fin (r+1) → AuxiliaryCompensatedWord) :
      Tendsto (fun N => a N r p) atTop (𝓝 (hv r p).choose) := by
    let V := (hv r p).choose_spec
    apply V.2.congr'
    filter_upwards [V.1,hAux] with N hN hAuxN
    exact tendsto_nhds_unique hN (hAuxN r p)
  let A (N r : ℕ) := ∑' p, a N r p
  let B (r : ℕ) := ∑' p, (hv r p).choose
  have hTail : ∀ᶠ V in l, 1 ≤ V.val ∧ 2*Real.pi/c ≤ V.val :=
    tendsto_comap.eventually ((eventually_ge_atTop (1 : ℝ)).and (eventually_ge_atTop (2*Real.pi/c)))
  have hPrice (r : ℕ) : (∑' p, price r p) ≠ ⊤ :=
    ((ENNReal.le_tsum (f := E) r).trans_lt hE).ne
  have hCommon : ∀ᶠ N in atTop, ∀ r p, ‖a N r p‖ₑ ≤ price r p := by
    filter_upwards [hOrdersL (w 0).pos,hAux] with N hN hAuxN r p
    exact le_of_tendsto (hAuxN r p).enorm
      (hTail.mono fun V h => ((hN.2.1 V h.1 h.2 r).2.1 p))
  refine ⟨A,B,?_,fun r => tendsto_tsum_of_enorm_le_envelope (fun N => a N r) (fun p => (hv r p).choose)
    (price r) (hPrice r) (hCommon.mono fun _ h => h r) (hLimit r)⟩
  filter_upwards [hOrdersL (w 0).pos,hAux] with N hN hAuxN
  have hMap : map (Subtype.val : S → ℝ) l = atTop := by
    rw [Filter.map_comap_of_mem]
    exact (eventually_gt_atTop (0 : ℝ)).mono fun L hL => ⟨⟨L,hL⟩,rfl⟩
  have hLim (r : ℕ) : Tendsto (fun V : ℝ => finiteWindowFirstKineticOrder (w N) g V r)
      atTop (𝓝 (A N r)) := by
    have h := tendsto_tsum_of_enorm_le_envelope (fun V p => row N r p V) (a N r) (price r)
      (hPrice r) (hTail.mono fun V h => (hN.2.1 V h.1 h.2 r).2.1) (hAuxN r)
    have h' := h.congr' (hTail.mono fun V h => (hN.2.1 V h.1 h.2 r).1.tsum_eq)
    change map (fun V : ℝ => finiteWindowFirstKineticOrder (w N) g V r) atTop ≤ _
    rw [← hMap,Filter.map_map]
    exact h'
  have hBound : ∀ᶠ V : ℝ in atTop, ∀ r, ‖finiteWindowFirstKineticOrder (w N) g V r‖ₑ ≤ E r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),eventually_ge_atTop (2*Real.pi/c)] with V hV hSize
    exact fun r => (hN.2.1 ⟨V,zero_lt_one.trans_le hV⟩ hV hSize r).2.2
  exact ⟨fun r => ⟨hLim r,le_of_tendsto (hLim r).enorm (hBound.mono fun _ h => h r)⟩,
    fun hVac => finiteWindow_zAt_one_eq_of_kineticOrderLimits (w N) g (A N) E hE.ne hVac hBound hLim⟩

/-- On the selected compact-width disc, the actual incoming ratio
provides the cutoff limit for the compensated kinetic orders. -/
theorem selectedFiniteWindowFirstKineticOrders_cutoff_after_auxiliary
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Q := packet7C3Parameters D
      ∃ E : ℕ → ℝ≥0∞, (∑' r, E r) < ⊤ ∧
        ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) (hSize : 1 ≤ (c/2)*L),
          let w (N : ℕ) : Window := ⟨D,L,zero_lt_one.trans_le hL,N⟩
          ∃ A : ℕ → ℕ → ℂ, ∃ B : ℕ → ℂ,
            (∀ᶠ N in atTop,
              (∀ r, Tendsto (fun V : ℝ => finiteWindowFirstKineticOrder (w N) g V r)
                atTop (𝓝 (A N r)) ∧ ‖A N r‖ₑ ≤ E r) ∧
              ((∀ᶠ V : ℝ in atTop, Summable (fun r => ‖scalarPart
                (stepLogCoefficient (Q.shellCovariance c V 0 (zAt (w N) g 0))
                  (substitute (gmt20NativeShellInput Q c V (zAt (w N) g 0)
                    (ordinary (w N) g 0 V))) r)‖)) →
                zAt (w N) g 1 = -(∑' r, A N r) / (Q.sqrtDisc : ℂ))) ∧
            ∀ r, Tendsto (fun N => A N r) atTop (𝓝 (B r)) := by
  obtain ⟨d,hd,H⟩ := selectedFiniteWindowFirstKineticOrders_cutoff_after_auxiliary_of_ratio P
  let K := Icc (s.val/(4*(1+b*s.val))) (1/2 : ℝ)
  have hK : IsCompact K := isCompact_Icc
  have hpos : K ⊆ Ioi 0 := fun _ hx => lt_of_lt_of_le
    (div_pos s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))) hx.1
  obtain ⟨γ,hγ,hZ⟩ := finiteWindow_zAt_zero_cutoff_then_period_on_compact K hK hpos
  have hs : 0 < s.val^2 := pow_pos s.property _
  refine ⟨min d (γ*s.val^2),lt_min hd (mul_pos hγ hs),?_⟩
  intro i g hg D c Q
  have hWidth : c/2 ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hgNorm : ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ := by
    have hy := norm_selected_div_discriminant_le P i (g : ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at hy
    exact hy.trans_lt ((div_lt_iff₀ hs).mpr (hg.trans_le (min_le_right _ _)))
  obtain ⟨Z,hCut,_⟩ := hZ D hWidth g hgNorm
  obtain ⟨E,hE,h⟩ := H i g (hg.trans_le (min_le_left _ _))
  refine ⟨E,hE,?_⟩
  filter_upwards [h,hCut] with L hL hRatio
  intro hLarge hSize
  exact hL hLarge hSize (Z L) (hRatio (zero_lt_one.trans_le hLarge))

/-- Absolute vacuum-log summability for the first prepared shell
at its actual incoming ratio, on a tail of auxiliary periods. -/
@[expose] def finiteWindowFirstAuxiliaryVacuumLogSummable (w : Window) (g : ℝ) : Prop :=
  let c := packet7InitialRadius w.D
  let Q := packet7C3Parameters w.D
  let z := zAt w g 0
  ∀ᶠ V : ℝ in atTop, Summable (fun r => ‖scalarPart
    (stepLogCoefficient (Q.shellCovariance c V 0 z)
      (substitute (gmt20NativeShellInput Q c V z (ordinary w g 0 V))) r)‖)

/-- The actual connected kinetic orders have auxiliary, UV and physical
period limits in that order, with a common summable price for the
signed auxiliary and cutoff limits on the selected small disc. -/
theorem selectedFiniteWindowFirstKineticOrders_physicalPeriodLimits
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Q := packet7C3Parameters D
      let S := {L : ℝ // max 1 (c/2)⁻¹ ≤ L}
      let w (L : S) (N : ℕ) : Window :=
        ⟨D,L.val,zero_lt_one.trans_le ((le_max_left _ _).trans L.property),N⟩
      ∃ (E : ℕ → ℝ≥0∞) (A : S → ℕ → ℕ → ℂ) (B : S → ℕ → ℂ) (v : ℕ → ℂ),
        (∑' r, E r) < ⊤ ∧
        (∀ᶠ L in atTop, (∀ᶠ N in atTop,
          (∀ r, Tendsto (fun V : ℝ => finiteWindowFirstKineticOrder (w L N) g V r)
            atTop (𝓝 (A L N r)) ∧ ‖A L N r‖ₑ ≤ E r) ∧
          (finiteWindowFirstAuxiliaryVacuumLogSummable (w L N) g →
            zAt (w L N) g 1 = -(∑' r, A L N r)/(Q.sqrtDisc : ℂ))) ∧
          (∀ r, Tendsto (fun N => A L N r) atTop (𝓝 (B L r)) ∧ ‖B L r‖ₑ ≤ E r)) ∧
        ∀ r, Tendsto (fun L => B L r) atTop (𝓝 (v r)) := by
  classical
  obtain ⟨d₁,hd₁,H⟩ := selectedFiniteWindowFirstKineticOrders_commonEnvelope P
  obtain ⟨d₂,hd₂,H₂⟩ := selectedFiniteWindowFirstKineticOrders_cutoff_after_auxiliary P
  let K := Icc (s.val/(4*(1+b*s.val))) (1/2 : ℝ)
  have hK : IsCompact K := isCompact_Icc
  have hpos : K ⊆ Ioi 0 := fun _ hx => lt_of_lt_of_le
    (div_pos s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))) hx.1
  obtain ⟨γ,hγ,hZ⟩ := finiteWindow_zAt_zero_iteratedRatio_on_compact K hK hpos
  have hs : 0 < s.val^2 := pow_pos s.property _
  refine ⟨min (min d₁ d₂) (γ*s.val^2),lt_min (lt_min hd₁ hd₂) (mul_pos hγ hs),?_⟩
  intro i g hg D c Q S w
  have hWidth : c/2 ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hgNorm : ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ := by
    have hy := norm_selected_div_discriminant_le P i (g : ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at hy
    exact hy.trans_lt ((div_lt_iff₀ hs).mpr (hg.trans_le (min_le_right _ _)))
  obtain ⟨price,hE,hOrders⟩ := H i g (hg.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨E,hE₂,hCut⟩ := H₂ i g (hg.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  let l := (atTop : Filter S).curry (atTop : Filter ℕ)
  let A (L : S) (N r : ℕ) := limUnder atTop (fun V : ℝ => finiteWindowFirstKineticOrder (w L N) g V r)
  let B (L : S) (r : ℕ) := limUnder atTop (fun N => A L N r)
  let : Nonempty S := ⟨⟨_,le_rfl⟩⟩
  have : IsDirectedOrder S := ⟨fun a b =>
    ⟨⟨max a.val b.val,a.property.trans (le_max_left _ _)⟩,le_max_left _ _,le_max_right _ _⟩⟩
  let : l.NeBot := by
    apply Filter.neBot_iff.2
    intro h
    have hh : ∀ᶠ _ : S × ℕ in l, False := by rw [h]; simp
    exact (eventually_curry_iff.mp hh).exists.choose_spec.exists.choose_spec
  have hS : Tendsto (fun L : S => L.val) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    let t : S := ⟨max (max 1 (c/2)⁻¹) b,le_max_left _ _⟩
    exact (eventually_ge_atTop t).mono fun _ h => (le_max_right _ _).trans h
  have hCut' : ∀ᶠ L in atTop, (∀ᶠ N in atTop,
      (∀ r, Tendsto (fun V : ℝ => finiteWindowFirstKineticOrder (w L N) g V r) atTop (𝓝 (A L N r)) ∧
        ‖A L N r‖ₑ ≤ E r) ∧
      (finiteWindowFirstAuxiliaryVacuumLogSummable (w L N) g →
        zAt (w L N) g 1 = -(∑' r, A L N r)/(Q.sqrtDisc : ℂ))) ∧
      (∀ r, Tendsto (fun N => A L N r) atTop (𝓝 (B L r)) ∧ ‖B L r‖ₑ ≤ E r) := by
    filter_upwards [hS.eventually hCut] with L hL
    have hLarge := (le_max_left _ _).trans L.property
    have hSize : 1 ≤ (c/2)*L.val := by
      have hh := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans L.property)
        (packet7InitialRadius_half_pos D).le
      rwa [mul_inv_cancel₀ (packet7InitialRadius_half_pos D).ne'] at hh
    obtain ⟨A₀,B₀,hA₀,hB₀⟩ := hL hLarge hSize
    have hA : ∀ᶠ N in atTop, ∀ r, A L N r = A₀ N r := hA₀.mono fun N h r => (h.1 r).1.limUnder_eq
    refine ⟨?_, fun r => ?_⟩
    · filter_upwards [hA,hA₀] with N hEq hN
      have hRow : A L N = A₀ N := funext hEq
      rw [hRow]
      exact hN
    · have hh := (hB₀ r).congr' (hA.mono fun N h => (h r).symm)
      have hB : B L r = B₀ r := hh.limUnder_eq
      rw [hB]
      exact ⟨hh,le_of_tendsto (hB₀ r).enorm (hA₀.mono fun N h => (h.1 r).2)⟩
  let z := nativeStepRatio D (g : ℂ) 0
  let Z (x : S × ℕ) := zAt (w x.1 x.2) g 0
  have hRatio : Tendsto Z l (𝓝 z) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    refine eventually_curry_iff.mpr ?_
    filter_upwards [hS.eventually (hZ D hWidth g hgNorm ε hε)] with L hL
    simpa only [Z,z,dist_eq_norm] using hL (w L 0).pos
  have hPrices : ∀ᶠ x : S × ℕ in l, ‖Z x‖ ≤ 1/8 ∧
      ∀ (V : {V : ℝ // 0 < V}), 1 ≤ V.val → 2*Real.pi/c ≤ V.val → ∀ r,
        let row (p : Fin (r+1) → AuxiliaryCompensatedWord) :=
          selectedAuxiliaryBareWordKineticRead D V (Z x) (fun k => auxiliaryCompensatedColors (p k))
            (fun k => auxiliaryCompensatedMeasure (w x.1 x.2) g (c/2*V.val) (Z x) (p k))
        HasSum row (finiteWindowFirstKineticOrder (w x.1 x.2) g V.val r) ∧
          ∀ p, ‖row p‖ₑ ≤ price r p := by
    refine eventually_curry_iff.mpr ?_
    filter_upwards [hS.eventually hOrders] with L hL
    exact (hL (w L 0).pos).mono fun N hN => ⟨hN.1,fun V hV hSize r =>
      ⟨(hN.2.1 V hV hSize r).1,(hN.2.1 V hV hSize r).2.1⟩⟩
  have hz : ‖z‖ < 1/4 := (le_of_tendsto hRatio.norm (hPrices.mono fun _ h => h.1)).trans_lt (by norm_num)
  let T := {V : ℝ // 0 < V}
  let m : Filter T := comap Subtype.val atTop
  let : m.NeBot := by
    apply comap_neBot_iff.mpr
    intro t ht
    obtain ⟨R,hR⟩ := mem_atTop_sets.mp ht
    exact ⟨⟨max 1 R,zero_lt_one.trans_le (le_max_left _ _)⟩,hR _ (le_max_right _ _)⟩
  let row (x : S × ℕ) (r : ℕ) (p : Fin (r+1) → AuxiliaryCompensatedWord) (V : T) :=
    selectedAuxiliaryBareWordKineticRead D V (Z x) (fun k => auxiliaryCompensatedColors (p k))
      (fun k => auxiliaryCompensatedMeasure (w x.1 x.2) g (c/2*V.val) (Z x) (p k))
  let a (x : S × ℕ) (r : ℕ) (p : Fin (r+1) → AuxiliaryCompensatedWord) :=
    limUnder m (row x r p)
  have hAux : ∀ᶠ x : S × ℕ in l, ∀ r p, Tendsto (row x r p) m (𝓝 (a x r p)) := by
    filter_upwards [hPrices] with x hX r p
    obtain ⟨v,hv⟩ := selectedAuxiliaryCompensatedWindowTuple_period_tendsto
      P i ((le_max_left _ _).trans x.1.property) x.2 g r p (hX.1.trans_lt (by norm_num))
    change Tendsto (row x r p) m (𝓝 v) at hv
    rw [show a x r p = v from hv.limUnder_eq]
    exact hv
  choose v hv using fun r p =>
    selectedAuxiliaryCompensatedWindow_periodFirst_physical_tendsto_of_ratio P i g z hz r p hRatio
  have hLimit (r : ℕ) (p : Fin (r+1) → AuxiliaryCompensatedWord) :
      Tendsto (fun x => a x r p) l (𝓝 (hv r p).choose) :=
    (hv r p).choose_spec.2.congr' (by
      filter_upwards [(hv r p).choose_spec.1,hAux] with x hx ha
      exact tendsto_nhds_unique hx (ha r p))
  let lim (r : ℕ) := ∑' p, (hv r p).choose
  have hTail : ∀ᶠ V in m, 1 ≤ V.val ∧ 2*Real.pi/c ≤ V.val :=
    tendsto_comap.eventually ((eventually_ge_atTop (1 : ℝ)).and (eventually_ge_atTop (2*Real.pi/c)))
  have hPrice (r : ℕ) : (∑' p, price r p) ≠ ⊤ :=
    ((ENNReal.le_tsum (f := fun r => ∑' p, price r p) r).trans_lt hE).ne
  have hBound : ∀ᶠ x : S × ℕ in l, ∀ r p, ‖a x r p‖ₑ ≤ price r p := by
    filter_upwards [hPrices,hAux] with x hx ha r p
    exact le_of_tendsto (ha r p).enorm (hTail.mono fun V h => (hx.2 V h.1 h.2 r).2 p)
  refine ⟨E,A,B,lim,hE₂,hCut',fun r => ?_⟩
  have hJoint := tendsto_tsum_of_enorm_le_envelope (fun x => a x r) (fun p => (hv r p).choose)
    (price r) (hPrice r) (hBound.mono fun _ h => h r) (hLimit r)
  have hMap : map (Subtype.val : T → ℝ) m = atTop := by
    rw [Filter.map_comap_of_mem]
    exact (eventually_gt_atTop (0 : ℝ)).mono fun L hL => ⟨⟨L,hL⟩,rfl⟩
  have hCutA : ∀ᶠ x : S × ℕ in l, Tendsto (fun V : ℝ => finiteWindowFirstKineticOrder
      (w x.1 x.2) g V r) atTop (𝓝 (A x.1 x.2 r)) :=
    eventually_curry_iff.mpr (hCut'.mono fun L hL => hL.1.mono fun N hN => (hN.1 r).1)
  refine tendsto_sectionLimits_of_curry (F := fun x : S × ℕ => A x.1 x.2 r)
    (hJoint.congr' ?_) (hCut'.mono fun _ h => (h.2 r).1)
  filter_upwards [hPrices,hAux,hCutA] with x hx ha hA
  have h := tendsto_tsum_of_enorm_le_envelope (fun V p => row x r p V) (a x r) (price r)
    (hPrice r) (hTail.mono fun V h => (hx.2 V h.1 h.2 r).2) (ha r)
  have h' : Tendsto (fun V : ℝ => finiteWindowFirstKineticOrder (w x.1 x.2) g V r)
      atTop (𝓝 (∑' p, a x r p)) := by
    change map (fun V : ℝ => finiteWindowFirstKineticOrder (w x.1 x.2) g V r) atTop ≤ _
    rw [← hMap,Filter.map_map]
    exact h.congr' (hTail.mono fun V hV => (hx.2 V hV.1 hV.2 r).1.tsum_eq)
  exact tendsto_nhds_unique h' hA

/-- The absorbed ratio converges through the cutoff and then the
physical period when the first auxiliary vacuum logarithm is summable. -/
theorem selectedFiniteWindow_zAt_one_physicalLimits_of_auxiliaryVacuum
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let S := {L : ℝ // max 1 (c/2)⁻¹ ≤ L}
      let w (L : S) (N : ℕ) : Window :=
        ⟨D,L.val,zero_lt_one.trans_le ((le_max_left _ _).trans L.property),N⟩
      (∀ᶠ L in atTop, ∀ᶠ N in atTop, finiteWindowFirstAuxiliaryVacuumLogSummable (w L N) g) →
      ∃ Z : S → ℂ, ∃ z : ℂ,
        (∀ᶠ L in atTop, Tendsto (fun N => zAt (w L N) g 1) atTop (𝓝 (Z L))) ∧
        Tendsto Z atTop (𝓝 z) := by
  obtain ⟨d,hd,H⟩ := selectedFiniteWindowFirstKineticOrders_physicalPeriodLimits P
  refine ⟨d,hd,?_⟩
  intro i g hg D c S w hVac
  obtain ⟨E,A,B,v,hE,hWindows,hPeriod⟩ := H i g hg
  let q := ((packet7C3Parameters D).sqrtDisc : ℂ)
  let Z (L : S) := -(∑' r, B L r)/q
  refine ⟨Z,-(∑' r,v r)/q,?_,?_⟩
  · filter_upwards [hWindows,hVac] with L hL hV
    have hCut := tendsto_tsum_of_enorm_le_envelope (A L) (B L) E hE.ne
      (hL.1.mono fun _ h r => (h.1 r).2) (fun r => (hL.2 r).1)
    exact (hCut.neg.div_const q).congr' (by
      filter_upwards [hL.1,hV] with N hN hV
      exact (hN.2 hV).symm)
  · exact (tendsto_tsum_of_enorm_le_envelope B v E hE.ne
      (hWindows.mono fun _ h r => (h.2 r).2) hPeriod).neg.div_const q

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
