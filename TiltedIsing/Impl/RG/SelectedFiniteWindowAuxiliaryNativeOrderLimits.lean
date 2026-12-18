-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryNativeTupleLimit
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryNativeTupleReindex
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryNativeVariationTransfer
import all TiltedIsing.Impl.Reference.PositionOrdinarySeedIdentification
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum
import TiltedIsing.Impl.Reference.PositionOrdinaryZeroSeed
import TiltedIsing.Impl.Reference.SelectedOrdinaryPlaneInput
import TiltedIsing.Impl.Reference.SelectedCenteredZeroEnvelope
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkDegreeSum

/-! # Native first kinetic orders at the common auxiliary tuple limits -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- On a selected disc, the native first kinetic order converges to the
sum of the auxiliary tuple limits at the native incoming ratio. Each
tuple retains its signed auxiliary-period limit on the original window. -/
theorem selectedNativeFirstKineticOrders_tendsto_auxiliaryTupleSums
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let S := {L : ℝ // max 1 (c/2)⁻¹ ≤ L}
      let l := (atTop : Filter S).curry (atTop : Filter ℕ)
      let w (x : S × ℕ) : Window :=
        ⟨D,x.1.val,zero_lt_one.trans_le ((le_max_left _ _).trans x.1.property),x.2⟩
      let Z (x : S × ℕ) := zAt (w x) g 0
      let z := nativeStepRatio D (g : ℂ) 0
      let Side := {L : ℝ // 0 < L}
      let m : Filter Side := comap Subtype.val atTop
      Tendsto Z l (𝓝 z) →
      ∀ r : ℕ, ∃ v : (Fin (r+1) → AuxiliaryCompensatedWord) → ℂ,
        (∀ p, ∃ A : S × ℕ → ℂ,
          (∀ᶠ x in l, Tendsto (fun L : Side =>
            selectedAuxiliaryBareWordKineticRead D L (Z x) (fun k => auxiliaryCompensatedColors (p k))
              (fun k => auxiliaryCompensatedMeasure (w x) g (c/2*L.val) (Z x) (p k))) m
            (𝓝 (A x))) ∧ Tendsto A l (𝓝 (v p))) ∧
        Tendsto (fun L : ℝ =>
          nativeKineticTestTwo c L (nativeCenteredLogCoefficient D (g : ℂ) 1 L 0 0 0 (r+1)))
          atTop (𝓝 (∑' p, v p)) := by
  classical
  obtain ⟨R,B,hR,hB,HBound⟩ := TwoRun.selectedAuxiliaryBareKineticTuple_enorm_le_atRatio P
  obtain ⟨κ,hκ,HSeed⟩ := selectedCenteredZeroInput_weightedMeasureLimit_withCutoffLimits P
  obtain ⟨d,C,hd,hC,HInput⟩ := HSeed R hR
  obtain ⟨dz,Cz,hdz,hCz,HZ⟩ := selectedNativeUV_kinetic_le P
  let d₀ := min (min d dz) (1/(4*Cz))
  have hd₀ : 0 < d₀ := lt_min (lt_min hd hdz) (by positivity)
  refine ⟨d₀,hd₀,?_⟩
  intro i g hg D c S l w Z z Side m hZ r
  have hgC : ‖(g : ℂ)‖ < d₀ := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hg
  have hgD := hgC.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hgZ := hgC.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hz : ‖z‖ < 1/4 := by
    refine (HZ i g hgZ).1.trans_lt ?_
    have hh := (lt_div_iff₀ (by positivity : 0 < 4*Cz)).mp
      (hgC.trans_le (min_le_right _ _))
    linarith only [hh]
  obtain ⟨U,V,⟨_,Vorders,hV,hOrder⟩,hFin,_,hTV,hRead,hMass⟩ := HInput i g hgD
  let t := c/2
  let Q := packet7C3Parameters D
  let a : ℂ := (Real.sqrt (t^3*Q.sqrtDisc) : ℂ)⁻¹
  let G (L : Side) := nativeCenteredZeroMeasure z ((g : ℂ)/(Q.discriminant : ℂ)) Vorders
    (nativeCenteredC3KineticCoefficient Q t (t*L.val) 0 z a)
  let e := auxiliaryCompensatedWordNativeEquiv
  let f := nativeCenteredZeroDegree
  let M (L : Side) {d : ℕ} (X : VM d 0) :=
    letI : Fact (0 < t*L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
    ∫⁻ y, referenceUV_torusSteinerWeight (t*L.val) 0 y ∂X.variation
  let wgt (l : NativeCenteredZeroIndex) := ENNReal.ofReal (R^f l)
  let price (l : NativeCenteredZeroIndex) := ENNReal.ofReal (C*‖(g : ℂ)‖) *
    match l with
    | .inl p => (8 : ℝ≥0∞)⁻¹ ^ p.1.val * (2 : ℝ≥0∞)⁻¹ ^ p.2.1
    | .inr _ => 1
  have hPrice : (∑' l, price l) < ⊤ :=
    (nativeCenteredZeroEnvelope_tsum_le (C*‖(g : ℂ)‖)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num))
  have hPrice₀ (l : NativeCenteredZeroIndex) : price l < ⊤ := (ENNReal.le_tsum l).trans_lt hPrice
  have hwgt (l : NativeCenteredZeroIndex) : 1 ≤ wgt l := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hR)
  have hp (l : NativeCenteredZeroIndex) : 0 < f l := by
    cases l with
    | inl p => exact zero_lt_two.trans_le p.1.property.1
    | inr _ => exact zero_lt_two
  have hf (l : NativeCenteredZeroIndex) : Even (f l) := by
    cases l with
    | inl p => exact p.1.property.2
    | inr _ => exact even_two
  let hSlots (l : NativeCenteredZeroIndex) : Nonempty (Fin (f l) ⊕ Fin 0) := ⟨.inl ⟨0,hp l⟩⟩
  have ht : 0 < t := packet7InitialRadius_half_pos D
  have hval : Tendsto (Subtype.val : Side → ℝ) m atTop := tendsto_comap
  have hSide : ∀ᶠ L : Side in m, 1 ≤ t*L.val :=
    ((tendsto_const_mul_atTop_of_pos ht).2 hval).eventually_ge_atTop 1
  have hPlane (l : NativeCenteredZeroIndex) :
      (∫⁻ y, referencePlanar_steinerWeight κ y ∂(V l).variation) ≤ price l := by
    let : Nonempty (Fin (f l) ⊕ Fin 0) := hSlots l
    refine (le_mul_of_one_le_left' (hwgt l)).trans ?_
    exact receivingPlane_steinerMass_le_of_tendsto ht hκ.le (fun L => U L l) (V l)
      (hTV l) (wgt l) (price l) ENNReal.ofReal_ne_top (fun L hL => hMass L hL l)
  have hPlaneM (L : Side) (l : NativeCenteredZeroIndex) : M L (V l) ≤ price l := by
    let : Nonempty (Fin (f l) ⊕ Fin 0) := hSlots l
    let : Fact (0 < t*L.val) := ⟨mul_pos ht L.property⟩
    exact ((lintegral_mono (referencePlanar_torusSteinerWeight_le_planar _ 0 le_rfl)).trans
      (lintegral_mono (referencePlanar_steinerWeight_mono_parameter κ 0 hκ.le))).trans (hPlane l)
  have hErr (l : NativeCenteredZeroIndex) :
      Tendsto (fun L : Side => M L (U L.val l - V l)) m (𝓝 0) := by
    let : Nonempty (Fin (f l) ⊕ Fin 0) := hSlots l
    have hStrong (L : ℝ) (hL : 1 ≤ t*L) :
        letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hL⟩
        (∫⁻ y, referenceUV_torusSteinerWeight (t*L) κ y ∂(U L l - V l).variation) ≤
          price l + price l := by
      let : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hL⟩
      exact ((lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans_eq
        (lintegral_add_measure _ _ _)).trans (add_le_add
          ((le_mul_of_one_le_left' (hwgt l)).trans (hMass L hL l))
          ((lintegral_mono (referencePlanar_torusSteinerWeight_le_planar _ κ hκ.le)).trans (hPlane l)))
    have h := steinerVariation_half_tendsto ht hκ (fun L => U L l) (V l) (hTV l)
      (price l + price l) (ENNReal.add_ne_top.mpr ⟨(hPrice₀ l).ne,(hPrice₀ l).ne⟩) hStrong
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h.comp hval)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hSide] with L hL
    have : Fact (0 < t*L.val) := ⟨mul_pos ht L.property⟩
    simp only [Function.comp_apply, dite_eq_left hL]
    apply lintegral_mono
    intro y
    exact referenceTorus_torusSteinerWeight_mono _ (show 0 ≤ κ/2 by positivity) y
  have hDom (L : Side) (hL : 1 ≤ t*L.val) (l : NativeCenteredZeroIndex) :
      wgt l * M L (U L.val l) ≤ price l := by
    let : Nonempty (Fin (f l) ⊕ Fin 0) := hSlots l
    let : Fact (0 < t*L.val) := ⟨mul_pos ht L.property⟩
    exact (mul_le_mul' le_rfl (lintegral_mono fun y =>
      referenceTorus_torusSteinerWeight_mono _ hκ.le y)).trans (hMass L.val hL l)
  choose A v hAux hCut hG using fun p : Fin (r+1) → AuxiliaryCompensatedWord =>
    selectedAuxiliaryCompensatedWindow_periodFirst_eq_nativeInputLimit_of_seedCutoffLimits
      P i g z hz r p Vorders _ hOrder hZ
  let row (L : Side) (p : Fin (r+1) → AuxiliaryCompensatedWord) :=
    selectedAuxiliaryBareWordKineticRead D L z (fun k => auxiliaryCompensatedColors (p k))
      (fun k => cast (congrArg (fun n => VM n 0)
        (nativeCenteredZeroDegree_auxiliaryCompensatedWordNativeEquiv (p k))) (U L.val (e (p k))))
  have hRow (p : Fin (r+1) → AuxiliaryCompensatedWord) : Tendsto (fun L => row L p) m (𝓝 (v p)) := by
    let q k := e (p k)
    have hComp := selectedNativeKineticTuple_sub_tendsto_of_commonPlaneVariation
      P i g z (hz.le.trans (by norm_num)) Vorders U r q (∑' l, price l) hPrice
      (Eventually.of_forall fun L k => by rw [← hV]; exact (hPlaneM L (q k)).trans (ENNReal.le_tsum _))
      (fun k => by rw [← hV]; exact hErr (q k))
    have hLim := (hG p).congr (fun L =>
      selectedAuxiliaryBareWordKineticRead_eq_nativeReindexed D L z (G L) r p)
    have hBoth := hComp.add hLim
    simp only [zero_add] at hBoth
    refine hBoth.congr fun L => ?_
    rw [sub_add_cancel]
    exact (selectedAuxiliaryBareWordKineticRead_eq_nativeReindexed D L z (U L.val) r p).symm
  let E (p : Fin (r+1) → AuxiliaryCompensatedWord) :=
    ENNReal.ofReal Q.sqrtDisc * ENNReal.ofReal (B^r) * ∏ k, price (e (p k))
  have hE : (∑' p, E p) ≠ ⊤ := by
    dsimp only [E]
    rw [ENNReal.tsum_mul_left, tsum_pi_product (fun _ : Fin (r+1) => fun p => price (e p)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, e.tsum_eq]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.pow_ne_top hPrice.ne)
  have hBound : ∀ᶠ L : Side in m, ∀ p, ‖row L p‖ₑ ≤ E p := by
    filter_upwards [hSide,hval.eventually (eventually_ge_atTop (1 : ℝ)),
      hval.eventually (eventually_ge_atTop (2*Real.pi/c))] with L hL hOne hSize p
    let q k := e (p k)
    let : Fact (0 < t*L.val) := ⟨mul_pos ht L.property⟩
    letI (k : Fin (r+1)) : IsFiniteMeasure (U L.val (q k)).variation := hFin _ _
    rw [show row L p = _ from selectedAuxiliaryBareWordKineticRead_eq_nativeReindexed D L z (U L.val) r p]
    refine (HBound i z L.val L.property (hz.le.trans (by norm_num)) hOne hSize
      (fun k => hf (q k)) (fun k => nativeCenteredZeroColors (q k)) (fun k => U L.val (q k))
      (fun k => ((le_mul_of_one_le_left' (hwgt (q k))).trans (hDom L hL (q k))).trans_lt
        (hPrice₀ (q k)))).trans ?_
    exact mul_le_mul' le_rfl (Finset.prod_le_prod' fun k _ => hDom L hL (q k))
  have hsum := tendsto_tsum_of_enorm_le_envelope row v E hE hBound hRow
  have hReadLim : Tendsto (fun L : Side => nativeKineticTestTwo c L.val
      (nativeCenteredLogCoefficient D (g : ℂ) 1 L.val 0 0 0 (r+1))) m (𝓝 (∑' p, v p)) := by
    refine hsum.congr' ?_
    filter_upwards [hSide,hval.eventually (eventually_nativeKineticModes D)] with L hL hModes
    letI (l : NativeCenteredZeroIndex) : IsFiniteMeasure (U L.val l).variation := hFin _ _
    have h := hRead L.val L.property hL
    exact (selectedAuxiliaryKineticOrder_hasSum_of_reindexedNativeCoordinates
      D g L.val L.property (U L.val) hModes r h.2.1 h.2.2).tsum_eq
  refine ⟨v,fun p => ⟨A p,hAux p,hCut p⟩,?_⟩
  have hMap : map (Subtype.val : Side → ℝ) m = atTop := by
    rw [Filter.map_comap_of_mem]
    exact (eventually_gt_atTop (0 : ℝ)).mono fun L hL => ⟨⟨L,hL⟩,rfl⟩
  change map (fun L : ℝ => nativeKineticTestTwo c L
    (nativeCenteredLogCoefficient D (g : ℂ) 1 L 0 0 0 (r+1))) atTop ≤ _
  rw [← hMap,Filter.map_map]
  exact hReadLim

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
