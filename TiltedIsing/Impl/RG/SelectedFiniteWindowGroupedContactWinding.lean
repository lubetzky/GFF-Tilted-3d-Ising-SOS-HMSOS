-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowRunningContactWinding
import TiltedIsing.Impl.RG.WardOrdinaryContactSummability
import TiltedIsing.Impl.RG.SelectedFiniteWindowStoppedWindingBudget
import TiltedIsing.Impl.Reference.PositionPlaneComparison

/-! # Signed contact differences from pretrim engineering masses -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 WardMerger

/-- Signed torus-to-plane contact comparison in incoming engineering units.
The factor for wrapping the Taylor contact multiplies the stronger plane
mass. The signed pretrim difference can include a change of input words. -/
theorem ordinaryContactSeries_winding_le_of_engineeringMass
    {I : Type*} (f : I → ℕ) (hf : ∀ i, Even (f i)) (hPositive : ∀ i, 0 < f i)
    (colors : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (trim : ∀ i, NativePositionTrim (f i) 0 (dirs i))
    (T R κ κ' ρ : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hκ : 0 < κ) (hκ' : κ < κ') (hρ : 0 < ρ) (ζ : ℂ) (hζ : ζ ≠ 0)
    (U V : ∀ i, VM (f i) 0) :
    let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
    let D := nativeJetFamilyMass f T κ a R R dirs (U-V)
    let P := nativeJetPlaneFamilyMass f κ' a R R dirs V
    let wind := ENNReal.ofReal (Real.exp (-2*(κ'-κ)*Real.sqrt (R*(T/4)))) +
      ENNReal.ofReal (Real.exp (-2*(κ'-κ)*(Real.sqrt (R*T/2)-1)))
    let A l i := nativePositionContactAmplitude (trim i) (nativePositionTrimGeometryT T R hR)
      (colors i) ζ (U i) l
    let B l i := nativePositionContactAmplitude (trim i) nativePositionTrimGeometryP
      (colors i) ζ (V i) l
    nativeJetFamilyMass f T κ a R R dirs U < ⊤ → D < ⊤ → P < ⊤ →
    ∀ l, Summable (fun i => ‖A l i‖) ∧ Summable (fun i => ‖B l i‖) ∧
      ENNReal.ofReal (nativeJetContactWeight 0 ρ (R/2) (nativePositionLocalWordLabels.directions 0 l)) *
        ‖(∑' i, A l i)-(∑' i, B l i)‖ₑ ≤ 192 * (D + 3*(wind*P)) := by
  intro a D P wind A B hU hD hP l
  let weight i := ENNReal.ofReal ((a*Real.sqrt R)^(f i)*R^(ordinaryJetOrder (dirs i)))
  let x i := ∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z) ∂(U i).variation
  let d i := ∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z) ∂(U i-V i).variation
  let y i := ∫⁻ z, referencePlanar_steinerWeight κ' (R • z) ∂(V i).variation
  let t := ENNReal.ofReal (R^2)
  have ht₀ : t ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have htTop : t ≠ ⊤ := ENNReal.ofReal_ne_top
  have hWeight (i : I) : weight i =
      t * ENNReal.ofReal (a^(f i)*(Real.sqrt R)^(f i)*R^(ordinaryJetOrder (dirs i))/R^2) := by
    have ha : 0 ≤ a := mul_nonneg hρ.le (Real.sqrt_nonneg _)
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ R^2)]
    dsimp only [weight]
    rw [mul_pow]
    field_simp
  have hScale (q : I → ℝ≥0∞) : (∑' i, weight i*q i) =
      t * ∑' i, ENNReal.ofReal (a^(f i)*(Real.sqrt R)^(f i)*R^(ordinaryJetOrder (dirs i))/R^2)*q i := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun i => by rw [hWeight, mul_assoc]
  have hxEq : (∑' i, weight i*x i) = t * nativeJetFamilyMass f T κ a R R dirs U := by
    simp only [nativeJetFamilyMass, nativeJetMass, Nat.add_zero]
    exact hScale x
  have hdEq : (∑' i, weight i*d i) = t*D := by
    simp only [D, nativeJetFamilyMass, nativeJetMass, Nat.add_zero, Pi.sub_apply]
    exact hScale d
  have hyEq : (∑' i, weight i*y i) = t*P := by
    simpa only [P, nativeJetPlaneFamilyMass, Nat.add_zero, y] using hScale y
  have hx : (∑' i, weight i*x i) < ⊤ := hxEq ▸ ENNReal.mul_lt_top htTop.lt_top hU
  have hd : (∑' i, weight i*d i) < ⊤ := hdEq ▸ ENNReal.mul_lt_top htTop.lt_top hD
  have hy : (∑' i, weight i*y i) < ⊤ := hyEq ▸ ENNReal.mul_lt_top htTop.lt_top hP
  have hWeightPos (i : I) : weight i ≠ 0 := by
    exact (ENNReal.ofReal_pos.mpr (by dsimp only [weight, a]; positivity [norm_pos_iff.mpr (inv_ne_zero hζ)])).ne'
  have hX (i : I) : x i < ⊤ := ENNReal.lt_top_of_mul_ne_top_right
    ((ENNReal.le_tsum (f := fun i => weight i*x i) i).trans_lt hx).ne (hWeightPos i)
  have hY (i : I) : y i < ⊤ := ENNReal.lt_top_of_mul_ne_top_right
    ((ENNReal.le_tsum (f := fun i => weight i*y i) i).trans_lt hy).ne (hWeightPos i)
  let (i : I) : Nonempty (Fin (f i) ⊕ Fin 0) := ⟨.inl ⟨0, hPositive i⟩⟩
  let (i : I) : IsFiniteMeasure (U i).variation := by
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun z => referenceUV_torusSteinerWeight_one_le (R*T) κ hκ.le
      (R • z)).trans_lt (hX i)
  let (i : I) : IsFiniteMeasure (V i).variation := by
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun z => referencePlanar_steinerWeight_one_le κ'
      (hκ.trans hκ').le (R • z)).trans_lt (hY i)
  have hs := wardOrdinaryContactSeries_summable_of_pretrimMass f hf colors dirs trim T R κ κ' ρ
    hR hκ hκ' hρ ζ hζ U V hx hd hy l
  refine ⟨hs.1.norm, hs.2.1.norm, ?_⟩
  have h := wardOrdinaryContactSeries_windingMass_le_of_summable f hf colors dirs trim T R κ κ' ρ
    hR hκ.le hκ' hρ.le ζ U V hX hY l hs.1 hs.2.1
  refine h.trans_eq ?_
  change 48 * ENNReal.ofReal (4/R^2) * (∑' i, weight i*(d i+3*(wind*y i))) = _
  have hSeries : (∑' i, weight i*(d i+3*(wind*y i))) =
      (∑' i, weight i*d i) + 3*(wind*(∑' i, weight i*y i)) := by
    simp only [mul_add, ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
    congr 1
    exact tsum_congr fun i => by ac_rfl
  rw [hSeries, hdEq, hyEq, show t*D+3*(wind*(t*P)) = t*(D+3*(wind*P)) by rw [mul_add]; ac_rfl]
  have hCancel : ENNReal.ofReal (4/R^2) * t = 4 := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')]
    norm_num
  rw [← mul_assoc, mul_assoc (48 : ℝ≥0∞), hCancel]
  norm_num

/-- The signed pretrim input change, common-input winding, and plane
Taylor wrap together control the running contacts at the evaluation period. -/
theorem p267RunningContactsBoundAt_of_groupedPretrimMass
    (w : Window) (g κ κ' ρ S : ℝ) (hS : 0 < S) (j : ℕ)
    (hκ : 0 < κ) (hκ' : κ < κ') (hρ : 0 < ρ)
    (V : ∀ y : SectorWord 0, VM y.1 0) (U : SelectedPlaneWords)
    (inputError windingError cap : ℝ≥0∞) (hInput : inputError < ⊤) (hWind : windingError < ⊤) :
    let T := packet7InitialRadius w.D/2*S
    let R := ((2 : ℝ)^j)⁻¹
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hS⟩
    letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
    let ζ := 1+zAt w g (j+1)
    let a := ρ*Real.sqrt (‖ζ⁻¹‖/2)
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let dirs (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
    let tor (Y : SelectedPlaneWords) (p : I) :=
      finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D (zAt w g j) j S) Y p.2
    let plane (p : I) :=
      finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio w.D j (zAt w g j)) U p.2
    let m := nativeJetFamilyMass (fun p => (K p).degree) T κ a R R dirs
    let P := nativeJetPlaneFamilyMass (fun p => (K p).degree) κ' a R R dirs plane
    let wind := ENNReal.ofReal (Real.exp (-2*(κ'-κ)*Real.sqrt (R*(T/4)))) +
      ENNReal.ofReal (Real.exp (-2*(κ'-κ)*(Real.sqrt (R*T/2)-1)))
    ζ ≠ 0 → m (tor (finiteWindowOrdinaryAsPlaneWords V)) < ⊤ → P < ⊤ →
    m (tor (finiteWindowOrdinaryAsPlaneWords V) - tor U) ≤ inputError →
    m (tor U - plane) ≤ windingError →
    (Fintype.card (NativePositionLocalLabel 0) : ℝ≥0∞) *
        (192 * (inputError + windingError + 3*(wind*P))) +
      (∑ l, ENNReal.ofReal (nativeJetContactWeight 0 ρ (R/2)
        (nativePositionLocalWordLabels.directions 0 l)) *
          ‖(∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D (zAt w g j) ζ j U l p) -
            finiteWindowKineticContacts (zAt w g (j+1)) 0 l‖ₑ) ≤ cap →
    P267RunningContactsBoundAt w g κ ρ S hS j V cap := by
  classical
  intro T R ζ a I K dirs tor plane m P wind hζ hTor hPlane hMove hWinding hCap
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hS⟩
  let : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) Fact.out⟩
  let actual := tor (finiteWindowOrdinaryAsPlaneWords V)
  have hRaw : m (actual-plane) ≤ inputError+windingError :=
    (nativeJetFamilyMass_sub_le (fun p => (K p).degree) T κ a R R dirs actual (tor U)
      plane).trans (add_le_add hMove hWinding)
  have h := ordinaryContactSeries_winding_le_of_engineeringMass
    (fun p => (K p).degree) (fun p => (K p).degree_even) (fun p => (K p).degree_pos)
    (fun p => (K p).colors) dirs
    (fun p => (K p).trim (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
      (nativePositionSourceDegree_le 0))
    T R κ κ' ρ hR hκ hκ' hρ ζ hζ actual plane hTor
    (hRaw.trans_lt (ENNReal.add_lt_top.mpr ⟨hInput,hWind⟩)) hPlane
  let weight (l : NativePositionLocalLabel 0) :=
    ENNReal.ofReal (nativeJetContactWeight 0 ρ (R/2) (nativePositionLocalWordLabels.directions 0 l))
  let trim (p : I) := (K p).trim (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
    (nativePositionSourceDegree_le 0)
  let A (l : NativePositionLocalLabel 0) (p : I) :=
    nativePositionContactAmplitude (trim p) (nativePositionTrimGeometryT T R hR)
      (K p).colors ζ (actual p) l
  let B := finiteWindowGroupedPlaneOrdinaryContact w.D (zAt w g j) ζ j U
  let err (l : NativePositionLocalLabel 0) := weight l * ‖(∑' p, A l p)-(∑' p, B l p)‖ₑ
  let budget := 192 * (inputError+windingError+3*(wind*P))
  have hLabel (l : NativePositionLocalLabel 0) : err l ≤ budget :=
    (h l).2.2.trans (mul_le_mul' le_rfl (add_le_add hRaw le_rfl))
  have hTotal : (∑ l, err l) ≤ (Fintype.card (NativePositionLocalLabel 0) : ℝ≥0∞) * budget := by
    simpa only [Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_card_nsmul Finset.univ err budget (fun l _ => hLabel l))
  apply p267RunningContactsBoundAt_of_signedWinding_and_planeCap w g κ ρ S hS j V U cap
  · exact fun l => (h l).1
  · exact fun l => (h l).2.1
  let planeContact := ∑ l, weight l * ‖(∑' p, B l p)-finiteWindowKineticContacts (zAt w g (j+1)) 0 l‖ₑ
  change (∑ l, err l) + planeContact ≤ cap
  exact (add_le_add hTotal (le_refl planeContact)).trans hCap

/-- The two Taylor wrap terms have one sum bound over the stopped
prefix, including when the window is evaluated at a larger period. -/
theorem finiteWindow_sum_contactWrap_le (w : Window) (H : ℕ)
    (hH : H ≤ jointStop w) {d S : ℝ} (hd : 0 < d) (hS : w.L ≤ S) :
    let T := packet7InitialRadius w.D / 2 * S
    (∑ j ∈ Finset.range H,
      let R := ((2 : ℝ)^j)⁻¹
      Real.exp (-2*d*Real.sqrt (R*(T/4))) +
        Real.exp (-2*d*(Real.sqrt (R*T/2)-1))) ≤ (1+Real.exp (2*d))/(4*d^2) := by
  intro T
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) (w.pos.trans_le hS)
  have hTerm (j : ℕ) :
      let R := ((2 : ℝ)^j)⁻¹
      Real.exp (-2*d*Real.sqrt (R*(T/4))) +
        Real.exp (-2*d*(Real.sqrt (R*T/2)-1)) ≤
        (1+Real.exp (2*d))*Real.exp (-d*Real.sqrt (R*T)) := by
    intro R
    have hQuarter : Real.sqrt (R*(T/4)) = Real.sqrt (R*T)/2 := by
      rw [show R*(T/4) = R*T/4 by ring, Real.sqrt_div (by positivity : 0 ≤ R*T)]
      norm_num
    have hHalf : Real.sqrt (R*T)/2 ≤ Real.sqrt (R*T/2) := by
      rw [← hQuarter]
      have hRT : 0 ≤ R*T := by positivity
      apply Real.sqrt_le_sqrt
      rw [show R*(T/4) = R*T/4 by ring]
      linarith only [hRT]
    rw [hQuarter, show -2*d*(Real.sqrt (R*T)/2) = -d*Real.sqrt (R*T) by ring,
      add_mul, one_mul, ← Real.exp_add]
    refine add_le_add le_rfl (Real.exp_le_exp.mpr ?_)
    have hMul := mul_le_mul_of_nonneg_left hHalf hd.le
    nlinarith only [hMul]
  calc
    _ ≤ ∑ j ∈ Finset.range H, (1+Real.exp (2*d))*Real.exp (-d*Real.sqrt (((2 : ℝ)^j)⁻¹*T)) :=
      Finset.sum_le_sum fun j _ => hTerm j
    _ = (1+Real.exp (2*d)) * ∑ j ∈ Finset.range H, Real.exp (-d*Real.sqrt (((2 : ℝ)^j)⁻¹*T)) :=
      (Finset.mul_sum ..).symm
    _ ≤ (1+Real.exp (2*d)) * (1/(4*d^2)) :=
      mul_le_mul_of_nonneg_left (finiteWindow_sum_windingFactor_le w H hH hd hS) (by positivity)
    _ = _ := by ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
