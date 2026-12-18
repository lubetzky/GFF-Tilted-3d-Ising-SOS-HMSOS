-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySmallWordEnvelope
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedPeriod
import TiltedIsing.Impl.Reference.PositionKineticContactDifference
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedEnvelope
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryRatioCompact
import all TiltedIsing.Impl.Reference.SelectedUVStart
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Summing the compensated kinetic tuple envelope over connected orders -/

public section

open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- A small total compensated word price gives a summable envelope
across both word tuples and all positive logarithmic arities. -/
theorem auxiliaryCompensatedTuples_geometricEnvelope
    (M : AuxiliaryCompensatedWord → ℝ≥0∞) (D B : ℝ≥0∞)
    (hD : D ≠ ⊤) (hM : (∑' q, M q) ≠ ⊤)
    (hSmall : B * (∑' q, M q) ≤ 2⁻¹) :
    let E (r : ℕ) (p : Fin (r+1) → AuxiliaryCompensatedWord) :=
      D * B^r * ∏ k, M (p k)
    (∀ r, (∑' p, E r p) ≤ D * (∑' q, M q) * (2⁻¹ : ℝ≥0∞)^r) ∧
      (∑' r : ℕ, ∑' p, E r p) < ⊤ := by
  intro E
  let m := ∑' q, M q
  have h (r : ℕ) : (∑' p, E r p) ≤ D*m*(2⁻¹ : ℝ≥0∞)^r := by
    change (∑' p : Fin (r+1) → AuxiliaryCompensatedWord,
      D * B^r * ∏ k, M (p k)) ≤ _
    rw [ENNReal.tsum_mul_left, tsum_pi_product (fun _ : Fin (r+1) => M),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ' m]
    calc
      _ = D*m*(B*m)^r := by rw [mul_pow]; ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl (pow_le_pow_left' hSmall _)
  refine ⟨h,(ENNReal.tsum_le_tsum h).trans_lt ?_⟩
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hD.lt_top hM.lt_top) (by norm_num)

/-- All first kinetic orders of the selected finite window have a common
summable envelope on one small coupling disc. The ordinary and kinetic
subtraction words use one total mass before the connected arity is summed. -/
theorem selectedFiniteWindowFirstKineticOrders_commonEnvelope
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∃ price : ∀ r : ℕ, (Fin (r+1) → AuxiliaryCompensatedWord) → ℝ≥0∞,
        let E r := ∑' p, price r p
        (∑' r, E r) < ⊤ ∧ ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          let w : Window := ⟨D,L,hL,N⟩
          let z := zAt w g 0
          ‖z‖ ≤ 1/8 ∧
          (∀ (V : {V : ℝ // 0 < V}), 1 ≤ V.val → 2*Real.pi/c ≤ V.val →
            ∀ r,
              let row (p : Fin (r+1) → AuxiliaryCompensatedWord) :=
                selectedAuxiliaryBareWordKineticRead D V z (fun k => auxiliaryCompensatedColors (p k))
                  (fun k => auxiliaryCompensatedMeasure w g (c/2*V.val) z (p k))
              HasSum row (finiteWindowFirstKineticOrder w g V.val r) ∧
                (∀ p, ‖row p‖ₑ ≤ price r p) ∧ ‖finiteWindowFirstKineticOrder w g V.val r‖ₑ ≤ E r) ∧
          ∀ r, ∃ v : ℂ, Tendsto (fun V : ℝ => finiteWindowFirstKineticOrder w g V r)
            atTop (𝓝 v) := by
  classical
  rcases isEmpty_or_nonempty (W.weights × DressedSourceParameter s.val b) with hI | hI
  · exact ⟨1,one_pos,fun i => (hI.false i).elim⟩
  let i₀ := hI.some
  have hs2 : 0 < s.val^2 := pow_pos s.property 2
  let K := Icc (s.val/(4*(1+b*s.val))) (1/2)
  have hK : IsCompact K := isCompact_Icc
  have hpos : K ⊆ Ioi 0 := fun _ hx => lt_of_lt_of_le
    (div_pos s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))) hx.1
  obtain ⟨A,B,hA,hB,H⟩ := TwoRun.selectedAuxiliaryBareKineticTuple_enorm_le_atRatio P
  obtain ⟨δ,C,hδ,hC,hBare⟩ := finiteWindow_auxiliaryPositiveWord_smallEnvelope_on_compact K hK hpos A
    (zero_lt_one.trans_le hA)
  obtain ⟨γ,hγ,hRatio⟩ := finiteWindow_zAt_zero_iteratedRatio_on_compact K hK hpos
  obtain ⟨d₀,C₀,hd₀,hC₀,hNative⟩ := selectedNativeUV_kinetic_le P
  obtain ⟨Ck,hCk,hComp⟩ := nativeCenteredC3KineticCoefficient_auxiliaryPolynomialMass
    (packet7C3Parameters (packet7C3SelectedChart P i₀))
  let η := min (1/8) (1/(16*B*A^2*Ck))
  have hη : 0 < η := lt_min (by norm_num) (by positivity [zero_lt_one.trans_le hA])
  let d := min (δ*s.val^2) (min (γ*s.val^2)
    (min d₀ (min (s.val^2/(4*B*C)) (η/(2*C₀)))))
  have hd : 0 < d := lt_min (mul_pos hδ hs2) (lt_min (mul_pos hγ hs2)
    (lt_min hd₀ (lt_min (div_pos hs2 (by positivity)) (div_pos hη (by positivity)))))
  refine ⟨d,hd,?_⟩
  intro i g hg D c
  have hW : c/2 ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  let y := ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖
  have hy : y ≤ |g| / s.val^2 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using norm_selected_div_discriminant_le P i (g : ℂ)
  have hD0 : |g| < d₀ := (hg.trans_le (min_le_right _ _)).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hyδ : y < δ := hy.trans_lt ((div_lt_iff₀ hs2).mpr
    (hg.trans_le (min_le_left _ _)))
  have hyγ : y < γ := hy.trans_lt ((div_lt_iff₀ hs2).mpr
    (hg.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  have hySmall : y ≤ 1/(4*B*C) := by
    have h := hg.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
    exact hy.trans ((div_le_iff₀ hs2).2 (by
      convert h.le using 1 <;> ring))
  have hgSmall : |g| ≤ η/(2*C₀) :=
    (hg.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))).le
  have hNativeSmall : ‖nativeStepRatio D (g : ℂ) 0‖ ≤ η/2 := by
    have hgC : ‖(g : ℂ)‖ < d₀ := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hD0
    refine (hNative i (g : ℂ) hgC).1.trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ C₀ * (η/(2*C₀)) := mul_le_mul_of_nonneg_left hgSmall hC₀.le
      _ = _ := by field_simp
  obtain ⟨E₀,hTotal,hPrice⟩ := hBare D hW g hyδ
  let M : AuxiliaryCompensatedWord → ℝ≥0∞
    | .inl q => E₀ q.1 q.2.1
    | .inr _ => ENNReal.ofReal (2*A^2*Ck*η)
  have hM : (∑' q, M q) ≤ ENNReal.ofReal (C*y+4*A^2*Ck*η) := by
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable,
      ENNReal.ofReal_add (by unfold y; positivity) (by positivity)]
    apply add_le_add
    · refine le_trans ?_ hTotal
      rw [ENNReal.tsum_sigma']
      refine ENNReal.tsum_le_tsum fun k => ?_
      rw [ENNReal.tsum_prod']
      simp only [M,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fun,
        Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
      norm_num only [Nat.reduceMul,Nat.cast_ofNat]
      rw [pow_mul,show (4 : ℝ≥0∞)^2 = 16 by norm_num,ENNReal.tsum_mul_left]
    · simp only [M,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_units_int,two_nsmul]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
  have hSmall : ENNReal.ofReal B * (∑' q, M q) ≤ 2⁻¹ := by
    refine (mul_le_mul' le_rfl hM).trans ?_
    rw [← ENNReal.ofReal_mul hB.le,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_inv_of_pos (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have h₁ : B*(C*y) ≤ 1/4 := by
      have h := (le_div_iff₀ (by positivity : 0 < 4*B*C)).mp hySmall
      linarith only [h]
    have h₂ : B*(4*A^2*Ck*η) ≤ 1/4 := by
      have h := (le_div_iff₀ (by positivity : 0 < 16*B*A^2*Ck)).mp
        (show η ≤ 1/(16*B*A^2*Ck) from min_le_right _ _)
      linarith only [h]
    linarith only [h₁,h₂]
  let price (r : ℕ) (p : Fin (r+1) → AuxiliaryCompensatedWord) :=
    ENNReal.ofReal (packet7C3Parameters D).sqrtDisc * (ENNReal.ofReal B)^r * ∏ k, M (p k)
  let E (r : ℕ) := ∑' p, price r p
  have hMfin : (∑' q, M q) ≠ ⊤ := (hM.trans_lt ENNReal.ofReal_lt_top).ne
  have hE : (∑' r, E r) < ⊤ := (auxiliaryCompensatedTuples_geometricEnvelope M
    (ENNReal.ofReal (packet7C3Parameters D).sqrtDisc) (ENNReal.ofReal B)
    ENNReal.ofReal_ne_top hMfin hSmall).2
  refine ⟨price,hE,?_⟩
  filter_upwards [hPrice,hRatio D hW g hyγ (η/2) (half_pos hη),eventually_ge_atTop (1 : ℝ)]
    with L hPriceL hRatioL hLarge
  intro hL
  filter_upwards [hPriceL hL,hRatioL hL] with N hPriceN hRatioN
  let w : Window := ⟨D,L,hL,N⟩
  let z := zAt w g 0
  have hz : ‖z‖ ≤ η := by
    have h := norm_add_le (z-nativeStepRatio D (g : ℂ) 0) (nativeStepRatio D (g : ℂ) 0)
    rw [sub_add_cancel] at h
    exact h.trans ((add_le_add hRatioN.le hNativeSmall).trans_eq (by ring))
  have hzHalf : ‖z‖ ≤ 1/2 := hz.trans ((min_le_left _ _).trans (by norm_num))
  have hzInv : ‖(1+z)⁻¹‖ ≤ 2 := (norm_inv_one_add_le z hzHalf).trans (by linarith)
  let row (V : {V : ℝ // 0 < V}) (r : ℕ) (p : Fin (r+1) → AuxiliaryCompensatedWord) :=
    selectedAuxiliaryBareWordKineticRead D V z (fun k => auxiliaryCompensatedColors (p k))
      (fun k => auxiliaryCompensatedMeasure w g (c/2*V.val) z (p k))
  have hRows (V : {V : ℝ // 0 < V}) (hV : 1 ≤ V.val) (hSize : 2*Real.pi/c ≤ V.val) (r : ℕ) :
      HasSum (row V r) (finiteWindowFirstKineticOrder w g V.val r) ∧
        (∀ p, ‖row V r p‖ₑ ≤ price r p) := by
    let T := c/2*V.val
    let U := auxiliaryCompensatedMeasure w g T z
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) V.property⟩
    have hWord (q : AuxiliaryCompensatedWord) :
        ENNReal.ofReal (A^(auxiliaryCompensatedDegree q)) *
          (∫⁻ y, referenceUV_torusSteinerWeight T 0 y ∂(U q).variation) ≤ M q := by
      cases q with
      | inl q => exact hPriceN T z hzInv q
      | inr v =>
        change ENNReal.ofReal (A^2) *
          (∫⁻ y : Pos 2 0, referenceUV_torusSteinerWeight T 0 y ∂(U (.inr v)).variation) ≤ _
        have h := hComp (packet7C3Parameters D) rfl (c/2) T
          (packet7InitialRadius_half_pos D) z v
        refine (mul_le_mul' le_rfl h).trans ?_
        rw [← ofReal_norm,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ A^2 * (2 * (Ck*η)) := mul_le_mul_of_nonneg_left
            (mul_le_mul hzInv (mul_le_mul_of_nonneg_left hz hCk.le)
              (by positivity) (by positivity)) (sq_nonneg _)
          _ = 2*A^2*Ck*η := by ring
    have hMass (q : AuxiliaryCompensatedWord) :
        (∫⁻ y, referenceUV_torusSteinerWeight T 0 y ∂(U q).variation) ≤ M q := by
      have h : 1 ≤ ENNReal.ofReal (A^(auxiliaryCompensatedDegree q)) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hA)
      exact (le_mul_of_one_le_left' h).trans (hWord q)
    have hUniv (q : AuxiliaryCompensatedWord) : (U q).variation univ ≤ M q := by
      let : Nonempty (Slots (auxiliaryCompensatedDegree q) 0) := by
        cases q <;> exact ⟨.inl ⟨0,by simp [auxiliaryCompensatedDegree]⟩⟩
      rw [← lintegral_one]
      exact (lintegral_mono fun y => referenceUV_torusSteinerWeight_one_le T 0 le_rfl y).trans (hMass q)
    have hTotalMass := (ENNReal.tsum_le_tsum hUniv).trans_lt hMfin.lt_top
    refine ⟨finiteWindowFirstKineticOrder_hasSum_compensatedWords w hLarge g V r hTotalMass,?_⟩
    intro p
    letI : ∀ k, IsFiniteMeasure (U (p k)).variation := fun k => ⟨(hUniv (p k)).trans_lt
      ((ENNReal.le_tsum (f := M) (p k)).trans_lt hMfin.lt_top)⟩
    have hFin k := (hMass (p k)).trans_lt ((ENNReal.le_tsum (f := M) (p k)).trans_lt hMfin.lt_top)
    change ‖row V r p‖ₑ ≤ price r p
    unfold price
    rw [← ENNReal.ofReal_pow hB.le]
    exact (H i z V.val V.property hzHalf hV hSize (fun k => auxiliaryCompensatedDegree_even (p k))
      (fun k => auxiliaryCompensatedColors (p k)) (fun k => U (p k)) hFin).trans
        (mul_le_mul' le_rfl (Finset.prod_le_prod' fun k _ => hWord (p k)))
  refine ⟨hz.trans (min_le_left _ _), ?_, ?_⟩
  · intro V hV hSize r
    obtain ⟨hSum,hBound⟩ := hRows V hV hSize r
    refine ⟨hSum,hBound,?_⟩
    rw [← hSum.tsum_eq]
    exact enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum hBound)
  · intro r
    have hz' : ‖z‖ < 1/4 := hz.trans_lt ((min_le_left _ _).trans_lt (by norm_num))
    choose v hLim using fun p => selectedAuxiliaryCompensatedWindowTuple_period_tendsto
      P i hLarge N g r p hz'
    let l : Filter {V : ℝ // 0 < V} := comap Subtype.val atTop
    have hTail : ∀ᶠ V in l, 1 ≤ V.val ∧ 2*Real.pi/c ≤ V.val :=
      tendsto_comap.eventually ((eventually_ge_atTop (1 : ℝ)).and (eventually_ge_atTop (2*Real.pi/c)))
    have hBound : ∀ᶠ V in l, ∀ p, ‖row V r p‖ₑ ≤ price r p :=
      hTail.mono fun V h => (hRows V h.1 h.2 r).2
    have hPriceFin : (∑' p, price r p) ≠ ⊤ :=
      ((ENNReal.le_tsum (f := E) r).trans_lt hE).ne
    refine ⟨∑' p, v p,?_⟩
    have h := tendsto_tsum_of_enorm_le_envelope (row · r) v (price r) hPriceFin hBound hLim
    have h' : Tendsto (fun V : {V : ℝ // 0 < V} => finiteWindowFirstKineticOrder w g V.val r)
        l (𝓝 (∑' p, v p)) :=
      h.congr' (hTail.mono fun V hV => (hRows V hV.1 hV.2 r).1.tsum_eq)
    have hMap : map (Subtype.val : {V : ℝ // 0 < V} → ℝ) l = atTop := by
      rw [Filter.map_comap_of_mem]
      exact (eventually_gt_atTop (0 : ℝ)).mono fun L hL => ⟨⟨L,hL⟩,rfl⟩
    change map (fun V : ℝ => finiteWindowFirstKineticOrder w g V r) atTop ≤ _
    rw [← hMap,Filter.map_map]
    exact h'

/-- On the selected disc the actual first ratio is the sum of the
auxiliary-period limits of its connected kinetic orders when the
vacuum logarithm is absolutely summable. -/
theorem selectedFiniteWindow_zAt_one_eq_of_auxiliaryVacuumLog
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Q := packet7C3Parameters D
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨D,L,hL,N⟩
        let z := zAt w g 0
        ∃ v : ℕ → ℂ, (∀ r, Tendsto (fun B => finiteWindowFirstKineticOrder w g B r)
          atTop (𝓝 (v r))) ∧
          ((∀ᶠ B : ℝ in atTop, Summable (fun r => ‖scalarPart
            (stepLogCoefficient (Q.shellCovariance c B 0 z)
              (substitute (gmt20NativeShellInput Q c B z (ordinary w g 0 B))) r)‖)) →
            zAt w g 1 = -(∑' r, v r) / (Q.sqrtDisc : ℂ)) := by
  classical
  obtain ⟨d,hd,H⟩ := selectedFiniteWindowFirstKineticOrders_commonEnvelope P
  refine ⟨d,hd,?_⟩
  intro i g hg D c Q
  obtain ⟨price,hE,hOrders⟩ := H i g hg
  let E r := ∑' p, price r p
  filter_upwards [hOrders] with L hL
  intro hLp
  filter_upwards [hL hLp] with N hN
  intro w z
  obtain ⟨_,hBounds,hLimits⟩ := hN
  choose v hv using hLimits
  refine ⟨v,hv,fun hVac => ?_⟩
  have hBound : ∀ᶠ B : ℝ in atTop, ∀ r, ‖finiteWindowFirstKineticOrder w g B r‖ₑ ≤ E r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),eventually_ge_atTop (2*Real.pi/c)] with B hB hSize
    exact fun r => (hBounds ⟨B,zero_lt_one.trans_le hB⟩ hB hSize r).2.2
  exact finiteWindow_zAt_one_eq_of_kineticOrderLimits w g v E hE.ne hVac hBound hv

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
