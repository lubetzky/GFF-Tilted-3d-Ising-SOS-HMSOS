-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedJointSuccessor
import all TiltedIsing.Impl.RG.SelectedFiniteWindowIncomingWordPassages
import all TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSuccessorOnIncoming
import all TiltedIsing.Impl.RG.UVPositiveFieldCoefficientLimit

/-! # Propagation of the common priced word table -/

public section

open Filter MeasureTheory Set TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open Packet7R1 GMT20Parameters TwoBlock
open scoped ENNReal NNReal Topology SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open MarkedSuccessor

private theorem markedOccurrenceSuccessorGuards_of_pricedCutoffs
    (D : AdaptedInfraredCutoffData) (g κ' : ℝ) (j cap : ℕ)
    (a : Fin 3 → Bool → ℂ) (U : Window → SelectedPlaneWords)
    (M : PlaneInputIndex → ℝ≥0∞) (hκ' : 0 ≤ κ') (hM : ∀ p, M p < ⊤)
    (Z : ℕ → ℝ → ℂ)
    (hNative : ∀ k, ‖nativeStepRatio D (g : ℂ) k‖ ≤ 1/201)
    (hPeriod : ∀ k, Tendsto (Z k) atTop (𝓝 (nativeStepRatio D (g : ℂ) k)))
    (hCut : ∀ k, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      Tendsto (fun N => zAt ⟨D,L,hL,N⟩ g k) atTop (𝓝 (Z k L)))
    (hIncoming : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
      let R := ((2 : ℝ)^j)⁻¹
      let T := packet7InitialRadius D/2*L
      letI : Fact (0 < R*T) := ⟨mul_pos (stagedScale_pos j)
        (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
      let w : Window := ⟨D,L,hL,N⟩
      (∀ p : PlaneInputIndex, Even p.1 ∧ 0 < p.1 ∧ p.2.1 ≤ cap →
        torusReceivingWordMass T κ' j (U w) p ≤ M p) ∧
      P267FlatPreparedJetsUpTo w g j cap (U w) a)
    (hRead : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨D,L,hL,N⟩
        let c := packet7InitialRadius D
        let Q := packet7C3Parameters D
        let z := zAt w g j
        (∀ J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ),
          logNormalized (packet9PilotAmplitudeHistory w g J 0 (j+1)) = ordinary w g (j+1) L) ∧
        (∀ {m : ℕ} (F : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
          ScalarHistoryRegularity w g (packet9BareProfileFourier F
            (packet9InitialDensity D g)) (jointStop w)) ∧
        Summable (fun n => ‖scalarPart (stepLogCoefficient (Q.shellCovariance c L j z)
          (substitute (gmt20NativeShellInput Q c L z (logNormalized (packet9PilotAmplitudeHistory w g
            (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))) n)‖)) :
    ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
      Packet9MarkedOccurrenceSuccessorGuards ⟨D,L,hL,N⟩ g j cap a (U ⟨D,L,hL,N⟩) := by
  let R := ((2 : ℝ)^j)⁻¹
  let T (L : ℝ) := packet7InitialRadius D/2*L
  have hRatio := cutoff_guards_of_ratioPassages D g j Z hNative hPeriod hCut
  filter_upwards [hRead,hRatio,hIncoming,packet8_fixedShell_eventually_lt_jointStop D (j+1)] with L hR hRatio hW hStop hL
  have hModes := (tendsto_natCast_atTop_atTop (R := ℤ)).eventually (eventually_initialRadius_le_uvRadius D)
  filter_upwards [hW hL,hR hL,(hRatio hL).2.2.2.2,hModes] with N hU hR hN hMode
  have hIR : irModes (packet7InitialRadius D) L ⊆ irModes (gmt20NativeUVRadius N) L := by
    intro n hn
    by_contra hm
    exact (not_lt_of_ge (hMode.trans
      (le_planeNorm_of_not_mem_irModes ((packet7InitialRadius_pos D).trans_le hMode) hL hm))) (Finset.mem_filter.mp hn).2
  let w : Window := ⟨D,L,hL,N⟩
  have hReg (n : ℕ) (F : 𝓢(ReferenceSamplingPlane, ℂ)) (col : Fin n → Fin 3) :
      ScalarHistoryRegularity w g (packet9BareProfileFourier
        (fun i χ => a (col i) χ • ((L : ℂ) • F)) (packet9InitialDensity D g)) (jointStop w) :=
    hR.2.1 (fun i χ => a (col i) χ • ((L : ℂ) • F))
  refine ⟨hStop hL N,hN.2,hIR,?_,hU.2,hR.1,hReg,hR.2.2⟩
  let : Fact (0 < R*T L) := ⟨mul_pos (stagedScale_pos j)
    (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
  intro f n β col hf hf₀ hn
  exact wordFinite_of_torusMass (T L) R κ' hκ' hf₀ _
    ((hU.1 ⟨f,n,β,col⟩ ⟨hf,hf₀,hn⟩).trans_lt (hM _))

private noncomputable def incomingWordPassages_of_markedCutoffs
    (D : AdaptedInfraredCutoffData) (g κ κ' ρ B : ℝ) (j cap : ℕ) (a : Fin 3 → Bool → ℂ)
    (hCap : 2 ≤ cap) (U : Window → SelectedPlaneWords)
    (V : {L : ℝ // 0 < L} → SelectedPlaneWords) (Y : SelectedPlaneWords)
    (M : PlaneInputIndex → ℝ≥0∞) (hM : ∀ p, M p < ⊤)
    (hAct : (∑' p, envelopeActivity ρ 1 j M p) < ⊤)
    (hSmall : ENNReal.ofReal B * (∑' p, envelopeActivity ρ 0 j M p) < 1)
    (hPlane : ∀ p : PlaneInputIndex, Even p.1 → 0 < p.1 → p.2.1 ≤ 2 →
      (∫⁻ x, referencePlanar_steinerWeight κ' (((2 : ℝ)^j)⁻¹ • x)
        ∂(Y p.1 p.2.1 p.2.2.1 p.2.2.2).variation) ≤ M p) :
    let Side := {L : ℝ // 0 < L}
    let ell : Filter Side := comap Subtype.val atTop
    let mass (η : ℝ) (L : Side) (A : SelectedPlaneWords) (p : PlaneInputIndex) :=
      let T := packet7InitialRadius D/2*L.val
      letI : Fact (0 < ((2 : ℝ)^j)⁻¹*T) := ⟨mul_pos (stagedScale_pos j)
        (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
      torusReceivingWordMass T η j A p
    (∀ L : Side, ∀ p : PlaneInputIndex, Even p.1 → 0 < p.1 → p.2.1 ≤ cap → mass κ' L (V L) p ≤ M p) →
    (∀ᶠ L in ell,
      (∀ p : PlaneInputIndex, Even p.1 → 0 < p.1 → p.2.1 ≤ cap → mass κ' L (V L) p ≤ M p) ∧
      (∀ᶠ N : ℕ in atTop, ∀ p : PlaneInputIndex, Even p.1 → 0 < p.1 → p.2.1 ≤ cap →
        mass κ' L (U ⟨D,L.val,L.property,N⟩) p ≤ M p) ∧
      ∀ p : PlaneInputIndex, Even p.1 → 0 < p.1 → p.2.1 ≤ cap → Tendsto (fun N =>
        VectorMeasure.etvDist (U ⟨D,L.val,L.property,N⟩ p.1 p.2.1 p.2.2.1 p.2.2.2)
          (V L p.1 p.2.1 p.2.2.1 p.2.2.2)) atTop (𝓝 0)) →
    (∀ p : PlaneInputIndex, Even p.1 ∧ 0 < p.1 ∧ p.2.1 ≤ cap →
      Tendsto (fun L => mass κ L (V L - Y) p) ell (𝓝 0)) →
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
      let w : Window := ⟨D,L,hL,N⟩
      ∀ {m : ℕ} (F : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
        ScalarHistoryRegularity w g (packet9BareProfileFourier F
          (packet9InitialDensity D g)) (jointStop w)) →
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
      let w : Window := ⟨D,L,hL,N⟩
      P267FlatPreparedJetsUpTo w g j cap (U w) a) →
    FiniteWindowIncomingWordPassages D g κ κ' ρ B j a := by
  intro Side ell mass hPhys hWindow hDiff hRead hCut
  refine ⟨U,V,Y,M,hM,hAct,hSmall,hPlane,fun L p he hf hn => hPhys L p he hf (hn.trans hCap),?_,?_⟩
  · have hVal : Tendsto (Subtype.val : Side → ℝ) ell atTop := tendsto_comap
    filter_upwards [hVal.eventually hCut,hWindow,hVal.eventually hRead,
      hVal.eventually (packet8_fixedShell_eventually_lt_jointStop D j)] with L hL hW hReg hStop
    refine ⟨?_,fun p he hf hn => hW.2.2 p he hf (hn.trans hCap)⟩
    filter_upwards [hL L.property,hW.2.1,hReg L.property] with N hN hU hReg
    exact ⟨fun p he hf hn => hU p he hf (hn.trans hCap),
      hN.to_two_of_regularity hCap (hStop L.property N).le
        (fun F col => hReg (fun i χ => a (col i) χ • ((L.val : ℂ) • F)))⟩
  · exact fun p he hf hn => hDiff p ⟨he,hf,hn.trans hCap⟩

/-- On the selected moving ratios, propagate the marked word tables through
one depth. The ordinary price is fixed before choosing the source weight
and does not depend on the number of source slots. -/
theorem selectedP267MarkedRowsUpTo_succ_of_ordinaryTable_and_readGuards
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Bmin Γ κ₀ : ℝ, 0 < Bmin ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (B : ℝ), Bmin ≤ B →
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j cap : ℕ), 2 ≤ cap →
      ∀ (κ κ' ρ : ℝ) (hκ : 0 < κ) (hκ' : κ < κ') (hκ₀ : κ' ≤ κ₀)
      (hρ : 0 < ρ) (hρΓ : 16*Real.sqrt Γ ≤ ρ) (a : Fin 3 → Bool → ℂ)
      (Z : ℕ → ℝ → ℂ),
      let D := packet7C3SelectedChart P i
      (∀ k, ‖nativeStepRatio D (g : ℂ) k‖ ≤ 1/201) →
      (∀ k, Tendsto (Z k) atTop (𝓝 (nativeStepRatio D (g : ℂ) k))) →
      (∀ k, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        Tendsto (fun N => zAt ⟨D,L,hL,N⟩ g k) atTop (𝓝 (Z k L))) →
      P267MarkedRowsUpTo D g κ κ' ρ B j cap a →
      ∀ O : FiniteWindowOrdinarySuccessorTable D g κ κ' ρ (j+1),
      (∑' p, envelopeActivity ρ 0 (j+1) O.price p) < ENNReal.ofReal (1/(2*B)) →
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨D,L,hL,N⟩
        let c := packet7InitialRadius D
        let Q := packet7C3Parameters D
        let z := zAt w g j
        (∀ J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ),
          logNormalized (packet9PilotAmplitudeHistory w g J 0 (j+1)) = ordinary w g (j+1) L) ∧
        (∀ {m : ℕ} (F : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
          ScalarHistoryRegularity w g (packet9BareProfileFourier F
            (packet9InitialDensity D g)) (jointStop w)) ∧
        Summable (fun n => ‖scalarPart (stepLogCoefficient (Q.shellCovariance c L j z)
          (substitute (gmt20NativeShellInput Q c L z (logNormalized (packet9PilotAmplitudeHistory w g
            (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))) n)‖)) →
      P267MarkedRowsUpTo D g κ κ' ρ B (j+1) cap a := by
  classical
  obtain ⟨C₁,Γ₁,κ₁,hC₁,hΓ₁,hκ₁,H₁⟩ := selectedFiniteWindow_markedSuccessorPassages_of_incomingWords P
  obtain ⟨C₂,Γ₂,κ₂,hC₂,hΓ₂,hκ₂,H₂⟩ := packet9MarkedKeepPassage_of_pricedIncomingWords P
  let C := max C₁ C₂
  have hC : 0 < C := hC₁.trans_le (le_max_left ..)
  refine ⟨8*C,max Γ₁ Γ₂,min κ₁ κ₂,by positivity,hΓ₁.trans (le_max_left ..),lt_min hκ₁ hκ₂,?_⟩
  intro B hBC i g j cap hCap κ κ' ρ hκ hκ' hκ₀ hρ hρΓ a Z D hNative hPeriod hCut hRows O hOrd hRead
  have hB : 0 < B := (show 0 < 8*C by positivity).trans_le hBC
  obtain ⟨_,_,_,_,δ,M,U,V,Y,hδ,hM,hX,hSmall,hPlane,hWin,hDiff⟩ := hRows
  let Side := {L : ℝ // 0 < L}
  let ell : Filter Side := comap Subtype.val atTop
  let R := ((2 : ℝ)^j)⁻¹
  let T (L : Side) := packet7InitialRadius D/2*L.val
  let mass (η : ℝ) (L : Side) (A : SelectedPlaneWords) (p : PlaneInputIndex) :=
    letI : Fact (0 < R*T L) := ⟨mul_pos (stagedScale_pos j)
      (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
    torusReceivingWordMass (T L) η j A p
  let Good (L : Side) := ∀ p : PlaneInputIndex, Even p.1 → 0 < p.1 → p.2.1 ≤ cap → mass κ' L (V L.val) p ≤ M p
  let V' (L : Side) := if Good L then V L.val else 0
  have hVal : Tendsto (Subtype.val : Side → ℝ) ell atTop := tendsto_comap
  have hPhysical (L : Side) (p : PlaneInputIndex) (he : Even p.1) (hf : 0 < p.1) (hn : p.2.1 ≤ cap) :
      mass κ' L (V' L) p ≤ M p := by
    by_cases h : Good L
    · simpa only [V',ite_eq_left h] using h p he hf hn
    · obtain ⟨f,n,β,col⟩ := p
      simp only [V',ite_eq_right h,mass,torusReceivingWordMass,Pi.zero_apply,VectorMeasure.variation_zero,
        lintegral_zero_measure,zero_le]
  have hGood : ∀ᶠ L in ell, Good L := (hVal.eventually hWin).mono fun L hL p he hf hn =>
    (hL L.property).1 p ⟨he,hf,hn⟩
  have hV' : V' =ᶠ[ell] fun L => V L.val := hGood.mono fun L hL => ite_eq_left hL
  have hDiff' p (hp : Even p.1 ∧ 0 < p.1 ∧ p.2.1 ≤ cap) :
      Tendsto (fun L : Side => mass κ L (V' L - Y) p) ell (𝓝 0) := by
    refine ((hDiff p hp).comp hVal).congr' (hV'.mono fun L hL => ?_)
    simp only [Function.comp_apply,dite_eq_left L.property,hL]
    rfl
  let x := ∑' p, packet9MarkedEnvelopeActivity cap ρ δ j M p
  let budget := ENNReal.ofReal B⁻¹
  have hXSmall : x < budget := by
    change _ < ENNReal.ofReal B⁻¹
    rw [ENNReal.ofReal_inv_of_pos hB,← one_div]
    exact (ENNReal.lt_div_iff_mul_lt
      (.inl (ENNReal.ofReal_pos.mpr hB).ne') (.inl ENNReal.ofReal_ne_top)).mpr
        (by simpa only [mul_comm] using hSmall)
  have hMono (m : ℕ) (hm : m ≤ cap) (δ' : ℝ) (p : PlaneInputIndex) :
      packet9MarkedEnvelopeActivity m ρ δ' j M p ≤ packet9MarkedEnvelopeActivity cap ρ δ' j M p := by
    obtain ⟨f,n,β,col⟩ := p
    by_cases hn : Even f ∧ 0 < f ∧ n ≤ m
    · simp [packet9MarkedEnvelopeActivity, hn, hn.2.2.trans hm]
    · simp [packet9MarkedEnvelopeActivity, hn]
  have hLow (δ' : ℝ) : (∑' p, envelopeActivity ρ δ' j M p) ≤
      ∑' p, packet9MarkedEnvelopeActivity cap ρ δ' j M p :=
    ENNReal.tsum_le_tsum (hMono 2 hCap δ')
  have hOrdLe : (∑' p, envelopeActivity ρ 0 j M p) ≤ x := by
    refine (hLow 0).trans (ENNReal.tsum_le_tsum fun p => ?_)
    obtain ⟨f,n,β,col⟩ := p
    cases n <;> simp [packet9MarkedEnvelopeActivity,zero_pow (Nat.succ_ne_zero _)]
  have hOrd₀ := hOrdLe.trans_lt hXSmall
  have hLowBudget : ENNReal.ofReal (2*C₁)*(2*budget) ≤ (2 : ℝ≥0∞)⁻¹ := by
    have hr : (2*C₁)*(2*B⁻¹) ≤ (2 : ℝ)⁻¹ := by
      field_simp
      have hc : C₁ ≤ C := le_max_left ..
      linarith
    calc
      _ = ENNReal.ofReal ((2*C₁)*(2*B⁻¹)) := by
        simp only [budget,ENNReal.ofReal_mul (by positivity : 0 ≤ 2*C₁),
          ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ)),ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal (2 : ℝ)⁻¹ := ENNReal.ofReal_le_ofReal hr
      _ = _ := by rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2),ENNReal.ofReal_ofNat]
  have hHighBudget : ENNReal.ofReal (2*(C₂/Γ₂))*budget ≤ (2 : ℝ≥0∞)⁻¹ := by
    have hr : (2*(C₂/Γ₂))*B⁻¹ ≤ (2 : ℝ)⁻¹ := by
      have hdivC : C₂ / Γ₂ ≤ C := (div_le_self hC₂.le hΓ₂).trans (le_max_right ..)
      rw [mul_inv_le_iff₀ hB]
      linarith
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.ofReal_le_ofReal hr).trans_eq (by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2),ENNReal.ofReal_ofNat])
  have hWindow : ∀ᶠ L in ell,
      let Lr := L.val
      let hL := L.property
      (∀ p : PlaneInputIndex, Even p.1 → 0 < p.1 → p.2.1 ≤ cap → mass κ' L (V' L) p ≤ M p) ∧
      (∀ᶠ N : ℕ in atTop, ∀ p : PlaneInputIndex, Even p.1 → 0 < p.1 → p.2.1 ≤ cap → mass κ' L (U ⟨D,Lr,hL,N⟩) p ≤ M p) ∧
      ∀ p : PlaneInputIndex, Even p.1 → 0 < p.1 → p.2.1 ≤ cap → Tendsto (fun N =>
        VectorMeasure.etvDist (U ⟨D,Lr,hL,N⟩ p.1 p.2.1 p.2.2.1 p.2.2.2)
          (V' L p.1 p.2.1 p.2.2.1 p.2.2.2)) atTop (𝓝 0) := by
    filter_upwards [hVal.eventually hWin,hV'] with L hL hV
    rw [hV]
    refine ⟨fun p he hf hn => (hL L.property).1 p ⟨he,hf,hn⟩,?_,?_⟩
    · exact (hL L.property).2.1.mono fun N hN p he hf hn => hN.1 p ⟨he,hf,hn⟩
    · exact fun p he hf hn => (hL L.property).2.2 p ⟨he,hf,hn⟩
  let UFixed (w : Window) := U ⟨D,w.L,w.pos,w.M⟩
  let I : FiniteWindowIncomingWordPassages D g κ κ' ρ B j a :=
    incomingWordPassages_of_markedCutoffs D g κ κ' ρ B j cap a hCap UFixed V' Y M hM
      (envelopeActivity_unweighted_lt_top ρ δ hρ hδ j M ((hLow δ).trans_lt hX))
      ((mul_le_mul' le_rfl hOrdLe).trans_lt hSmall)
      (fun p he hf hn => hPlane p ⟨he,hf,hn.trans hCap⟩) hPhysical hWindow hDiff'
      (hRead.mono fun _ hL hpos => (hL hpos).mono fun _ hN {_} F => hN.2.1 F)
      (hWin.mono fun _ hL hpos => (hL hpos).2.1.mono fun _ hN => hN.2)
  have hIOrd : (∑' p, envelopeActivity ρ 0 j I.price p) < budget := hOrd₀
  have HOne : ∀ col, Nonempty (FiniteWindowSuccessorSectorPassage D j κ κ' ρ 1
      (fun w => finiteWindowUnarySuccessorPriced w g j κ' ρ (UFixed w) col)) := (H₁ i g j κ κ' ρ B hκ hκ' (hκ₀.trans (min_le_left ..)) hρ
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left Γ₁ Γ₂)) (by norm_num)).trans hρΓ)
    a Z I budget ENNReal.ofReal_lt_top hLowBudget hIOrd hNative hPeriod hCut).1
  have HKeep (m : ℕ) (hm : 2 ≤ m) (hmc : m ≤ cap) :
      ∀ col, Nonempty (FiniteWindowSuccessorSectorPassage D j κ κ' ρ m
        (fun w => packet9MarkedKeepSuccessorPriced w g j κ' ρ (UFixed w) col)) :=
    H₂ i g j κ κ' ρ δ hκ hκ' (hκ₀.trans (min_le_right ..)) hρ
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right Γ₁ Γ₂)) (by norm_num)).trans hρΓ)
      hδ hm (fun L N => U ⟨D,L.val,L.property,N⟩) V' Y M Z hM
      ((ENNReal.tsum_le_tsum (hMono m hmc δ)).trans_lt hX)
      ((mul_le_mul' le_rfl ((ENNReal.tsum_le_tsum (hMono m hmc δ)).trans hXSmall.le)).trans hHighBudget)
      hNative hPeriod hCut (fun p hp => hPlane p ⟨hp.1,hp.2.1,hp.2.2.trans hmc⟩)
      (hWindow.mono fun L hL => ⟨fun p hp => hL.1 p hp.1 hp.2.1 (hp.2.2.trans hmc),
        hL.2.1.mono fun N hN p hp => hN p hp.1 hp.2.1 (hp.2.2.trans hmc),
        fun p hp => hL.2.2 p hp.1 hp.2.1 (hp.2.2.trans hmc)⟩)
      (fun p hp => hDiff' p ⟨hp.1,hp.2.1,hp.2.2.trans hmc⟩)
  have hout : ENNReal.ofReal B * ENNReal.ofReal (1/(2*B)) < 1 := by
    rw [← ENNReal.ofReal_mul hB.le, ← ENNReal.ofReal_one]
    apply (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
    have hEq : B * (1/(2*B)) = (1:ℝ)/2 := by field_simp
    rw [hEq]
    norm_num
  have hGuards := markedOccurrenceSuccessorGuards_of_pricedCutoffs D g κ' j cap a UFixed M
    (hκ.trans hκ').le hM Z hNative hPeriod hCut (hWin.mono fun _ hL hpos => (hL hpos).2.1) hRead
  exact P267MarkedRowsUpTo.succ_of_pricedSectorPassages D g κ κ' ρ B j cap a hCap hκ hκ' hρ hB
    O _ ENNReal.ofReal_lt_top hout hOrd UFixed (fun col => Classical.choice (HOne col))
    (fun m hm hmc col => Classical.choice (HKeep m hm hmc col)) hGuards

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
