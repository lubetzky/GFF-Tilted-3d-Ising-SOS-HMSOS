-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedSuccessorWinding
public import TiltedIsing.Impl.RG.SelectedFiniteWindowWeightedPretrimWinding
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPlanePretrimPrice
import TiltedIsing.Impl.RG.SelectedFiniteWindowMovingKineticEnvelope

/-! # Receiving word prices for the staged ordinary comparison -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The plane word price is the weighted variation of the receiving
measure, with the extension by zero in positive source degrees. -/
@[expose] noncomputable def ordinaryPlaneWordMass (κ : ℝ) (j : ℕ)
    (v : ∀ q : SectorWord 0, VM q.1 0) : PlaneInputIndex → ℝ≥0∞ :=
  fun ⟨f,m,β,χ⟩ => ∫⁻ x, referencePlanar_steinerWeight κ (stagedScale j • x)
    ∂(finiteWindowOrdinaryAsPlaneWords v f m β χ).variation

private theorem ordinaryWordActivity_le_of_termMass (ρ : ℝ) (j : ℕ)
    (M : PlaneInputIndex → ℝ≥0∞) (mass : SectorWord 0 → ℝ≥0∞)
    (hzero : ∀ f m β χ, M ⟨f,m+1,β,χ⟩ = 0)
    (hterm : ∀ f β χ, Even f → 0 < f →
      envelopeActivity ρ 1 j M ⟨f,0,β,χ⟩ ≤ mass ⟨f,β,χ⟩) :
    (∑' q, envelopeActivity ρ 1 j M q) ≤ ∑' q, mass q := by
  rw [ENNReal.tsum_sigma', ENNReal.tsum_sigma' mass]
  apply ENNReal.tsum_le_tsum
  intro f
  rw [ENNReal.tsum_sigma', tsum_eq_zero_add' ENNReal.summable]
  have hz (m : ℕ) (z : (Fin f → SelectedPlaneLeg) × (Fin (m+1) → Fin 3)) :
      envelopeActivity ρ 1 j M ⟨f,m+1,z⟩ = 0 := by
    simp [envelopeActivity, hzero]
  simp only [hz, tsum_zero, add_zero]
  apply ENNReal.tsum_le_tsum
  rintro ⟨β,χ⟩
  by_cases hf : Even f ∧ 0 < f
  · exact hterm f β χ hf.1 hf.2
  · simp [envelopeActivity, hf]

/-- Each plane word has finite price and the total receiving activity
spends at most the incoming plane budget. -/
theorem ordinaryPlaneWordMass_activity_le (κ ρ : ℝ) (hρ : 0 < ρ) (j : ℕ)
    (v : ∀ q : SectorWord 0, VM q.1 0) (b : ℝ≥0∞) (hb : b < ⊤)
    (hv : nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ ρ
      (stagedScale j) (stagedScale j) (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ b) :
    (∀ q, ordinaryPlaneWordMass κ j v q < ⊤) ∧
      (∑' q, envelopeActivity ρ 1 j (ordinaryPlaneWordMass κ j v) q) ≤ b := by
  let R := stagedScale j
  have hR := stagedScale_pos j
  let mass (q : SectorWord 0) := ENNReal.ofReal
    (ρ^q.1 * (Real.sqrt R)^q.1 * R^(ordinaryJetOrder (selectedPlaneDirections ∘ q.2.1)+0) / R^2) *
      ordinaryPlaneWordMass κ j v ⟨q.1,0,q.2⟩
  have hMass : (∑' q, mass q) ≤ b := hv
  have hZero (f m : ℕ) (β : Fin f → SelectedPlaneLeg) (χ : Fin (m+1) → Fin 3) :
      ordinaryPlaneWordMass κ j v ⟨f,m+1,β,χ⟩ = 0 := by
    simp only [ordinaryPlaneWordMass, finiteWindowOrdinaryAsPlaneWords,
      VectorMeasure.variation_zero, lintegral_zero_measure]
  constructor
  · rintro ⟨f,m,β,χ⟩
    cases m with
    | zero =>
      have h := ((ENNReal.le_tsum (f := mass) ⟨f,β,χ⟩).trans hMass).trans_lt hb
      exact ENNReal.lt_top_of_mul_ne_top_right h.ne
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    | succ m =>
      rw [hZero]
      exact ENNReal.zero_lt_top
  · refine (ordinaryWordActivity_le_of_termMass ρ j _ mass hZero ?_).trans hMass
    intro f β χ he hf
    have hp : Even f ∧ 0 < f ∧ (0 : ℕ) ≤ 2 := ⟨he,hf,by decide⟩
    simp only [envelopeActivity, hp, true_and, ite_true, one_pow, mul_one, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_pow, mass, ordinaryJetOrder, Function.comp_apply, R, stagedScale]
    exact le_rfl

/-- The torus activity bound also applies to the signed difference of the
physical and plane tables, with its original field-degree weight. -/
theorem ordinaryTorusWordMass_activity_le (T κ ρ : ℝ) (j : ℕ)
    [Fact (0 < ((2 : ℝ)^j)⁻¹*T)] (v : ∀ q : SectorWord 0, VM q.1 0) :
    (∑' q, envelopeActivity ρ 1 j
      (torusReceivingWordMass T κ j (finiteWindowOrdinaryAsPlaneWords v)) q) ≤
      nativeJetFamilyMass (fun q : SectorWord 0 => q.1) T κ ρ
        ((2 : ℝ)^j)⁻¹ ((2 : ℝ)^j)⁻¹ (fun q => selectedPlaneDirections ∘ q.2.1) v := by
  unfold nativeJetFamilyMass
  apply ordinaryWordActivity_le_of_termMass
  · intro f m β χ
    simp only [torusReceivingWordMass, finiteWindowOrdinaryAsPlaneWords,
      VectorMeasure.variation_zero, lintegral_zero_measure]
  · intro f β χ he hf
    have hp : Even f ∧ 0 < f ∧ (0 : ℕ) ≤ 2 := ⟨he,hf,by decide⟩
    simp only [envelopeActivity, hp, true_and, ite_true, one_pow, mul_one, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_pow, nativeJetMass, ordinaryJetOrder, Function.comp_apply,
      torusReceivingWordMass, finiteWindowOrdinaryAsPlaneWords]
    exact le_rfl

private theorem ordinaryPlaneWordMass_allocated (κ : ℝ) (j : ℕ)
    (v : ∀ q : SectorWord 0, VM q.1 0) {r : ℕ} (p : FiniteWindowGroupedCutIndex r)
    (k : Fin (r+1)) :
    ordinaryPlaneWordMass κ j v (finiteWindowAllocatedInputIndex Fin.elim0 Fin.elim0 k (p.1 k)) =
      ∫⁻ x, referencePlanar_steinerWeight κ (stagedScale j • x)
        ∂(v ⟨(p.1 k).1.val,(p.1 k).2,Fin.elim0⟩).variation := by
  let alloc : Fin 0 → Fin (r+1) := Fin.elim0
  let idx (m : ℕ) (χ : Fin m → Fin 3) : PlaneInputIndex := ⟨(p.1 k).1.val,m,(p.1 k).2,χ⟩
  have hidx {m : ℕ} (hm : m = 0) (χ : Fin m → Fin 3) : idx m χ = idx 0 Fin.elim0 := by
    subst m
    congr 1
    exact Subsingleton.elim _ _
  have h := hidx (m := finiteWindowAllocationDegree alloc k) Fintype.card_eq_zero
    (fun l => Fin.elim0 ((finiteWindowAllocationSlots alloc).symm ⟨k,l⟩))
  change finiteWindowAllocatedInputIndex Fin.elim0 alloc k (p.1 k) = _ at h
  rw [h]
  rfl

private theorem ordinaryPlaneTorusMass_le (T κ κ' ρ : ℝ) (j : ℕ)
    [Fact (0 < stagedScale j*T)] (hκ : 0 ≤ κ) (hκ' : κ ≤ κ')
    (v : ∀ q : SectorWord 0, VM q.1 0) (hzero : ∀ q, q.1 = 0 → v q = 0) :
    nativeJetFamilyMass (fun q : SectorWord 0 => q.1) T κ ρ
      (stagedScale j) (stagedScale j) (fun q => selectedPlaneDirections ∘ q.2.1) v ≤
    nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ' ρ
      (stagedScale j) (stagedScale j) (fun q => selectedPlaneDirections ∘ q.2.1) v := by
  unfold nativeJetFamilyMass nativeJetPlaneFamilyMass
  refine ENNReal.tsum_le_tsum fun q => ?_
  by_cases hq : q.1 = 0
  · simp [hzero q hq, nativeJetMass]
  · letI : Nonempty (Slots q.1 0) := ⟨.inl ⟨0,Nat.pos_of_ne_zero hq⟩⟩
    refine mul_le_mul' le_rfl (lintegral_mono fun x => ?_)
    exact (referencePlanar_torusSteinerWeight_le_planar (stagedScale j*T) κ hκ
      (stagedScale j • x)).trans
        (referencePlanar_steinerWeight_mono_parameter κ' κ hκ' (stagedScale j • x))

/-- Compare the grouped torus and plane cuts at prescribed incoming and
outgoing ratios. The regularity and winding estimates use the evaluation
period, which can be chosen independently of the window that supplied
the ratios. -/
theorem finiteWindow_stagedPretrim_le_of_incomingMass_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ Γ κ₀ η c : ℝ, ∃ θ C₁ C₂ C₃ : ℝ≥0∞,
      1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < η ∧ η ≤ ηmax ∧ 0 < c ∧ θ < ⊤ ∧ C₁ < ⊤ ∧ C₂ < ⊤ ∧ C₃ < ⊤ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (κ ρ L : ℝ)
        (hL : 0 < L) (j : ℕ) (z ζ : ℂ)
        (u v : ∀ q : SectorWord 0, VM q.1 0) (B : ℝ≥0∞),
        let D := packet7C3SelectedChart P i
        let T := packet7InitialRadius D/2*L
        let R := stagedScale j
        letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
        letI : Fact (0 < R*T) := ⟨mul_pos (stagedScale_pos j) Fact.out⟩
        let Δ := nativeJetFamilyMass (fun q : SectorWord 0 => q.1) T κ ρ R R
          (fun q => selectedPlaneDirections ∘ q.2.1) (u-v)
        let e := B+Δ
        let a := ρ*Real.sqrt (‖ζ⁻¹‖/2)
        0 ≤ κ → κ ≤ κ₀ → 16*Real.sqrt Γ ≤ ρ → 1 ≤ R*L →
        ‖z‖ < 1/4 → ζ ≠ 0 → ‖ζ⁻¹‖ ≤ 201/200 →
        e ≠ 0 → e < ⊤ → θ*(6*e) ≤ (2 : ℝ≥0∞)⁻¹ →
        (∀ q, q.1 = 0 → v q = 0) →
        nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) (κ+η) ρ R R
          (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ B →
        let I := Σ r, FiniteWindowGroupedCutIndex r
        let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
        let dirs (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
        let tor (p : I) := finiteWindowGroupedOrdinaryCutAt
          (selectedTorusGeometryAtRatio D (z) j L) (finiteWindowOrdinaryAsPlaneWords u) p.2
        let plane (p : I) := finiteWindowGroupedOrdinaryCutAt
          (nativePositionShellGeometryPAtRatio D j (z)) (finiteWindowOrdinaryAsPlaneWords v) p.2
        nativeJetFamilyMass (fun p : I => (K p).degree) T κ a R R dirs (tor-plane) ≤
          (C₁+C₂)*Δ + ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*T)))*(C₂*B) ∧
        nativeJetPlaneFamilyMass (fun p : I => (K p).degree) (κ+η) a R R dirs plane ≤ C₃*B := by
  obtain ⟨bp,Γp,κp,hbp,hΓp,hκp,Cp,hCp,hPlane⟩ :=
    finiteWindowGroupedOrdinaryCut_planeMass_le_of_wordPrice P
  obtain ⟨Γw,κw,η,c,θw,C₁,C₂,hΓw,hκw,hη,hηmax',hc,hθw,hC₁,hC₂,hWind⟩ :=
    finiteWindowGroupedOrdinaryCut_pretrimDefect_le_of_weightedRows P
      (min ηmax (κp/2)) (lt_min hηmax (half_pos hκp))
  let θp := ENNReal.ofReal (2*(bp/Γp))
  let Γ := max Γw Γp
  let θ := max θw θp
  let C₃ : ℝ≥0∞ := 2+2*Cp
  have hΓ : 1 ≤ Γ := hΓw.trans (le_max_left ..)
  refine ⟨Γ,min κw (κp/2),η,c,θ,C₁,C₂,C₃,hΓ,lt_min hκw (half_pos hκp),
    hη,hηmax'.trans (min_le_left ..),hc,max_lt_iff.mpr ⟨hθw,ENNReal.ofReal_lt_top⟩,
    hC₁,hC₂,by dsimp only [C₃]; finiteness,?_⟩
  intro i κ ρ L hL j z ζ u v B D T R Δ e a hκ hκ₀ hρ hSide hz hζ hDiv he₀ he hSmall
    hZero hStrong I K dirs tor plane
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Fact (0 < R*T) := ⟨mul_pos (stagedScale_pos j) Fact.out⟩
  letI : Fact (0 < ((2 : ℝ)^j)⁻¹*T) := ⟨mul_pos (stagedScale_pos j) Fact.out⟩
  have hκp' : κ+η ≤ κp := by linarith [hκ₀.trans (min_le_right ..),hηmax'.trans (min_le_right ..)]
  have hρpos : 0 < ρ :=
    (mul_pos (by norm_num : (0 : ℝ) < 16) (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))).trans_le hρ
  have hapos : 0 < a := mul_pos hρpos (Real.sqrt_pos.mpr (half_pos (norm_pos_iff.mpr (inv_ne_zero hζ))))
  have ha : a ≤ 3*ρ/4 := by
    have hSqrt : Real.sqrt (‖ζ⁻¹‖/2) ≤ 3/4 :=
      (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
    dsimp only [a]
    linarith [mul_le_mul_of_nonneg_left hSqrt hρpos.le]
  have hGram (γ : ℝ) (hγ : γ ≤ Γ) : γ ≤ (ρ/4)^2 := by
    refine hγ.trans ?_
    rw [← Real.sq_sqrt (zero_le_one.trans hΓ)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith [Real.sqrt_nonneg Γ]) 2
  have hRes (γ : ℝ) (hγ : γ ≤ Γ) : a+4*Real.sqrt γ ≤ ρ := by
    have := Real.sqrt_le_sqrt hγ
    linarith
  have hWidth : packet7InitialRadius D/2 ≤ 1 := by
    exact (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.2.trans (by norm_num)
  have hb : B ≤ e := le_self_add
  have hbfin : B < ⊤ := hb.trans_lt he
  have hΔfin : Δ < ⊤ := le_add_self.trans_lt he
  let U := finiteWindowOrdinaryAsPlaneWords u
  let V := finiteWindowOrdinaryAsPlaneWords v
  let M := ordinaryPlaneWordMass (κ+η) j v
  obtain ⟨hFinite,hPrice⟩ := ordinaryPlaneWordMass_activity_le (κ+η) ρ hρpos j v B hbfin hStrong
  have hWord (r : ℕ) (p : FiniteWindowGroupedCutIndex r) (k : Fin (r+1)) :
      (∫⁻ y, referencePlanar_steinerWeight (κ+η) (R • y)
        ∂(V (p.1 k).1.val 0 (p.1 k).2 Fin.elim0).variation) ≤
          M (finiteWindowAllocatedInputIndex Fin.elim0 Fin.elim0 k (p.1 k)) :=
    (ordinaryPlaneWordMass_allocated (κ+η) j v p k).ge
  let mass := nativeJetFamilyMass (m := 0) (fun q : SectorWord 0 => q.1) T κ ρ R R
    (fun q => selectedPlaneDirections ∘ q.2.1)
  have hVmass : mass v ≤ B :=
    (ordinaryPlaneTorusMass_le T κ (κ+η) ρ j hκ (by linarith) v hZero).trans hStrong
  have hUmass : mass u ≤ e := by
    have hTri := nativeJetFamilyMass_sub_le (m := 0) (fun q : SectorWord 0 => q.1) T κ ρ R R
      (fun q => selectedPlaneDirections ∘ q.2.1) u v 0
    have hSum : mass u ≤ Δ+mass v := by
      change mass u ≤ mass (fun q => u q-v q)+mass v
      simpa only [mass, Pi.zero_apply, sub_zero] using hTri
    change mass u ≤ B+Δ
    rw [add_comm B Δ]
    exact hSum.trans (add_le_add le_rfl hVmass)
  have hSub : U-V = finiteWindowOrdinaryAsPlaneWords (u-v) := by
    funext f m β χ
    cases m with
    | zero => rfl
    | succ m => simp [U,V,finiteWindowOrdinaryAsPlaneWords]
  have hW := hWind i z κ a ρ j L hL hκ (hκ₀.trans (min_le_left ..))
    hz hSide hapos.le hρpos (by linarith) (hGram Γw (le_max_left ..)) (hRes Γw (le_max_left ..))
    U V M e Δ he₀ he hΔfin
    ((mul_le_mul' (le_max_left θw θp) le_rfl).trans hSmall) hFinite hWord (hPrice.trans hb)
    ((ordinaryTorusWordMass_activity_le T κ ρ j u).trans hUmass)
    ((ordinaryTorusWordMass_activity_le T κ ρ j v).trans (hVmass.trans hb))
    (by rw [hSub]; exact ordinaryTorusWordMass_activity_le T κ ρ j (u-v))
  have hTLE : R*T ≤ R*L :=
    mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hWidth hL.le).trans_eq (one_mul _))
      (stagedScale_pos j).le
  have hExp : Real.exp (-c*Real.sqrt (R*L)) ≤ Real.exp (-c*Real.sqrt (R*T)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hTLE) (neg_nonpos.mpr hc.le))
  let wind := ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*T)))
  have hWindOne : wind ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.sqrt_nonneg _)))
  refine ⟨hW.trans ((add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal hExp) le_rfl)).trans ?_),?_⟩
  · change C₁*Δ + wind*(C₂*(B+Δ)) ≤ (C₁+C₂)*Δ + wind*(C₂*B)
    rw [mul_add C₂, mul_add wind, add_mul]
    calc
      _ = (C₁*Δ + wind*(C₂*Δ)) + wind*(C₂*B) := by ac_rfl
      _ ≤ _ := add_le_add (add_le_add le_rfl
        ((mul_le_mul' hWindOne le_rfl).trans_eq (one_mul _))) le_rfl
  let y := ∑' q, envelopeActivity ρ 1 j M q
  have hTwo : 2*y ≤ 6*e := (mul_le_mul' le_rfl (hPrice.trans hb)).trans
    (mul_le_mul' (by norm_num) le_rfl)
  have hSmallp : θp*(2*y) ≤ (2 : ℝ≥0∞)⁻¹ :=
    (mul_le_mul' (le_max_right θw θp) hTwo).trans hSmall
  have hPlaneBound := hPlane i z (κ+η) a ρ j (by linarith) hκp' hz hapos hρpos
    (by linarith) (hGram Γp (le_max_right ..)) (hRes Γp (le_max_right ..)) V M hFinite hWord hSmallp
  refine hPlaneBound.trans ?_
  have hSmallp' : θp*(2*y) ≤ 1 := hSmallp.trans (ENNReal.inv_le_one.mpr (by norm_num))
  have hQuad : Cp*θp*(2*y)^2 ≤ (2*Cp)*B := by
    rw [pow_two,mul_assoc Cp,← mul_assoc θp]
    exact (mul_le_mul' le_rfl (mul_le_mul' hSmallp' (mul_le_mul' le_rfl hPrice))).trans_eq (by
      rw [one_mul]
      ac_rfl)
  simpa only [C₃, add_mul] using add_le_add (mul_le_mul' (show (2 : ℝ≥0∞) ≤ 2 from le_rfl) hPrice) hQuad

/-- Price the physical-to-plane pretrim difference on the actual ordered
tables, using their signed incoming defect and the stronger plane budget.
The second estimate pays for the common plane pretrim at the same radius. -/
theorem finiteWindow_stagedPretrim_le_of_incomingMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ Γ κ₀ η c : ℝ, ∃ θ C₁ C₂ C₃ : ℝ≥0∞,
      1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < η ∧ η ≤ ηmax ∧ 0 < c ∧ θ < ⊤ ∧ C₁ < ⊤ ∧ C₂ < ⊤ ∧ C₃ < ⊤ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ ρ L : ℝ)
        (hL : 0 < L) (N j : ℕ) (u v : ℕ → ∀ q : SectorWord 0, VM q.1 0) (B : ℝ≥0∞),
        let D := packet7C3SelectedChart P i
        let w : Window := ⟨D,L,hL,N⟩
        let T := packet7InitialRadius D/2*L
        let R := stagedScale j
        letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
        letI : Fact (0 < R*T) := ⟨mul_pos (stagedScale_pos j) Fact.out⟩
        let Δ := stagedOrdinaryInputDefect w κ ρ u v j
        let e := B+Δ
        let ζ := 1+zAt w g (j+1)
        let a := ρ*Real.sqrt (‖ζ⁻¹‖/2)
        0 ≤ κ → κ ≤ κ₀ → 16*Real.sqrt Γ ≤ ρ → j < jointStop w →
        ‖zAt w g j‖ < 1/4 → ζ ≠ 0 → ‖ζ⁻¹‖ ≤ 201/200 →
        e ≠ 0 → e < ⊤ → θ*(6*e) ≤ (2 : ℝ≥0∞)⁻¹ →
        (∀ q, q.1 = 0 → v j q = 0) →
        nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) (κ+η) ρ R R
          (fun q => selectedPlaneDirections ∘ q.2.1) (v j) ≤ B →
        let I := Σ r, FiniteWindowGroupedCutIndex r
        let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
        let dirs (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
        let tor (p : I) := finiteWindowGroupedOrdinaryCutAt
          (selectedTorusGeometryAtRatio D (zAt w g j) j L) (finiteWindowOrdinaryAsPlaneWords (u j)) p.2
        let plane (p : I) := finiteWindowGroupedOrdinaryCutAt
          (nativePositionShellGeometryPAtRatio D j (zAt w g j)) (finiteWindowOrdinaryAsPlaneWords (v j)) p.2
        nativeJetFamilyMass (fun p : I => (K p).degree) T κ a R R dirs (tor-plane) ≤
          (C₁+C₂)*Δ + ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*T)))*(C₂*B) ∧
        nativeJetPlaneFamilyMass (fun p : I => (K p).degree) (κ+η) a R R dirs plane ≤ C₃*B := by
  obtain ⟨Γ,κ₀,η,c,θ,C₁,C₂,C₃,hΓ,hκ₀,hη,hηmax',hc,hθ,h₁,h₂,h₃,H⟩ :=
    finiteWindow_stagedPretrim_le_of_incomingMass_atRatio P ηmax hηmax
  refine ⟨Γ,κ₀,η,c,θ,C₁,C₂,C₃,hΓ,hκ₀,hη,hηmax',hc,hθ,h₁,h₂,h₃,?_⟩
  intro i g κ ρ L hL N j u v B D w T R Δ e ζ a hκ hκ₀ hρ hj hz hζ hDiv he₀ he hSmall hZero hStrong
  have hWidth : packet7InitialRadius D/2 ≤ 1 :=
    (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.2.trans (by norm_num)
  have hSide : 1 ≤ R*L := by
    refine (by norm_num : (1 : ℝ) ≤ 16).trans ((finiteWindow_preStop_scaledSide_ge w hj).trans ?_)
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hWidth hL.le).trans_eq (one_mul _))
      (stagedScale_pos j).le
  exact H i κ ρ L hL j (zAt w g j) ζ (u j) (v j) B hκ hκ₀ hρ hSide hz hζ hDiv
    he₀ he hSmall hZero hStrong

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
