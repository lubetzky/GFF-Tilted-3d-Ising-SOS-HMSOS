-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedProperUnary
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryIncomingWordPrice
import TiltedIsing.Impl.RG.SelectedFiniteWindowUncontractedCut
import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant

/-! # Raw cut summability with a reserved ordinary degree weight -/

public section

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The connected raw mass, ordinary input mass and proper-unary
reserve pay the full grouped raw series at the smaller degree weight. -/
theorem selectedFiniteWindowOrdinaryRawSeries_mass_lt_top_of_reservedInput_and_connected
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ a ρ : ℝ) (j : ℕ)
      (L : ℝ) (hL : 0 < L) (N : ℕ) (U : SelectedPlaneWords),
      let D := packet7C3SelectedChart P i
      let w : Window := ⟨D,L,hL,N⟩
      let R := ((2 : ℝ)^j)⁻¹
      let T := packet7InitialRadius D / 2 * L
      let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      let : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
      let alloc : Fin 0 → Fin 1 := Fin.elim0
      let V (p : SelectedScalarInputWord) := U p.1.val (finiteWindowAllocationDegree alloc 0) p.2
        (fun l => Fin.elim0 ((finiteWindowAllocationSlots alloc).symm ⟨0,l⟩))
      0 ≤ κ → κ ≤ κ₀ → ‖zAt w g j‖ ≤ 1/2 → 1 ≤ R*L →
      0 ≤ a → 0 < ρ → a + ρ/4 ≤ ρ → Γ ≤ (ρ/4)^2 →
      (∑' p, nativeJetMass T κ ρ R R (selectedPlaneDirections ∘ p.2) (V p)) < ⊤ →
      (∑' n, finiteWindowGroupedCutMass (r := n+1) w g j κ a R R U Fin.elim0 Fin.elim0) < ⊤ →
      (∑' r, finiteWindowGroupedCutMass (r := r) w g j κ a R R U Fin.elim0 Fin.elim0) < ⊤ := by
  classical
  obtain ⟨Γ, κ₁, hΓ, hκ₁, hUnary⟩ := finiteWindowGroupedProperUnaryCutMass_le_of_inputMass P
  obtain ⟨κ₂, hκ₂, hCarry⟩ := selectedFiniteWindowUncontractedCut_mass_le_atRatio P
  refine ⟨Γ,min κ₁ κ₂,hΓ,lt_min hκ₁ hκ₂,?_⟩
  intro i g κ a ρ j L hL N U D w R T ht hrt alloc V hκ hCap hz hSize ha hρ hReserve hGram hInput hConn
  let : Fact (0 < T) := ht
  let : Fact (0 < R*T) := hrt
  let src := finiteWindowAllocationDegree alloc
  let keep := finiteWindowAllocationSlots alloc
  let dirs (v : SelectedScalarInputWord) := selectedPlaneDirections ∘ v.2
  let price (v : SelectedScalarInputWord) := nativeJetMass T κ ρ R R (dirs v) (V v)
  have hV (v : SelectedScalarInputWord) :
      (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂(V v).variation) < ⊤ := by
    have h := (ENNReal.le_tsum (f := price) v).trans_lt hInput
    change nativeJetMass T κ ρ R R (dirs v) (V v) < ⊤ at h
    rw [nativeJetMass] at h
    have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    exact ENNReal.lt_top_of_mul_ne_top_right h.ne (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let I := FiniteWindowGroupedCutIndex 0
  let K (p : I) := finiteWindowGroupedCut p.1 p.2
  let raw (p : I) :=
    nativeJetMass T κ a R R ((K p).directions (fun k => dirs (p.1 k)))
      (finiteWindowGroupedCutMeasure w g j U Fin.elim0 alloc p.1 p.2)
  let C := {p : I | (K p).pairs = 0}
  let select (p : C) : SelectedScalarInputWord := p.val.1 0
  have hInj : Function.Injective select := by
    rintro ⟨⟨p,S⟩,hp⟩ ⟨⟨q,Z⟩,hq⟩ he
    have h : p = q := funext fun k => by rw [Fin.eq_zero k]; exact he
    subst q
    have hSZ : S = Z := by
      apply Subtype.ext
      funext k
      exact ((finiteWindowGroupedCut p S).slots_eq_univ_of_pairs_eq_zero hp k).trans
        ((finiteWindowGroupedCut p Z).slots_eq_univ_of_pairs_eq_zero hq k).symm
    subst Z
    rfl
  have hRow (p : C) : raw p.val ≤ price (select p) := by
    let X (k : Fin 1) := U (p.val.1 k).1.val (src k) (p.val.1 k).2
      (fun l => Fin.elim0 (keep.symm ⟨k,l⟩))
    have hsrc : src 0 = 0 := Fintype.card_of_isEmpty
    have h := hCarry i (zAt w g j) j L hL κ a hκ (hCap.trans (min_le_right _ _))
      hz hSize ha (K p.val) p.property (fun k => dirs (p.val.1 k))
      (fun k l => selectedPlaneDirections_length_le_two ((p.val.1 k).2 l))
      (fun k => (p.val.1 k).1.property.2) hsrc keep X (hV (select p))
    have hWeight : nativeJetMass T κ a R R (dirs (select p)) (V (select p)) ≤ price (select p) := by
      unfold price nativeJetMass
      apply mul_le_mul' _ le_rfl
      apply ENNReal.ofReal_le_ofReal
      have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
      have har : a ≤ ρ := by linarith
      gcongr
    refine le_trans ?_ hWeight
    simpa only [raw, finiteWindowGroupedCutMeasure, Nat.cast_zero, zero_add, inv_one,
      K, D, w, alloc, dirs, src, keep, X] using h
  have hCarrySum : (∑' p : I, if (K p).pairs = 0 then raw p else 0) ≤ ∑' v, price v := by
    calc
      _ = ∑' p : C, raw p.val := by
        rw [tsum_subtype]
        exact tsum_congr fun p => by
          by_cases h : (K p).pairs = 0
          · rw [if_pos h, Set.indicator_of_mem (show p ∈ C from h)]
          · rw [if_neg h, Set.indicator_of_notMem (show p ∉ C from h)]
      _ ≤ ∑' p : C, price (select p) := ENNReal.tsum_le_tsum hRow
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hInj price
  have hProper : (∑' p : I, if 0 < (K p).pairs then raw p else 0) ≤
      ENNReal.ofReal (16*Γ/ρ^2) * ∑' v, price v :=
    hUnary i g κ a ρ j L hL N hκ (hCap.trans (min_le_left _ _))
      hz hSize ha hρ hReserve hGram U Fin.elim0 alloc hV
  have hSplit (p : I) : raw p =
      (if (K p).pairs = 0 then raw p else 0) + (if 0 < (K p).pairs then raw p else 0) := by
    by_cases h : (K p).pairs = 0
    · simp [h]
    · simp only [if_neg h, if_pos (Nat.pos_of_ne_zero h), zero_add]
  have hSmall : (∑' p : I, raw p) < ⊤ := by
    rw [show (∑' p : I, raw p) =
      ∑' p : I, ((if (K p).pairs = 0 then raw p else 0) + (if 0 < (K p).pairs then raw p else 0))
      from tsum_congr hSplit, ENNReal.tsum_add]
    exact ENNReal.add_lt_top.mpr ⟨hCarrySum.trans_lt hInput,
      hProper.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hInput)⟩
  rw [tsum_eq_zero_add' ENNReal.summable]
  exact ENNReal.add_lt_top.mpr ⟨hSmall,hConn⟩

/-- The actual prepared ordinary input pays for every raw retained cut
at half the incoming degree weight. The common connected smallness
condition is on the sum of the incoming word prices. -/
theorem selectedFiniteWindowOrdinaryRawSeries_mass_lt_top_of_preparedRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
      (L : ℝ) (hL : 0 < L) (N : ℕ) (κ ρ : ℝ)
      (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
      (B A : ℝ≥0∞) (v : ∀ y : SectorWord 0, VM y.1 0),
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
      let R := ((2 : ℝ)^j)⁻¹
      let T := packet7InitialRadius w.D/2*L
      let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hL⟩
      let : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
      let U := finiteWindowOrdinaryAsPlaneWords v
      0 ≤ κ → κ ≤ κ₀ → 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      ‖zAt w g j‖ ≤ 1/2 → 1 ≤ R*L →
      B < ⊤ → A < ⊤ → FiniteWindowOrdinaryPreparedRows w g J κ ρ j B A v →
      ENNReal.ofReal θ * (2 * (B+A)) ≤ (2 : ℝ≥0∞)⁻¹ →
      (∑' r, finiteWindowGroupedCutMass (r := r) w g j κ (ρ/2) R R U Fin.elim0 Fin.elim0) < ⊤ := by
  classical
  obtain ⟨Γu, κu, hΓu, hκu, hRaw⟩ :=
    selectedFiniteWindowOrdinaryRawSeries_mass_lt_top_of_reservedInput_and_connected P
  obtain ⟨θ, Γc, κc, hθ, hΓc, hκc, hConnected⟩ := finiteWindowGroupedConnectedCutMass_of_wordPrice P
  refine ⟨θ,max Γu Γc,min κu κc,hθ,hΓu.trans (le_max_left ..),lt_min hκu hκc,?_⟩
  intro i g j L hL N κ ρ J B A v w R T hT hRT U
    hκ hCap hρ hReserve hz hSize hB hA hv hSmall
  let : Fact (0 < T) := hT
  let : Fact (0 < R*T) := hRT
  have hRT' : 0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius w.D/2*w.L) := hRT.out
  let M := torusReceivingWordMass T κ j U
  obtain ⟨hM,hE⟩ := finiteWindowOrdinary_wordEnvelope_of_preparedRows w g J κ ρ hρ j hB hA v hv
  have hAρ : ρ/2 + ρ/4 ≤ ρ := by linarith
  have hUReserve : Real.sqrt Γu ≤ ρ/4 := by
    have h := Real.sqrt_le_sqrt (le_max_left Γu Γc)
    linarith [Real.sqrt_nonneg (max Γu Γc)]
  have hGram : Γu ≤ (ρ/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓu)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg Γu) hUReserve 2
  have hCReserve : ρ/2 + 4 * Real.sqrt Γc ≤ ρ := by
    have h := Real.sqrt_le_sqrt (le_max_right Γu Γc)
    linarith [Real.sqrt_nonneg (max Γu Γc)]
  let alloc : Fin 0 → Fin 1 := Fin.elim0
  let src := finiteWindowAllocationDegree alloc 0
  let col (l : Fin src) : Fin 3 := Fin.elim0 ((finiteWindowAllocationSlots alloc).symm ⟨0,l⟩)
  let label (p : SelectedScalarInputWord) : SectorWord 0 := ⟨p.1.val,p.2,Fin.elim0⟩
  have hInj : Function.Injective label := by
    rintro ⟨⟨f,hf⟩,β⟩ ⟨⟨k,hk⟩,γ⟩ h
    have hfk : f = k := congrArg Sigma.fst h
    subst k
    have hβ : β = γ := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    subst γ
    rfl
  have hTotal : (∑' p : SelectedScalarInputWord,
      nativeJetMass T κ ρ R R (selectedPlaneDirections ∘ p.2) (U p.1.val src p.2 col)) < ⊤ := by
    have hsrc : src = 0 := Fintype.card_of_isEmpty
    have hMass (p : SelectedScalarInputWord) (m : ℕ) (c : Fin m → Fin 3) (hm : m = 0) :
        nativeJetMass T κ ρ R R (selectedPlaneDirections ∘ p.2) (U p.1.val m p.2 c) =
          nativeJetMass T κ ρ R R (selectedPlaneDirections ∘ p.2) (v (label p)) := by
      subst m
      have hc : c = Fin.elim0 := Subsingleton.elim _ _
      subst c
      rfl
    simp_rw [hMass _ src col hsrc]
    let price (y : SectorWord 0) := nativeJetMass T κ ρ R R (selectedPlaneDirections ∘ y.2.1) (v y)
    refine (ENNReal.tsum_comp_le_tsum_of_injective hInj price).trans_lt ?_
    have hBound := hv.1.trans_lt (ENNReal.add_lt_top.mpr ⟨hB,hA⟩)
    simpa only [nativeJetFamilyMassAt, dite_eq_left hRT', nativeJetFamilyMass, price] using hBound
  obtain ⟨hSeries,hTerms⟩ := hConnected i g κ (ρ/2) ρ 1 j hκ (hCap.trans (min_le_right _ _))
    (half_pos hρ).le hCReserve one_pos M hM ((mul_le_mul' le_rfl hE).trans hSmall)
  refine hRaw i g κ (ρ/2) ρ j L hL N U hκ (hCap.trans (min_le_left _ _))
    hz hSize (half_pos hρ).le hρ hAρ hGram hTotal ?_
  refine (ENNReal.tsum_le_tsum fun n => ?_).trans_lt hSeries
  simpa only [one_pow, one_mul, ENNReal.ofReal_one] using
    hTerms L hL N n hz hSize (m := 0) (Nat.zero_le 2) U Fin.elim0 Fin.elim0 (fun _ _ => le_rfl)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
