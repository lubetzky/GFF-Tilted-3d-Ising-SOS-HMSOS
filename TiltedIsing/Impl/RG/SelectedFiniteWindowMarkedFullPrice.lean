-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedRetainedPrice
import TiltedIsing.Impl.RG.SelectedFiniteWindowUncontractedPrice
import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedUnaryEnvelope
import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedPriceSeries
import TiltedIsing.Impl.RG.SelectedFiniteWindowTrimBranchPrice
import all TiltedIsing.Impl.Reference.C3QuarticOccupiedUnaryBudget

/-! # Common retained prices for the marked ordinary successor -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The uncontracted singleton has one full retained cut per incoming
word. Its ordered sources keep the same degree and factorial. -/
theorem finiteWindowGroupedRetainedPrice_uncontracted_sourceWeight_le
    {m : ℕ} (hm : m ≤ 2) (j : ℕ) (a A B Γ δ : ℝ) (ha : 0 ≤ a) (haA : a ≤ A)
    (hδ : 0 ≤ δ) (M : PlaneInputIndex → ℝ≥0∞) (col : Fin m → Fin 3) (alloc : Fin m → Fin 1) :
    (ENNReal.ofReal δ)^m * (∑' p : FiniteWindowGroupedCutIndex 0,
      if (finiteWindowGroupedCut p.1 p.2).pairs = 0 then
        finiteWindowGroupedRetainedPrice j a B Γ M col alloc p.1 p.2 else 0) ≤
      ENNReal.ofReal (m.factorial : ℝ) * (∑' q, envelopeActivity A δ j M q) := by
  classical
  let K (p : FiniteWindowGroupedCutIndex 0) := finiteWindowGroupedCut p.1 p.2
  let I := {p : FiniteWindowGroupedCutIndex 0 // (K p).pairs = 0}
  let v (p : I) := p.val.1 0
  let Q (w : SelectedScalarInputWord) :=
    finiteWindowAllocatedInputIndex col alloc 0 w
  let c (p : I) := finiteWindowGroupedRetainedPrice j a B Γ M col alloc p.val.1 p.val.2
  have hInj : Function.Injective v := by
    rintro ⟨⟨p,S⟩,hp⟩ ⟨⟨q,Z⟩,hq⟩ he
    have h : p = q := funext fun i => by rw [Fin.eq_zero i]; exact he
    subst q
    have hSZ : S = Z := by
      apply Subtype.ext
      funext i
      exact ((finiteWindowGroupedCut p S).slots_eq_univ_of_pairs_eq_zero hp i).trans
        ((finiteWindowGroupedCut p Z).slots_eq_univ_of_pairs_eq_zero hq i).symm
    subst Z
    rfl
  have hQ : Function.Injective Q := finiteWindowAllocatedInputIndex_injective _ _ _
  have hRestrict : (∑' p : FiniteWindowGroupedCutIndex 0,
      if (K p).pairs = 0 then
        finiteWindowGroupedRetainedPrice j a B Γ M col alloc p.1 p.2 else 0) =
      ∑' p : I, c p := by
    symm
    let F (p : FiniteWindowGroupedCutIndex 0) :=
      if (K p).pairs = 0 then
        finiteWindowGroupedRetainedPrice j a B Γ M col alloc p.1 p.2 else 0
    have hF (p : I) : c p = F p.val := by simp only [F, c, p.property, ite_true]
    simp_rw [hF]
    exact tsum_subtype_eq_of_support_subset (fun p hp => by
      change (K p).pairs = 0
      by_contra h
      exact hp (if_neg h))
  change _ ≤ _
  rw [hRestrict, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum (g := fun p => ENNReal.ofReal (m.factorial : ℝ) *
    envelopeActivity A δ j M (Q (v p))) fun p => ?_).trans
      (ENNReal.tsum_comp_le_tsum_of_injective (hQ.comp hInj)
        (fun q => ENNReal.ofReal (m.factorial : ℝ) * envelopeActivity A δ j M q))
  let R := ((2 : ℝ)^j)⁻¹
  let h := v p
  let d := ordinaryJetOrder (selectedPlaneDirections ∘ h.2)
  have hPairs : (K p.val).pairs = 0 := p.property
  have hDegree : (K p.val).degree = h.1.val := by
    rw [(K p.val).degree_eq, Fin.sum_univ_one,
      (K p.val).slots_eq_univ_of_pairs_eq_zero hPairs, Finset.card_univ, Fintype.card_fin]
  have hPairs' : (finiteWindowGroupedCut p.val.1 p.val.2).pairs = 0 := hPairs
  have hDegree' : (finiteWindowGroupedCut p.val.1 p.val.2).degree = h.1.val := hDegree
  have hTree : (Nat.card (JetKernelOneStepAssignedWickTrees
      (fun i : Fin 1 => (p.val.1 i).1.val-((K p.val).slots i).card)) : ℝ≥0∞) ≤ 1 := by
    exact_mod_cast assignedWickTrees_one_card_le _
  have hPrice : c p ≤ ENNReal.ofReal (1/R^2) * M (Q h) *
      ENNReal.ofReal ((Real.sqrt R)^h.1.val * R^(d+m)) * ENNReal.ofReal (a^h.1.val) := by
    unfold c finiteWindowGroupedRetainedPrice finiteWindowRetainedCutPrice finiteWindowRetainedCutFactor
    simp only [Fin.sum_univ_one, Fin.prod_univ_one, Nat.cast_zero, zero_add, inv_one,
      Nat.factorial_zero, Nat.cast_one, mul_one, enorm_one, one_mul, pow_zero, Nat.zero_mul,
      div_one, Nat.sub_zero]
    refine (mul_le_mul' le_rfl (mul_le_mul' hTree le_rfl)).trans_eq ?_
    simp only [one_mul, Nat.mul_zero, pow_zero, div_one, hPairs', hDegree', mul_one]
    change (ENNReal.ofReal (R^m/R^2) *
      (∏ k : Fin 1, M (finiteWindowAllocatedInputIndex col alloc k (p.val.1 k))) *
      ENNReal.ofReal ((Real.sqrt R)^(∑ k : Fin 1, (p.val.1 k).1.val) *
        R^(∑ k : Fin 1, ordinaryJetOrder (selectedPlaneDirections ∘ (p.val.1 k).2)))) *
      ENNReal.ofReal (a^h.1.val) = _
    rw [Fin.prod_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    have hCoef :
        ENNReal.ofReal (R^m/R^2) * ENNReal.ofReal ((Real.sqrt R)^h.1.val * R^d) =
        ENNReal.ofReal (1/R^2) * ENNReal.ofReal ((Real.sqrt R)^h.1.val * R^(d+m)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [pow_add]
      ring
    change (ENNReal.ofReal (R^m/R^2) * M (Q h) *
      ENNReal.ofReal ((Real.sqrt R)^h.1.val * R^d)) * ENNReal.ofReal (a^h.1.val) = _
    rw [mul_right_comm (ENNReal.ofReal (R^m/R^2)),hCoef]
    ac_rfl
  have hWeight : ENNReal.ofReal (a^h.1.val) ≤ ENNReal.ofReal (A^h.1.val) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha haA _)
  have hq : finiteWindowAllocationDegree alloc 0 = m := by
    let e : {s : Fin m // alloc s = 0} ≃ Fin m :=
      { toFun := Subtype.val
        invFun := fun s => ⟨s, Subsingleton.elim _ _⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa only [finiteWindowAllocationDegree, Fintype.card_fin] using Fintype.card_congr e
  let W := A^h.1.val * (Real.sqrt R)^h.1.val * R^(d+m) / R^2
  have hActivity : envelopeActivity A δ j M (Q h) =
      ENNReal.ofReal (W * δ^m / m.factorial) * M (Q h) := by
    simp only [Q, finiteWindowAllocatedInputIndex, envelopeActivity, hq, W, d, R, ordinaryJetOrder,
      Function.comp_apply, h.1.property.1, h.1.property.2, hm, and_self, ite_true, mul_pow]
    rfl
  have hFactor : (ENNReal.ofReal δ)^m * ENNReal.ofReal W =
      ENNReal.ofReal (m.factorial : ℝ) * ENNReal.ofReal (W * δ^m / m.factorial) := by
    rw [← ENNReal.ofReal_pow hδ, ← ENNReal.ofReal_mul (pow_nonneg hδ _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    have hf : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp <;> ring
  have hA : 0 ≤ A := ha.trans haA
  have hR : 0 < R := by dsimp [R]; positivity
  have hRaw : c p ≤ ENNReal.ofReal W * M (Q h) := by
    refine hPrice.trans ((mul_le_mul' le_rfl hWeight).trans_eq ?_)
    calc
      _ = ((ENNReal.ofReal (1/R^2) * ENNReal.ofReal ((Real.sqrt R)^h.1.val * R^(d+m))) *
            ENNReal.ofReal (A^h.1.val)) * M (Q h) := by ac_rfl
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        dsimp only [W]
        ring
  calc
    (ENNReal.ofReal δ)^m * c p ≤ (ENNReal.ofReal δ)^m * (ENNReal.ofReal W * M (Q h)) :=
      mul_le_mul' le_rfl hRaw
    _ = ENNReal.ofReal (m.factorial : ℝ) * envelopeActivity A δ j M (Q h) := by
      rw [← mul_assoc, hFactor, mul_assoc, hActivity]

/-- The retained cut price is summable before the ordered allocation, the
cutoff and either ratio is chosen. The unary order includes the full
uncontracted carry and the connected estimate includes both marks. -/
theorem finiteWindowGroupedRetainedPrice_full_series_lt_top
    {m : ℕ} (hm : m ≤ 2) (j : ℕ) (a A B Γ δ : ℝ)
    (ha : 0 ≤ a) (hA : 0 < A) (hB : 0 ≤ B) (hΓ : 1 ≤ Γ) (hδ : 0 < δ)
    (hUnary : a + A/4 ≤ A) (hGram : Γ ≤ (A/4)^2) (hConnected : a + 4*Real.sqrt Γ ≤ A)
    (M : PlaneInputIndex → ℝ≥0∞) (col : Fin m → Fin 3) :
    let E := ∑' q, envelopeActivity A δ j M q
    let t := ENNReal.ofReal (2*(B/Γ))
    E < ⊤ → t * (2*E) ≤ (2 : ℝ≥0∞)⁻¹ →
    (∑' p : Σ r : ℕ, (Fin m → Fin (r+1)) × FiniteWindowGroupedCutIndex r,
      finiteWindowGroupedRetainedPrice j a B Γ M col p.2.1 p.2.2.1 p.2.2.2) < ⊤ := by
  intro E t hE hSmall
  have hδ₀ : (ENNReal.ofReal δ)^m ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hδ).ne'
  have hUnaryFin (alloc : Fin m → Fin 1) :
      (∑' p : FiniteWindowGroupedCutIndex 0, finiteWindowGroupedRetainedPrice j a B Γ M col alloc p.1 p.2) < ⊤ := by
    let price (p : FiniteWindowGroupedCutIndex 0) := finiteWindowGroupedRetainedPrice j a B Γ M col alloc p.1 p.2
    let n (p : FiniteWindowGroupedCutIndex 0) := (finiteWindowGroupedCut p.1 p.2).pairs
    let carry (p : FiniteWindowGroupedCutIndex 0) := if n p = 0 then price p else 0
    let contract (p : FiniteWindowGroupedCutIndex 0) := if 0 < n p then price p else 0
    have hSplit (p : FiniteWindowGroupedCutIndex 0) : price p = carry p + contract p := by
      rcases Nat.eq_zero_or_pos (n p) with h | h
      · simp [carry,contract,h]
      · simp [carry,contract,h,h.ne']
    have hCarry := finiteWindowGroupedRetainedPrice_uncontracted_sourceWeight_le hm j a A B Γ δ
      ha (by linarith) hδ.le M col alloc
    have hContract := finiteWindowGroupedRetainedPrice_properUnary_sourceWeight_le hm j a A B Γ δ
      ha hA (zero_le_one.trans hΓ) hδ.le hUnary hGram M col alloc
    have hCarryFin : (∑' p, carry p) < ⊤ := ENNReal.lt_top_of_mul_ne_top_right
      (hCarry.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE)).ne hδ₀
    have hContractFin : (∑' p, contract p) < ⊤ := ENNReal.lt_top_of_mul_ne_top_right
      (hContract.trans_lt (ENNReal.mul_lt_top (by finiteness) hE)).ne hδ₀
    change (∑' p, price p) < ⊤
    simp_rw [hSplit, ENNReal.tsum_add]
    exact ENNReal.add_lt_top.mpr ⟨hCarryFin,hContractFin⟩
  obtain ⟨C,hC,HC⟩ := finiteWindowGroupedRetainedPrice_series_le
  have hTail := HC hm j a A B Γ δ ha hB hΓ hδ.le hConnected M col
    (by simpa only [ENNReal.tsum_mul_left] using hSmall)
  have hTop : C * t * (2*E)^2 < ⊤ := by finiteness
  have hTailFin := ENNReal.lt_top_of_mul_ne_top_right
    ((hTail.trans_lt (by simpa only [ENNReal.tsum_mul_left,mul_assoc] using hTop)).ne) hδ₀
  rw [ENNReal.tsum_sigma', tsum_eq_zero_add' ENNReal.summable]
  refine ENNReal.add_lt_top.mpr ⟨?_,?_⟩
  · rw [ENNReal.tsum_prod', tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun alloc _ => hUnaryFin alloc
  · simpa only [ENNReal.tsum_prod',ENNReal.tsum_sigma',FiniteWindowGroupedCutIndex] using hTailFin

/-- The common incoming word price bounds each signed Taylor branch of
the ordinary and marked successors. The resulting summable majorant
can be used before choosing the period, the cutoff or the ratios. -/
theorem selectedFiniteWindowGroupedTrimBranchEnvelope_of_markedWordPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b)
      (j : ℕ) (κ a A ρ δ : ℝ) (M : PlaneInputIndex → ℝ≥0∞)
      {m : ℕ} (hm : m ≤ 2) (col : Fin m → Fin 3),
      let R := ((2 : ℝ)^j)⁻¹
      let I := Σ r : ℕ, (Fin m → Fin (r+1)) × FiniteWindowGroupedCutIndex r
      let K (p : I) := finiteWindowGroupedCut p.2.2.1 p.2.2.2
      let dirs (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2)
      let trim (p : I) := nativePositionTrimOfPositiveAtMostTwo (dirs p)
        (K p).degree_even (K p).degree_pos hm
      let x := ∑' q, envelopeActivity A δ j M q
      0 < κ → κ ≤ κ₀ → 0 ≤ a → 0 < A → 0 ≤ ρ → 0 < δ →
      a+A/4 ≤ A → Γ ≤ (A/4)^2 → a+4*Real.sqrt Γ ≤ A →
      (∀ q, M q < ⊤) → x < ⊤ →
      ENNReal.ofReal (2*(B/Γ))*(2*x) ≤ (2 : ℝ≥0∞)⁻¹ →
      ∃ E : NativePositionTrimFamilyLabel trim → ℝ≥0∞, (∑' p, E p) < ⊤ ∧
      ∀ (L : ℝ) (hL : 0 < L) (z ζ : ℂ) (U : SelectedPlaneWords),
        let D := packet7C3SelectedChart P i
        let T := packet7InitialRadius D/2*L
        let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
        letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
        letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
        letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) Fact.out⟩
        let Y (p : I) :=
          let keep := finiteWindowAllocationSlots p.2.1
          (K p).coefficient (selectedTorusGeometryAtRatio D z j L) 0
            (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2) keep
            (fun k => U (p.2.2.1 k).1.val (finiteWindowAllocationDegree p.2.1 k) (p.2.2.1 k).2
              (fun l => col (keep.symm ⟨k,l⟩))) (fun _ => 1) ((p.1+1 : ℂ)⁻¹)
        1 ≤ R*L → ‖z‖ ≤ 1/2 → ρ*Real.sqrt (‖ζ⁻¹‖/2) ≤ a →
        (∀ q : PlaneInputIndex, Even q.1 → 0 < q.1 → q.2.1 ≤ 2 →
          torusReceivingWordMass T κ j U q ≤ M q) →
        ∀ p : NativePositionTrimFamilyLabel trim,
          nativeJetMass T κ ρ (R/2) (R/2) ((trim p.1).directions p.2)
            (nativePositionTrimFamily trim (nativePositionTrimGeometryT T R hR) ζ Y p) ≤ E p := by
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,H⟩ := finiteWindowGroupedCut_mass_le_of_retainedPrice P
  refine ⟨B,Γ,κ₀,hB,hΓ,hκ₀,?_⟩
  intro i j κ a A ρ δ M m hm col R I K dirs trim x hκ hκcap ha hA hρ hδ hUnary hGram hConn hM hx hSmall
  let e (p : I) := finiteWindowGroupedRetainedPrice j a B Γ M col p.2.1 p.2.2.1 p.2.2.2
  let C := 4*ENNReal.ofReal (nativePositionTorusTrimCost κ)
  let E (p : NativePositionTrimFamilyLabel trim) := C*e p.1
  have he : (∑' p, e p) < ⊤ := finiteWindowGroupedRetainedPrice_full_series_lt_top hm j a A B Γ δ
    ha hA hB.le hΓ hδ hUnary hGram hConn M col hx hSmall
  refine ⟨E, (finiteWindowTrimBranchPrice_tsum_le trim κ e).trans_lt
    (ENNReal.mul_lt_top (by finiteness) he), ?_⟩
  intro L hL z ζ U D T hR Y hSide hz hζ hWords p
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) Fact.out⟩
  have hMF (k : Fin (p.1.1+1)) :=
    hM (finiteWindowAllocatedInputIndex col p.1.2.1 k (p.1.2.2.1 k))
  obtain ⟨hFin,hRow⟩ := H i z κ a j L hL hκ.le hκcap hz hSide ha U M col p.1.2.1
    p.1.2.2.1 p.1.2.2.2 hMF (fun k =>
      hWords _ (p.1.2.2.1 k).1.property.1 (p.1.2.2.1 k).1.property.2 (by
        change Fintype.card {l : Fin m // p.1.2.1 l = k} ≤ 2
        exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
          (by simpa only [Fintype.card_fin] using hm)))
  letI : IsFiniteMeasure (Y p.1).variation := hFin
  exact finiteWindowTrimBranch_mass_le_of_pretrimPrice (K p.1).degree_pos (K p.1).degree_even
    (trim p.1) p.2 T κ ρ R a hR hκ hρ ζ hζ (Y p.1) (e p.1) hRow

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
