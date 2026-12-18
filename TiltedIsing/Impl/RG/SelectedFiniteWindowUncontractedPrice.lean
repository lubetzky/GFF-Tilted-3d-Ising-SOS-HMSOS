-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedUnaryPrice
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryGroupedKineticLimit
import all TiltedIsing.Impl.Reference.C3QuarticOccupiedUnaryBudget
import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedPriceSeries
import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedCutWinding

/-! # Full ordinary cut prices at the propagated degree weight -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The uncontracted singleton price uses only the incoming word
weight. Every word admits at most one cut with no contracted slots. -/
theorem finiteWindowGroupedRetainedPrice_uncontracted_le
    (j : ℕ) (a A B Γ : ℝ) (ha : 0 ≤ a) (haA : a ≤ A) (M : PlaneInputIndex → ℝ≥0∞) :
    (∑' p : FiniteWindowGroupedCutIndex 0,
      if (finiteWindowGroupedCut p.1 p.2).pairs = 0 then
        finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 p.1 p.2 else 0) ≤
      ∑' q, envelopeActivity A 1 j M q := by
  classical
  let K (p : FiniteWindowGroupedCutIndex 0) := finiteWindowGroupedCut p.1 p.2
  let I := {p : FiniteWindowGroupedCutIndex 0 // (K p).pairs = 0}
  let v (p : I) := p.val.1 0
  let Q (w : SelectedScalarInputWord) :=
    finiteWindowAllocatedInputIndex (Fin.elim0 : Fin 0 → Fin 3) (Fin.elim0 : Fin 0 → Fin 1) 0 w
  let c (p : I) := finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 p.val.1 p.val.2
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
        finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 p.1 p.2 else 0) =
      ∑' p : I, c p := by
    symm
    let F (p : FiniteWindowGroupedCutIndex 0) :=
      if (K p).pairs = 0 then
        finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 p.1 p.2 else 0
    have hF (p : I) : c p = F p.val := by simp only [F, c, p.property, ite_true]
    simp_rw [hF]
    exact tsum_subtype_eq_of_support_subset (fun p hp => by
      change (K p).pairs = 0
      by_contra h
      exact hp (if_neg h))
  change _ ≤ _
  rw [hRestrict]
  refine (ENNReal.tsum_le_tsum (g := fun p => envelopeActivity A 1 j M (Q (v p)))
    fun p => ?_).trans (ENNReal.tsum_comp_le_tsum_of_injective (hQ.comp hInj) _)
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
      ENNReal.ofReal ((Real.sqrt R)^h.1.val * R^d) * ENNReal.ofReal (a^h.1.val) := by
    unfold c finiteWindowGroupedRetainedPrice finiteWindowRetainedCutPrice finiteWindowRetainedCutFactor
    simp only [Fin.sum_univ_one, Fin.prod_univ_one, Nat.cast_zero, zero_add, inv_one,
      Nat.factorial_zero, Nat.cast_one, mul_one, enorm_one, one_mul, pow_zero, Nat.zero_mul,
      div_one, Nat.sub_zero]
    refine (mul_le_mul' le_rfl (mul_le_mul' hTree le_rfl)).trans_eq ?_
    simp only [one_mul, Nat.mul_zero, pow_zero, div_one, hPairs', hDegree', mul_one]
    change (ENNReal.ofReal (1/R^2) *
      (∏ k : Fin 1, M (finiteWindowAllocatedInputIndex Fin.elim0 Fin.elim0 k (p.val.1 k))) *
      ENNReal.ofReal ((Real.sqrt R)^(∑ k : Fin 1, (p.val.1 k).1.val) *
        R^(∑ k : Fin 1, ordinaryJetOrder (selectedPlaneDirections ∘ (p.val.1 k).2)))) *
      ENNReal.ofReal (a^h.1.val) = _
    rw [Fin.prod_univ_one, Fin.sum_univ_one, Fin.sum_univ_one] <;> rfl
  have hWeight : ENNReal.ofReal (a^h.1.val) ≤ ENNReal.ofReal (A^h.1.val) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha haA _)
  have hq : finiteWindowAllocationDegree (Fin.elim0 : Fin 0 → Fin 1) 0 = 0 := Fintype.card_eq_zero
  have hActivity : envelopeActivity A 1 j M (Q h) =
      ENNReal.ofReal (A^h.1.val * (Real.sqrt R)^h.1.val * R^d / R^2) * M (Q h) := by
    simp only [Q, finiteWindowAllocatedInputIndex, envelopeActivity, hq, d, R, ordinaryJetOrder,
      Function.comp_apply, h.1.property.1, h.1.property.2, zero_le, and_self, ite_true,
      add_zero, one_pow, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, mul_pow]
    rfl
  change c p ≤ envelopeActivity A 1 j M (Q h)
  rw [hActivity]
  refine hPrice.trans ((mul_le_mul' le_rfl hWeight).trans_eq ?_)
  have hA : 0 ≤ A := ha.trans haA
  have hR : 0 < R := by dsimp [R]; positivity
  calc
    _ = ((ENNReal.ofReal (1/R^2) * ENNReal.ofReal ((Real.sqrt R)^h.1.val * R^d)) *
          ENNReal.ofReal (A^h.1.val)) * M (Q h) := by ac_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring

/-- The full cut price at the propagated degree weight. A quarter of
that weight pays proper unary contractions, and the uncontracted
singleton retains the full weight with no combinatorial cost. -/
theorem finiteWindowGroupedOrdinaryCutPrice_series_le_of_quarterReserve :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (j : ℕ) (a A B Γ : ℝ)
      (ha : 0 ≤ a) (hA : 0 < A) (hB : 0 ≤ B) (hΓ : 1 ≤ Γ)
      (haA : a + A/4 ≤ A) (hGram : Γ ≤ (A/4)^2)
      (hConn : a + 4*Real.sqrt Γ ≤ A) (M : PlaneInputIndex → ℝ≥0∞),
      let t := ENNReal.ofReal (2*(B/Γ))
      let x := ∑' q, envelopeActivity A 1 j M q
      t*(2*x) ≤ (2 : ℝ≥0∞)⁻¹ →
      (∑' p : Σ r, FiniteWindowGroupedCutIndex r,
        finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 p.2.1 p.2.2) ≤
        2*x + C*t*(2*x)^2 := by
  obtain ⟨C,hC,H⟩ := finiteWindowGroupedRetainedPrice_series_le
  refine ⟨C,hC,?_⟩
  intro j a A B Γ ha hA hB hΓ haA hGram hConn M t x hSmall
  let price {r : ℕ} (p : FiniteWindowGroupedCutIndex r) :=
    finiteWindowGroupedRetainedPrice j a B Γ M (Fin.elim0 : Fin 0 → Fin 3) Fin.elim0 p.1 p.2
  let K (p : FiniteWindowGroupedCutIndex 0) := finiteWindowGroupedCut p.1 p.2
  have hA₀ : a ≤ A := by linarith
  have hZero := finiteWindowGroupedRetainedPrice_uncontracted_le j a A B Γ ha hA₀ M
  have hProper : (∑' p : FiniteWindowGroupedCutIndex 0,
      if 0 < (K p).pairs then price p else 0) ≤ x := by
    have hΓ₀ : 0 ≤ Γ := zero_le_one.trans hΓ
    refine (finiteWindowGroupedRetainedPrice_properUnary_le j a A B Γ ha hA
      hΓ₀ haA hGram M (Fin.elim0 : Fin 0 → Fin 3) Fin.elim0).trans ?_
    have hSmallFactor : ENNReal.ofReal (16*Γ/A^2) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_iff₀ (sq_pos_of_pos hA)).2
      nlinarith only [hGram]
    refine (mul_le_mul' hSmallFactor le_rfl).trans ?_
    rw [one_mul]
    let Q (v : SelectedScalarInputWord) := finiteWindowAllocatedInputIndex
      (Fin.elim0 : Fin 0 → Fin 3) (Fin.elim0 : Fin 0 → Fin 1) 0 v
    have hQ : Function.Injective Q := finiteWindowAllocatedInputIndex_injective _ _ _
    refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hQ (envelopeActivity A 1 j M))
    apply ENNReal.tsum_le_tsum
    intro v
    have hq : finiteWindowAllocationDegree (Fin.elim0 : Fin 0 → Fin 1) 0 = 0 :=
      Fintype.card_eq_zero
    simp only [Q, finiteWindowAllocatedInputIndex, envelopeActivity, hq, ordinaryJetOrder,
      Function.comp_apply, v.1.property.1, v.1.property.2, zero_le, and_self, ite_true,
      add_zero, one_pow, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, mul_pow]
    exact le_rfl
  have hUnary : (∑' p : FiniteWindowGroupedCutIndex 0, price p) ≤ 2*x := by
    have hSplit (p : FiniteWindowGroupedCutIndex 0) :
        price p = (if (K p).pairs = 0 then price p else 0) +
          (if 0 < (K p).pairs then price p else 0) := by
      by_cases hp : (K p).pairs = 0
      · simp [hp]
      · simp [hp, Nat.pos_of_ne_zero hp]
    refine (tsum_congr hSplit).le.trans ?_
    rw [ENNReal.tsum_add, two_mul]
    exact add_le_add hZero hProper
  have hE : t * (∑' q, 2 * envelopeActivity A 1 j M q) ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.tsum_mul_left]
    exact hSmall
  have h := H (m := 0) (by omega) j a A B Γ 1 ha hB hΓ zero_le_one hConn M Fin.elim0 hE
  have hAlloc (n : ℕ) (F : (Fin 0 → Fin (n+2)) → ℝ≥0∞) :
      (∑' b, F b) = F Fin.elim0 := by
    letI : Unique (Fin 0 → Fin (n+2)) :=
      ⟨⟨Fin.elim0⟩, fun _ => Subsingleton.elim _ _⟩
    exact (tsum_fintype F).trans (Fintype.sum_unique F)
  simp only [pow_zero, one_mul, hAlloc, ENNReal.tsum_mul_left] at h
  rw [ENNReal.tsum_sigma', tsum_eq_zero_add' ENNReal.summable]
  exact add_le_add hUnary (by simpa only [price, ENNReal.tsum_sigma', t, x] using h)

/-- Doubling the tree-line constant absorbs the number of possible
marked input slots at each order. The quarter reserve remains unchanged. -/
theorem finiteWindowGroupedOrdinaryCutPrice_counted_of_quarterReserve :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (j : ℕ) (a A B Γ : ℝ)
      (ha : 0 ≤ a) (hA : 0 < A) (hB : 0 ≤ B) (hΓ : 1 ≤ Γ)
      (haA : a + A/4 ≤ A) (hGram : Γ ≤ (A/4)^2)
      (hConn : a + 4*Real.sqrt Γ ≤ A) (M : PlaneInputIndex → ℝ≥0∞),
      let t := ENNReal.ofReal (2*(2*B/Γ))
      let x := ∑' q, envelopeActivity A 1 j M q
      t*(2*x) ≤ (2 : ℝ≥0∞)⁻¹ →
      (∑' p : Σ r, FiniteWindowGroupedCutIndex r, (p.1+1 : ℕ) *
        finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 p.2.1 p.2.2) ≤
        2*x + C*t*(2*x)^2 := by
  obtain ⟨C,hC,H⟩ := finiteWindowGroupedOrdinaryCutPrice_series_le_of_quarterReserve
  refine ⟨C,hC,?_⟩
  intro j a A B Γ ha hA hB hΓ haA hGram hConn M t x hSmall
  refine le_trans ?_ (H j a A (2*B) Γ ha hA (by positivity) hΓ haA hGram hConn M hSmall)
  apply ENNReal.tsum_le_tsum
  intro p
  let r := p.1
  let F (B' : ℝ) := finiteWindowGroupedRetainedPrice j a B' Γ M
    (Fin.elim0 : Fin 0 → Fin 3) Fin.elim0 p.2.1 p.2.2
  have hScale : F (2*B) = ENNReal.ofReal ((2 : ℝ)^r) * F B := by
    simp only [F, finiteWindowGroupedRetainedPrice, finiteWindowRetainedCutPrice,
      finiteWindowRetainedCutFactor]
    rw [show a ^ (finiteWindowGroupedCut p.2.1 p.2.2).degree * (2*B)^r *
        Γ^((finiteWindowGroupedCut p.2.1 p.2.2).pairs-r) =
        (2 : ℝ)^r * (a^(finiteWindowGroupedCut p.2.1 p.2.2).degree*B^r*
          Γ^((finiteWindowGroupedCut p.2.1 p.2.2).pairs-r)) by rw [mul_pow]; ring,
      ENNReal.ofReal_mul (by positivity)]
    ac_rfl
  change (r+1 : ℕ) * F B ≤ F (2*B)
  rw [hScale]
  apply mul_le_mul' _ le_rfl
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast r.lt_two_pow_self)

/-- The complete physical-to-plane pretrim winding price consumes only
a quarter of the incoming degree weight as reserve. The uncontracted
word, the proper unary cuts and the connected cuts are all included. -/
theorem finiteWindowGroupedOrdinaryCut_windingSeries_le_of_quarterReserve
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ B Γ C η c κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < C ∧ 0 < η ∧ η ≤ ηmax ∧ 0 < c ∧ 0 < κ₀ ∧
    ∃ C' : ℝ≥0∞, C' < ⊤ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (κ a A : ℝ) (j : ℕ)
      (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let T := packet7InitialRadius D / 2 * L
      let R := ((2 : ℝ)^j)⁻¹
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
      0 ≤ κ → κ ≤ κ₀ → ‖z‖ < 1/4 → 1 ≤ R*L → 0 ≤ a → 0 < A →
      a + A/4 ≤ A → Γ ≤ (A/4)^2 → a+4*Real.sqrt Γ ≤ A →
      ∀ (U : SelectedPlaneWords) (M : PlaneInputIndex → ℝ≥0∞),
        (∀ q, M q < ⊤) →
        (∀ (r : ℕ) (p : FiniteWindowGroupedCutIndex r) k,
          (∫⁻ x, referencePlanar_steinerWeight (κ+η) (R • x)
            ∂(U (p.1 k).1.val 0 (p.1 k).2 Fin.elim0).variation) ≤
              M (finiteWindowAllocatedInputIndex Fin.elim0 Fin.elim0 k (p.1 k))) →
        let t := ENNReal.ofReal (2*(2*B/Γ))
        let x := ∑' q, envelopeActivity A 1 j M q
        t*(2*x) ≤ (2 : ℝ≥0∞)⁻¹ →
        (∑' p : Σ r, FiniteWindowGroupedCutIndex r,
          let K := finiteWindowGroupedCut p.2.1 p.2.2
          let dirs (k : Fin (p.1+1)) := selectedPlaneDirections ∘ (p.2.1 k).2
          let νT := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio D z j L) U p.2
          let νP := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U p.2
          nativeJetMass T κ a R R (K.directions dirs) (νT-νP)) ≤
          ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*L))) *
            (ENNReal.ofReal (2+C) * (2*x + C' * t * (2*x)^2)) := by
  obtain ⟨B, Γ, C, η, c, κ₀, hB, hΓ, hC, hη, hηCap, hc, hκ₀, H⟩ :=
    finiteWindowGroupedOrdinaryCut_winding_le_of_retainedPrice P ηmax hηmax
  obtain ⟨C', hC', hPrice⟩ := finiteWindowGroupedOrdinaryCutPrice_counted_of_quarterReserve
  refine ⟨B, Γ, C, η, c, κ₀, hB, hΓ, hC, hη, hηCap, hc, hκ₀, C', hC', ?_⟩
  intro i z κ a A j L hL D T R hκ hcap hz hside ha hA haA hGram hConn U M hM hU t x hSmall
  let q := ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*L)))
  let price (p : Σ r, FiniteWindowGroupedCutIndex r) :=
    finiteWindowGroupedRetainedPrice j a B Γ M (Fin.elim0 : Fin 0 → Fin 3) Fin.elim0 p.2.1 p.2.2
  have hCount (r : ℕ) : ENNReal.ofReal (2*(r : ℝ)+C) ≤ ENNReal.ofReal (2+C)*(r+1 : ℕ) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    nlinarith only [mul_nonneg hC.le (Nat.cast_nonneg (α := ℝ) r),hC.le]
  calc
    _ ≤ ∑' p, q * (ENNReal.ofReal (2+C) * ((p.1+1 : ℕ)*price p)) := by
      refine ENNReal.tsum_le_tsum fun p => ?_
      refine (H i z κ a j L hL hκ hcap hz hside ha U M p.2 (fun _ => hM _)
        (hU p.1 p.2)).trans ?_
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2*(p.1 : ℝ)+C)]
      change ENNReal.ofReal (2*(p.1 : ℝ)+C) * q * price p ≤ _
      rw [mul_comm (ENNReal.ofReal (2*(p.1 : ℝ)+C)) q, mul_assoc q,
        ← mul_assoc (ENNReal.ofReal (2+C))]
      exact mul_le_mul' le_rfl (mul_le_mul' (hCount p.1) le_rfl)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (hPrice j a A B Γ ha hA hB.le hΓ haA hGram hConn M hSmall))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
