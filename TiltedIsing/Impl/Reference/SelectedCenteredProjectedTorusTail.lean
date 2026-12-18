-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusBudget
public import TiltedIsing.Impl.Reference.SelectedKineticInput
import TiltedIsing.Impl.Reference.SelectedCenteredZeroEnvelope
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum
import Mathlib.Tactic

/-! # A period-independent dominating series for the selected shell-zero words -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The exact signed contribution of one retained subset with the
centered source in block zero. The finite contact phase is kept inside
the difference. The common source normalization is external. -/
@[expose] noncomputable def nativeCenteredProjectedTorusTupleTerm
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (x : (ℝ × ℝ) × (ℝ × ℝ))
    (U : ∀ l : NativeCenteredZeroIndex,
      VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation]
    (test : (n : ℕ) → (Fin n → Bool × Bool) → (Fin n → ℝ × ℝ) → ℂ)
    {r : ℕ} (p : Fin r → NativeCenteredZeroIndex)
    (K : ∀ i : Fin (r+1), Finset (Fin ((Fin.cons 2 (nativeCenteredZeroDegree ∘ p) : Fin (r+1) → ℕ) i))) : ℂ := by
  classical
  let t := packet7InitialRadius D / 2
  let p₀ := adaptedMode L (0,0)
  let τ := sourceBilinearPhase p₀ p₀ x
  let y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ := Sum.elim
    (fun l => if l = 0 then t • x.1 else t • x.2) Fin.elim0
  let f : Fin (r+1) → ℕ := Fin.cons 2 (nativeCenteredZeroDegree ∘ p)
  let β : ∀ i, Fin (f i) → Bool × Bool :=
    Fin.cons (fun l : Fin 2 => (decide (w = 1), l = 1))
      (fun l => nativeCenteredZeroColors (p l))
  let R (v : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :
      ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ :=
    Fin.cons (VectorMeasure.dirac v 1) (fun l => U (p l))
  letI finiteRooted (v : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) (i : Fin (r+1)) :
      IsFiniteMeasure (R v i).variation := by
    refine Fin.cases (motive := fun i => IsFiniteMeasure (R v i).variation) ?_ (fun k => ?_) i
    · change IsFiniteMeasure (VectorMeasure.dirac v (1 : ℂ)).variation
      infer_instance
    · change IsFiniteMeasure (U (p k)).variation
      infer_instance
  exact nativeCenteredProjectedTorusSubsetPair D g 0 L 0 β (R y) K test -
    τ * nativeCenteredProjectedTorusSubsetPair D g 0 L 0 β (R 0) K test

/-- The absolute sum of the signed retained contributions on one
ordinary word tuple. -/
@[expose] noncomputable def nativeCenteredProjectedTorusTupleMass
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (x : (ℝ × ℝ) × (ℝ × ℝ))
    (U : ∀ l : NativeCenteredZeroIndex,
      VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation]
    (test : (n : ℕ) → (Fin n → Bool × Bool) → (Fin n → ℝ × ℝ) → ℂ)
    {r : ℕ} (p : Fin r → NativeCenteredZeroIndex) : ℝ≥0∞ := by
  classical
  exact ∑ K, ‖nativeCenteredProjectedTorusTupleTerm D g w L x U test p K‖ₑ

private theorem selectedCenteredZero_projectedTorusTupleMass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ : ℝ, 0 < B ∧ 1 ≤ Γ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let t := c/2
      ‖nativeStepRatio D g 0‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L → ‖adaptedMode L (0,0)‖ ≤ c →
      ∀ [Fact (0 < t*L)]
        (U : ∀ l : NativeCenteredZeroIndex,
          VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        [∀ l, IsFiniteMeasure (U l).variation],
        ∀ ρ : ℝ, 1 ≤ ρ → ∀ a : ℝ, 0 ≤ a → a + 4 * Real.sqrt Γ ≤ ρ →
        ∀ (w : ℤˣ) (x : (ℝ × ℝ) × (ℝ × ℝ))
          (test : (n : ℕ) → (Fin n → Bool × Bool) → (Fin n → ℝ × ℝ) → ℂ),
          (∀ n γ, Measurable (test n γ)) → (∀ n γ y, ‖test n γ y‖ ≤ a^n) →
        ∀ (n : ℕ) (p : Fin (n+1) → NativeCenteredZeroIndex),
          nativeCenteredProjectedTorusTupleMass D g w L x U test p ≤
            2 * ENNReal.ofReal (ρ^2) *
              ENNReal.ofReal ((n.factorial : ℝ) / 4^(n+2) * (B/Γ)^(n+1)) *
              ∏ l, ENNReal.ofReal (ρ^nativeCenteredZeroDegree (p l)) * (U (p l)).variation univ := by
  classical
  obtain ⟨B,Γ,hB,hΓ,H⟩ := selectedCenteredZero_projectedTorusSubsetSum_le P
  refine ⟨B,Γ,hB,hΓ,?_⟩
  intro i g D c t hz L hL hp _ U _ ρ hρ a ha hreserve w x test hTest hTestNorm n p
  let f : Fin (n+2) → ℕ := Fin.cons 2 (nativeCenteredZeroDegree ∘ p)
  let β : ∀ i, Fin (f i) → Bool × Bool :=
    Fin.cons (fun l : Fin 2 => (decide (w = 1), l = 1)) (fun l => nativeCenteredZeroColors (p l))
  let R (v : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :
      ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ :=
    Fin.cons (VectorMeasure.dirac v 1) (fun l => U (p l))
  letI finiteR (v : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) (i : Fin (n+2)) :
      IsFiniteMeasure (R v i).variation := by
    refine Fin.cases (motive := fun i => IsFiniteMeasure (R v i).variation) ?_ (fun k => ?_) i
    · change IsFiniteMeasure (VectorMeasure.dirac v (1 : ℂ)).variation
      infer_instance
    · change IsFiniteMeasure (U (p k)).variation
      infer_instance
  have hEven (j : Fin (n+2)) : Even (f j) := by
    refine Fin.cases ?_ (fun k => ?_) j
    · exact even_two
    · change Even (nativeCenteredZeroDegree (p k))
      rcases p k with v | v
      · exact v.1.property.2
      · exact even_two
  let E (l : NativeCenteredZeroIndex) :=
    ENNReal.ofReal (ρ^nativeCenteredZeroDegree l) * (U l).variation univ
  let K := (n.factorial : ℝ) / 4^(n+2) * (B/Γ)^(n+1)
  let J := ENNReal.ofReal (ρ^2) * ENNReal.ofReal K * ∏ l, E (p l)
  have hJ (v : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :
      (∑ k : (∀ i, Finset (Fin (f i))),
        ‖nativeCenteredProjectedTorusSubsetPair D g 0 L 0 β (R v) k test‖ₑ) ≤ J := by
    have hh := H i g hz hL hp (Nat.succ_pos n) f hEven β 0 (R v)
      a ρ ha hreserve test hTest hTestNorm
    have hdeg : (∑ j, f j) = 2 + ∑ l, nativeCenteredZeroDegree (p l) := by
      rw [Fin.sum_univ_succ]
      rfl
    have hmass : (∏ j, (R v j).variation univ) = ∏ l, (U (p l)).variation univ := by
      rw [Fin.prod_univ_succ]
      change (VectorMeasure.dirac v (1 : ℂ)).variation univ * _ = _
      have hroot : (VectorMeasure.dirac v (1 : ℂ)).variation univ = 1 := by
        simp [VectorMeasure.variation_dirac]
      rw [hroot, one_mul]
      apply Finset.prod_congr rfl
      intro l _
      rfl
    refine hh.trans_eq ?_
    rw [hmass, hdeg, show n+1+1-2 = n by omega]
    change (∏ l, (U (p l)).variation univ) *
      ENNReal.ofReal (K * ρ^(2 + ∑ l, nativeCenteredZeroDegree (p l))) = J
    rw [pow_add ρ, ENNReal.ofReal_mul (show 0 ≤ K by dsimp only [K]; positivity),
      ENNReal.ofReal_mul (sq_nonneg ρ), ← Finset.prod_pow_eq_pow_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => pow_nonneg (zero_le_one.trans hρ) _)]
    dsimp only [J, E]
    rw [Finset.prod_mul_distrib]
    ac_rfl
  let y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ :=
    Sum.elim (fun l => if l = 0 then t • x.1 else t • x.2) Fin.elim0
  let τ := sourceBilinearPhase (adaptedMode L (0,0)) (adaptedMode L (0,0)) x
  have hτ : ‖τ‖ₑ = 1 := by
    rw [← ofReal_norm]
    dsimp only [τ, sourceBilinearPhase]
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one]
  have hsplit : nativeCenteredProjectedTorusTupleMass D g w L x U test p ≤ J + J := by
    let P₁ (k : ∀ i, Finset (Fin (f i))) :=
      nativeCenteredProjectedTorusSubsetPair D g 0 L 0 β (R y) k test
    let P₀ (k : ∀ i, Finset (Fin (f i))) :=
      nativeCenteredProjectedTorusSubsetPair D g 0 L 0 β (R 0) k test
    change (∑ k, ‖P₁ k - τ * P₀ k‖ₑ) ≤ J + J
    calc
      _ ≤ ∑ k, (‖P₁ k‖ₑ + ‖P₀ k‖ₑ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hk : ‖P₁ k - τ * P₀ k‖ₑ ≤ ‖P₁ k‖ₑ + ‖τ * P₀ k‖ₑ := enorm_sub_le
        simpa only [enorm_mul, hτ, one_mul] using hk
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (hJ y) (hJ 0)
  refine hsplit.trans_eq ?_
  rw [← two_mul]
  dsimp only [J, K, E]
  ac_rfl

/-- On a selected complex disc the full finite-period sum for the
normalized relative tests has a single summable majorant over the
actual incoming coefficient indices and ordinary arities. The bound
uses the exact finite contact phase and is uniform in the atom's
displacement. -/
theorem selectedCenteredZero_projectedTorusTail
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (a : ℝ) (ha : 1 ≤ a) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let t := c/2
      let z := nativeStepRatio D g 0
      let Q := packet7C3Parameters D
      let A : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
      ∃ (U : ℝ → ∀ l : NativeCenteredZeroIndex,
          VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (V : ∀ l : NativeCenteredZeroIndex,
          VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (M : (n : ℕ) → (Fin (n+1) → NativeCenteredZeroIndex) → ℝ≥0∞),
        (∀ L l, IsFiniteMeasure (U L l).variation) ∧
        (∀ l, IsFiniteMeasure (V l).variation) ∧
        (∀ l, Filter.Tendsto (fun L => VectorMeasure.etvDist (U L l) (V l))
           Filter.atTop (nhds 0)) ∧
        (∀ (L : ℝ) (hL : 0 < L) (hSide : 1 ≤ t*L),
          let T := t*L
          letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
          let B l := nativeCenteredPairedWord c L T A (nativeCenteredZeroColors l) (U L l)
          (∀ u, Summable (fun l => ‖(TwoBlock.basis _).coord u (B l)‖)) ∧
          (∀ u, HasSum (fun l => (TwoBlock.basis _).coord u (B l))
            ((TwoBlock.basis _).coord u (nativeCenteredPositionInput D g L 0)))) ∧
        (∀ n, (∑' p, M n p) ≤ ENNReal.ofReal (C*‖g‖) * (2 : ℝ≥0∞)⁻¹ ^ n) ∧
        (∀ (L : ℝ) (hL : 0 < L) (hSide : 1 ≤ t*L) (_hp : ‖adaptedMode L (0,0)‖ ≤ c),
          letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hSide⟩
          ∀ [∀ l, IsFiniteMeasure (U L l).variation],
          ∀ (w : ℤˣ) (x : (ℝ × ℝ) × (ℝ × ℝ))
            (test : (n : ℕ) → (Fin n → Bool × Bool) → (Fin n → ℝ × ℝ) → ℂ),
          (∀ n γ, Measurable (test n γ)) → (∀ n γ y, ‖test n γ y‖ ≤ a^n) →
          ∀ (n : ℕ) (p : Fin (n+1) → NativeCenteredZeroIndex),
          ENNReal.ofReal ((↑(n+1).factorial : ℝ)⁻¹) *
            nativeCenteredProjectedTorusTupleMass D g w L x (U L) test p ≤ M n p) := by
  classical
  obtain ⟨B,Γ,hB,hΓ,H⟩ := selectedCenteredZero_projectedTorusTupleMass_le P
  let ρ := a + 4 * Real.sqrt Γ
  have hρ : 1 ≤ ρ := ha.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨d,C,κ,hd,hC,hκ,hU⟩ := selectedCenteredZeroInput_weightedMeasureLimit P ρ hρ
  obtain ⟨dz,Cz,hdz,hCz,hz⟩ := selectedNativeUV_kinetic_le P
  let θ := B/Γ
  have hθ : 0 < θ := div_pos hB (zero_lt_one.trans_le hΓ)
  let δ := min (min d dz) (12*θ*C)⁻¹
  let C' := 2*ρ^2*θ*(6*C)
  refine ⟨δ,C',lt_min (lt_min hd hdz) (inv_pos.mpr (by positivity)),by positivity,?_⟩
  intro i g hg D c t z Q A
  have hgd : ‖g‖ < d := hg.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hgz : ‖g‖ < dz := hg.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨U,V,hFinite,hPlane,hLim,hReconstruct,hEnvelope⟩ := hU i g hgd
  let E (l : NativeCenteredZeroIndex) := ENNReal.ofReal (C*‖g‖) * match l with
    | .inl p => (8 : ℝ≥0∞)⁻¹ ^ p.1.val * (2 : ℝ≥0∞)⁻¹ ^ p.2.1
    | .inr _ => 1
  let m := ENNReal.ofReal (6*C*‖g‖)
  let K (n : ℕ) : ℝ := ((n.factorial : ℝ) / 4^(n+2)) * θ^(n+1)
  let M (n : ℕ) (p : Fin (n+1) → NativeCenteredZeroIndex) :=
    ENNReal.ofReal ((↑(n+1).factorial : ℝ)⁻¹) *
      (2 * ENNReal.ofReal (ρ^2) * ENNReal.ofReal (K n) * ∏ l, E (p l))
  have hE : (∑' l, E l) ≤ m := by
    refine (nativeCenteredZeroEnvelope_tsum_le (C*‖g‖)).trans_eq ?_
    rw [← show ENNReal.ofReal (6 : ℝ) = 6 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hsmall : ENNReal.ofReal θ * m ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_mul hθ.le, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hh := hg.trans_le (min_le_right _ _)
    rw [inv_eq_one_div, lt_div_iff₀ (by positivity : 0 < 12*θ*C)] at hh
    nlinarith
  have hfactor (n : ℕ) :
      ENNReal.ofReal ((↑(n+1).factorial : ℝ)⁻¹) * ENNReal.ofReal (K n) ≤ (ENNReal.ofReal θ)^(n+1) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow hθ.le]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_mul_le_iff₀ (by positivity)]
    have hn : (n.factorial : ℝ) ≤ (n+1).factorial := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    exact mul_le_mul_of_nonneg_right
      ((div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans hn) (by positivity)
  refine ⟨U,V,M,hFinite,hPlane,hLim,?_,?_,?_⟩
  · intro L hL hSide
    have h := (hReconstruct L hL hSide).2
    exact h
  · intro n
    have hunit : 2 * ENNReal.ofReal (ρ^2) * (ENNReal.ofReal θ * m) =
        ENNReal.ofReal (C'*‖g‖) := by
      rw [← show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
      simp only [m, ← ENNReal.ofReal_mul (by positivity : 0 ≤ θ),
        ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*ρ^2)]
      congr 1
      dsimp only [C']
      ring
    unfold M
    simp_rw [ENNReal.tsum_mul_left]
    rw [tsum_pi_product (fun _ : Fin (n+1) => E), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    let z := ENNReal.ofReal ((↑(n+1).factorial : ℝ)⁻¹)
    let c₀ := 2 * ENNReal.ofReal (ρ^2)
    let θ' := ENNReal.ofReal θ
    calc
      _ = c₀ * ((z * ENNReal.ofReal (K n)) * (∑' l, E l)^(n+1)) := by
        dsimp only [c₀, z]
        ac_rfl
      _ ≤ c₀ * (θ'^(n+1) * m^(n+1)) :=
        mul_le_mul' le_rfl (mul_le_mul' (hfactor n) (pow_le_pow_left' hE _))
      _ = (c₀ * (θ' * m)) * (θ' * m)^n := by
        rw [← mul_pow, pow_succ' (θ' * m), ← mul_assoc]
      _ ≤ _ := by
        rw [show c₀ * (θ' * m) = _ from hunit]
        exact mul_le_mul' le_rfl (pow_le_pow_left' hsmall _)
  · intro L hL hSide hp _ w x test hTest hTestNorm n p
    letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hSide⟩
    have hweighted (l : NativeCenteredZeroIndex) :
        ENNReal.ofReal (ρ^nativeCenteredZeroDegree l) * (U L l).variation univ ≤ E l := by
      have hdeg : 0 < nativeCenteredZeroDegree l := by
        rcases l with v | v
        · exact zero_lt_two.trans_le v.1.property.1
        · exact zero_lt_two
      letI : Nonempty (Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) := ⟨.inl ⟨0, hdeg⟩⟩
      apply le_trans _ (hEnvelope L hSide l)
      apply mul_le_mul' le_rfl
      rw [← lintegral_one]
      exact lintegral_mono (referenceUV_torusSteinerWeight_one_le _ κ hκ.le)
    refine (mul_le_mul' le_rfl (H i g (hz i g hgz).2.1 hL hp (U L)
      ρ hρ a (zero_le_one.trans ha) le_rfl w x test hTest hTestNorm n p)).trans ?_
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (Finset.prod_le_prod (fun _ _ => hweighted _)))

end TiltedIsing.Impl.Reference.Packet7R1
