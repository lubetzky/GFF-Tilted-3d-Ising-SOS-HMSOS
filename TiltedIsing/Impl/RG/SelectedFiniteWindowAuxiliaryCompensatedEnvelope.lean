-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryJointBareEnvelope
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticCompensation
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryJointBareEnvelope
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum

/-! # Word prices for the compensated first kinetic order -/

public section

open MeasureTheory Filter Set
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The positive bare words and the two pinned kinetic subtraction words. -/
abbrev AuxiliaryCompensatedWord :=
  (Σ k : ℕ, ℕ × (Fin (2*(k+1)) → Bool × Bool)) ⊕ ℤˣ

/-- Exterior degree in the first compensated auxiliary shell. -/
@[expose] def auxiliaryCompensatedDegree : AuxiliaryCompensatedWord → ℕ
  | .inl p => 2*(p.1+1)
  | .inr _ => 2

/-- Ordered colours of a compensated auxiliary word. -/
@[expose] def auxiliaryCompensatedColors (p : AuxiliaryCompensatedWord) :
    Fin (auxiliaryCompensatedDegree p) → Bool × Bool :=
  match p with
  | .inl p => p.2.2
  | .inr v => fun (l : Fin 2) => (decide (v = 1), l = 0)

/-- The signed position measure in the field units of the auxiliary input. -/
@[expose] noncomputable def auxiliaryCompensatedMeasure
    (w : Window) (g T : ℝ) (z : ℂ) (p : AuxiliaryCompensatedWord) :
    VM (auxiliaryCompensatedDegree p) 0 :=
  match p with
  | .inl p =>
    let o : Slots (2*(p.1+1)) 0 := .inl ⟨0,by omega⟩
    auxiliaryPositiveBareWordFactor w.D g z p.1 p.2.1 p.2.2 •
      ((lift w (p.2.1+1) Fin.elim0 p.2.2 o).plane.map
        (fun x => (packet7InitialRadius w.D/2) • x))
  | .inr v =>
    let s := packet7InitialRadius w.D/2
    let Q := packet7C3Parameters w.D
    let a : ℂ := (Real.sqrt (s^3 * Q.sqrtDisc) : ℂ)⁻¹
    (-(1+z)⁻¹) • nativeCenteredC3KineticCoefficient Q s T 0 z a v

private theorem auxiliaryCompensatedDegree_even (p : AuxiliaryCompensatedWord) :
    Even (auxiliaryCompensatedDegree p) := by
  cases p
  · exact even_two_mul _
  · exact even_two

/-- A common word price for the positive seed and the two signed kinetic
subtractions. The sum of the prices bounds the whole tuple product, with
the kinetic words retaining the chosen upper bound on the incoming ratio. -/
theorem selectedAuxiliaryCompensatedTuples_commonEnvelope
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ A B δ : ℝ, 1 ≤ A ∧ 0 < B ∧ 0 < δ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g η : ℝ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        c/2 ∈ K → ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ < δ →
        0 ≤ η →
        ∃ M : AuxiliaryCompensatedWord → ℝ≥0∞,
          (∑' p, M p) < ⊤ ∧
          ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
            ∀ (V : {V : ℝ // 0 < V}) (z : ℂ), ‖z‖ ≤ 1/2 → ‖z‖ ≤ η →
              1 ≤ V.val → 2*Real.pi/c ≤ V.val →
              ∀ (r : ℕ) (p : Fin (r+1) → AuxiliaryCompensatedWord),
                let w : Window := ⟨D,L,hL,N⟩
                let U k := auxiliaryCompensatedMeasure w g (c/2*V.val) z (p k)
                ‖selectedAuxiliaryBareWordKineticRead D V z
                    (fun k => auxiliaryCompensatedColors (p k)) U‖ₑ ≤
                  ENNReal.ofReal (packet7C3Parameters D).sqrtDisc *
                    ENNReal.ofReal (B^r) * ∏ k, M (p k) := by
  classical
  obtain ⟨A,B,hA,hB,H⟩ := TwoRun.selectedAuxiliaryBareKineticTuple_enorm_le_atRatio P
  obtain ⟨δ,hδ,hSeed⟩ := finiteWindow_auxiliaryPositiveSeedWordEnvelope_on_compact K hK hpos A
    (zero_lt_one.trans_le hA)
  refine ⟨A,B,δ,hA,hB,hδ,?_⟩
  intro i g η D c hWidth hg hη
  obtain ⟨E,hSum,hMajor⟩ := hSeed D hWidth g hg
  let Q := packet7C3Parameters D
  obtain ⟨C,hC,hComp⟩ := nativeCenteredC3KineticCoefficient_auxiliaryPolynomialMass Q
  let m (p : AuxiliaryCompensatedWord) : ℝ≥0∞ :=
    match p with
    | .inl p => E p.1 p.2.1
    | .inr _ => ENNReal.ofReal (A^2) * 2 * ENNReal.ofReal (C*η)
  have hSumM : (∑' p, m p) < ⊤ := by
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    apply ENNReal.add_lt_top.mpr
    constructor
    · refine lt_of_le_of_lt ?_ hSum
      rw [ENNReal.tsum_sigma']
      refine ENNReal.tsum_le_tsum fun k => ?_
      rw [ENNReal.tsum_prod']
      simp only [m, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      norm_num only [Nat.reduceMul, Nat.cast_ofNat]
      rw [pow_mul, show (4 : ℝ≥0∞)^2 = 16 by norm_num, ENNReal.tsum_mul_left]
    · rw [tsum_fintype]
      exact ENNReal.sum_lt_top.mpr fun _ _ =>
        ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num))
          ENNReal.ofReal_lt_top
  refine ⟨m,hSumM,?_⟩
  filter_upwards [hMajor,eventually_ge_atTop (1 : ℝ)] with L hL' hLarge
  intro hL
  filter_upwards [hL' hL] with N hN V z hz hzη hV hSize r p w U
  let T := c/2*V.val
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) V.property⟩
  have hzInv : ‖(1+z)⁻¹‖ ≤ 2 := (norm_inv_one_add_le z hz).trans (by linarith)
  have hWord (q : AuxiliaryCompensatedWord) :
      ENNReal.ofReal (A^(auxiliaryCompensatedDegree q)) *
        (∫⁻ x, referenceUV_torusSteinerWeight T 0 x ∂(auxiliaryCompensatedMeasure w g T z q).variation)
        ≤ m q := by
    cases q with
    | inl q =>
      let o : Slots (2*(q.1+1)) 0 := .inl ⟨0,by omega⟩
      simp only [auxiliaryCompensatedDegree, auxiliaryCompensatedMeasure, m]
      change ENNReal.ofReal (A^(2*(q.1+1))) *
        (∫⁻ x, referenceUV_torusSteinerWeight T 0 x
          ∂((auxiliaryPositiveBareWordFactor D g z q.1 q.2.1 q.2.2) •
            (lift w (q.2.1+1) Fin.elim0 q.2.2 o).plane.map (fun x => (c/2) • x)).variation) ≤ _
      rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
        ← enorm_eq_nnnorm, ← ofReal_norm, auxiliaryPositiveBareWordFactor_norm,
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      simpa only [mul_assoc] using hN q.1 q.2.1 q.2.2 o T z hzInv
    | inr v =>
      simp only [auxiliaryCompensatedDegree, auxiliaryCompensatedMeasure, m]
      have hInv : ‖(1+z)⁻¹‖ₑ ≤ 2 := by
        rw [← ofReal_norm, ← ENNReal.ofReal_ofNat]
        exact ENNReal.ofReal_le_ofReal hzInv
      exact (mul_le_mul' le_rfl (hComp Q rfl (c/2) T (packet7InitialRadius_half_pos D) z v)).trans
        ((mul_le_mul' le_rfl (mul_le_mul' hInv
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hzη hC.le)))).trans_eq
            (mul_assoc _ _ _).symm)
  have hFin (k : Fin (r+1)) :
      (∫⁻ x, referenceUV_torusSteinerWeight T 0 x ∂(U k).variation) < ⊤ := by
    have Hk := (hWord (p k)).trans_lt (lt_top_iff_ne_top.mpr
      (ENNReal.ne_top_of_tsum_ne_top hSumM.ne (p k)))
    exact lt_top_iff_ne_top.mpr (fun he => by
      change (∫⁻ x, referenceUV_torusSteinerWeight T 0 x
        ∂(auxiliaryCompensatedMeasure w g T z (p k)).variation) = ⊤ at he
      rw [he,
        ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr
          (pow_pos (zero_lt_one.trans_le hA) _))] at Hk
      exact (lt_irrefl _ Hk))
  letI : ∀ k, IsFiniteMeasure (U k).variation := fun k => ⟨by
    letI : Nonempty (Slots (auxiliaryCompensatedDegree (p k)) 0) := ⟨.inl ⟨0,by
      cases h : p k <;> simp [auxiliaryCompensatedDegree]⟩⟩
    rw [← lintegral_one]
    exact ((lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le T 0 le_rfl x).trans_lt
      (hFin k))⟩
  exact (H i z V.val V.property hz hV hSize (fun k => auxiliaryCompensatedDegree_even (p k))
    (fun k => auxiliaryCompensatedColors (p k)) U hFin).trans
      (mul_le_mul' le_rfl (Finset.prod_le_prod' fun k _ => hWord (p k)))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
