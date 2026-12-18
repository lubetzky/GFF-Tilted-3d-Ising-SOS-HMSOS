-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellUnaryBlock
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellAritySum
import all TiltedIsing.Impl.RG.ReferenceUVTorusSelfShellNorm
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientParity

/-! # Weighted unary shell bound for the transported C.3 coefficients -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The balanced bare selections leave even field degree. -/
theorem nativeUVC3TopCoefficient_eq_zero_of_odd {q f : ℕ}
    (hf : Odd f) (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (h M r : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    nativeUVC3TopCoefficient L width hL hw top h M r χ α j = 0 := by
  have : IsEmpty {s // s ∈ referenceUV_bareSelections r q f} :=
    ⟨fun s => (Nat.not_even_iff_odd.mpr hf) (referenceUV_bareSelection_even s)⟩
  simp [nativeUVC3TopCoefficient, referenceUV_symmetrizeCoefficient, nativeUVC3TopOrderedCoefficient]

/-- Raw input mass, summed over the chiralities and kinds at a fixed
fermion degree and source order. The norm incorporates the input
degree weight later. -/
@[expose] noncomputable def nativeUVC3TopInputVariation
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (M h : ℕ) (δ : ℝ) (r q f : ℕ) : ℝ≥0∞ :=
  if hj : 0 < f+q then
    ∑ χ : Fin q → Bool, ∑ β : Fin f → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
      (nativeUVC3TopCoefficient L width hL hw top h M r χ β
        (finSumFinEquiv.symm ⟨0,hj⟩)).variation
  else 0

/-- The actual single-input increment satisfies the weighted degree
estimate at fixed source and coupling order. The external sector
selection may omit any retained degrees. -/
theorem nativeUVC3TopShellSingleArity_steinerNorm_le
    {r q d : ℕ} (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top : NativeUVC3TopDilation) (M h : ℕ) (hM : h ≤ M)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω δ z ∂volume) ≤ η)
    (a A : ℝ) (ha : 0 ≤ a) (hA : 0 < A)
    (hsmall : a/A + Real.sqrt (1000*(2 : ℝ)^h)/A ≤ 4/5)
    (U : Finset (Finset (Fin (2*d))))
    (hU : Set.InjOn (Finset.card : Finset (Fin (2*d)) → ℕ) (↑U : Set (Finset (Fin (2*d)))))
    (j : ∀ u : U, Fin u.val.card ⊕ Fin q)
    (allowed : ℕ → Prop) [DecidablePred allowed]
    (hReach : ∀ f, ¬allowed f → ∀ u : U, f-u.val.card < 2) :
    let G := Real.sqrt (1000*(2 : ℝ)^h)
    (∑ u : U, ENNReal.ofReal (a^u.val.card) *
      (∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
        ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
          (nativeUVC3TopShellArityCoefficient (r := r) L hL top M ((h : ℤ)-1) h 1 (nativeUVTorusPotential L width hL hw) χ u.val α (j u) -
            nativeUVC3TopShellArityCoefficient (r := r) L hL top M h h 1 (nativeUVTorusPotential L width hL hw) χ u.val α (j u)).variation))
    ≤ ENNReal.ofReal (25 * (G/A)^2) * ∑' f, if allowed f then
      nativeUVC3TopSteinerInputMass L width hL hw top M h δ A r q f else 0 := by
  classical
  intro G
  let Z := referenceUV_incomingFamilies (r := r) (q := q)
  let P := Z.attach.filter (fun S => S.val.card = 1)
  let deg (S : P) := (firstBlockOfSingle S.val (Finset.mem_filter.mp S.property).2).val.2.val
  let W (f : ℕ) := nativeUVC3TopInputVariation L width hL hw top M h δ r q f
  let C (f e : ℕ) := if 2 ≤ f-e then (f.choose e : ℝ)*G^(f-e) else 0
  let K (S : Z) (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :=
    let lay := referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S)
    let D := nativeUVC3TopShellBlockContraction L hL top M (M+1) ((h : ℤ)-1) h
      (nativeUVTorusPotential L width hL hw) S.val lay χ u.val α -
      nativeUVC3TopShellBlockContraction L hL top M (M+1) h h
      (nativeUVTorusPotential L width hL hw) S.val lay χ u.val α
    ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L (j u) D
  let Q (S : Z) (u : U) := ∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
    ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K S u χ α).variation
  have ht (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :
      ((nativeUVC3TopShellArityCoefficient (r := r) L hL top M ((h : ℤ)-1) h 1 (nativeUVTorusPotential L width hL hw) χ u.val α (j u)) -
        (nativeUVC3TopShellArityCoefficient (r := r) L hL top M h h 1 (nativeUVTorusPotential L width hL hw) χ u.val α (j u))) =
      ∑ S ∈ P, K S u χ α := by
    unfold P K nativeUVC3TopShellArityCoefficient
    simp only [← Finset.sum_sub_distrib, ← smul_sub, ← map_sub]
    rfl
  have hterm (S : P) (u : U) : Q S.val u ≤ W (deg S) * ENNReal.ofReal (C (deg S) u.val.card) := by
    have hs : S.val.val.card = 1 := (Finset.mem_filter.mp S.property).2
    let lay := referenceUV_incomingBlockEnumeration S.val.val (referenceUV_incomingFamily_full S.val)
    have hF (i : S.val.val) : i.val.2.val = deg S := by
      let k := firstBlockOfSingle S.val hs
      have hi : i.val ∈ ({k.val} : Finset _) := by rw [← block_eq_single hs]; exact i.property
      rw [Finset.mem_singleton] at hi
      exact congrArg (fun t => t.2.val) hi
    have hO (i : S.val.val) := referenceUV_singleIncomingBlock_orders S.val.val
      (referenceUV_incomingFamily_full S.val) hs lay i
    exact nativeUVC3TopShellSingleBlock_increment_colors_le L width hL hw hL₁ top M h hM hv
      S.val.val hs lay hF (fun i => (hO i).2.1) (fun i => (hO i).2.2) u.val (j u) δ hδ η hη
  have hpush (u : U) : (∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
      ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
        (∑ S ∈ P, K S u χ α).variation) ≤ ∑ S : P, Q S.val u := by
    calc
      _ ≤ ∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool, ∑ S ∈ P,
          ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K S u χ α).variation := by
        exact Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ =>
          referenceUV_weightedVariation_finsetSum_le _ _ _
      _ = _ := by
        let T (S : Z) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :=
          ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K S u χ α).variation
        change (∑ χ, ∑ α, ∑ S ∈ P, T S χ α) = ∑ S : P, Q S.val u
        have hs (χ : Fin q → Bool) : (∑ α, ∑ S ∈ P, T S χ α) = ∑ S ∈ P, ∑ α, T S χ α :=
          Finset.sum_comm
        simp_rw [hs]
        rw [Finset.sum_comm]
        exact (Finset.sum_attach P (fun S => Q S u)).symm
  have hdegree (S : P) :
      (∑ u : U, ENNReal.ofReal (a^u.val.card) * ENNReal.ofReal (C (deg S) u.val.card)) ≤
        ENNReal.ofReal (25 * (G/A)^2) * ENNReal.ofReal (A^(deg S)) := by
    have hC (e : ℕ) : 0 ≤ C (deg S) e := by unfold C; split <;> positivity
    simp_rw [← ENNReal.ofReal_mul (pow_nonneg ha _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => mul_nonneg (pow_nonneg ha _) (hC _)),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Finset.attach_eq_univ, Finset.sum_attach U (fun u => a^u.card * C (deg S) u.card)]
    calc
      _ = ∑ e ∈ U.image Finset.card, a^e * C (deg S) e := by rw [Finset.sum_image hU]
      _ ≤ _ := referenceUV_singleInputDegreeWeight_le (deg S) (U.image Finset.card)
        a G A ha (by unfold G; positivity) hA hsmall
  have hmass (f : ℕ) : W f * ENNReal.ofReal (A^f) *
      ENNReal.ofReal (if 2 ≤ f then 1 else 0) =
      nativeUVC3TopSteinerInputMass L width hL hw top M h δ A r q f := by
    by_cases hf : Even f
    · by_cases hs : 2 ≤ f
      · have hp : 0 < f+q := by omega
        have he : 2 ≤ f ∧ Even f := ⟨hs,hf⟩
        simp only [W, nativeUVC3TopInputVariation, dite_eq_left hp,
          nativeUVC3TopSteinerInputMass, dite_eq_left he, ite_eq_left hs, ENNReal.ofReal_one, mul_one,
          mul_comm, one_mul]
      · simp [nativeUVC3TopSteinerInputMass, hs]
    · have hzero : W f = 0 := by
        unfold W nativeUVC3TopInputVariation
        split_ifs with hj
        · simp_rw [nativeUVC3TopCoefficient_eq_zero_of_odd (Nat.not_even_iff_odd.mp hf) L width hL hw top h M r _ _ _]
          simp
        · rfl
      simp [hzero, nativeUVC3TopSteinerInputMass, hf]
  -- It is enough to sum over the single-block families with two or
  -- more incoming fermions, since all other increments vanish.
  simp_rw [ht]
  calc
    _ ≤ ∑ u : U, ENNReal.ofReal (a^u.val.card) * ∑ S : P, Q S.val u :=
      Finset.sum_le_sum fun u _ => mul_le_mul' le_rfl (hpush u)
    _ = ∑ S : P, ∑ u : U, ENNReal.ofReal (a^u.val.card) * Q S.val u := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ S : P, ENNReal.ofReal (25 * (G/A)^2) * (if allowed (deg S) then
        nativeUVC3TopSteinerInputMass L width hL hw top M h δ A r q (deg S) else 0) := by
      refine Finset.sum_le_sum fun S _ => ?_
      calc
        _ ≤ ∑ u : U, ENNReal.ofReal (a^u.val.card) *
            (W (deg S) * ENNReal.ofReal (C (deg S) u.val.card)) :=
          Finset.sum_le_sum fun u _ => mul_le_mul' le_rfl (hterm S u)
        _ ≤ _ := by
          by_cases hS : allowed (deg S)
          · rw [ite_eq_left hS]
            by_cases hs : 2 ≤ deg S
            · have he := hmass (deg S)
              simp only [hs, ite_true, ENNReal.ofReal_one, mul_one] at he
              simp_rw [mul_left_comm _ (W (deg S)), ← Finset.mul_sum]
              refine (mul_le_mul' le_rfl (hdegree S)).trans_eq ?_
              rw [← he]
              ac_rfl
            · have hz (u : U) : C (deg S) u.val.card = 0 := by
                unfold C
                rw [ite_eq_right (by omega)]
              simp [hz]
          · have hz (u : U) : C (deg S) u.val.card = 0 := by
              unfold C
              rw [ite_eq_right (Nat.not_le.mpr (hReach (deg S) hS u))]
            simp [hz, hS]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul' le_rfl
      let e (S : P) : ℕ := deg S
      have hi : Function.Injective e := by
        intro S T hst
        apply Subtype.ext
        exact congrArg (fun a : {T : Z // T.val.card = 1} => a.val) (singleFamily_degree_injective
          (a₁ := ⟨S.val, (Finset.mem_filter.mp S.property).2⟩)
          (a₂ := ⟨T.val, (Finset.mem_filter.mp T.property).2⟩) hst)
      let W₀ (f : ℕ) := if allowed f then nativeUVC3TopSteinerInputMass L width hL hw top M h δ A r q f else 0
      change (∑ S : P, W₀ (e S)) ≤ ∑' f, W₀ f
      calc
        _ = ∑ f ∈ Finset.univ.image e, W₀ f := by rw [Finset.sum_image hi.injOn]
        _ ≤ _ := ENNReal.sum_le_tsum _

end TiltedIsing.Impl.Reference
