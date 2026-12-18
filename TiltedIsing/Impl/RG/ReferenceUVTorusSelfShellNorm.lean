-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellCarryAssembly
import TiltedIsing.Impl.RG.ReferenceUVTorusShellSingleVariation
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellArityDifferenceNorm
import Mathlib.Tactic

/-! # Single-input shell estimates at fixed joint order -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- A one-block family covering the bare labels has exactly the
original coupling and source orders. -/
theorem referenceUV_singleIncomingBlock_orders
    {r q B : ℕ} (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B))
    (hfull : referenceUV_fullIncomingFamily S) (hS : S.card = 1)
    (layout : ReferenceUVIncomingBlockEnumeration S) (i : S) :
    i.val.1.val = Finset.univ ∧ layout.couplingOrder i = r ∧ layout.sourceOrder i = q := by
  classical
  haveI : Unique S := {
    default := i
    uniq := fun j => by
      obtain ⟨A,hA⟩ := Finset.card_eq_one.mp hS
      have hj : j.val ∈ ({A} : Finset _) := by rw [← hA]; exact j.property
      have hi : i.val ∈ ({A} : Finset _) := by rw [← hA]; exact i.property
      exact Subtype.ext ((Finset.mem_singleton.mp hj).trans (Finset.mem_singleton.mp hi).symm) }
  have hi : i.val.1.val = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro l
    have hcard := referenceUV_incomingBlocks_filter_card_eq_one S hfull l
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hcard
    have hm : a ∈ S.filter (fun j => l ∈ j.1.val) := by
      rw [ha]
      exact Finset.mem_singleton_self _
    let j : S := ⟨a, (Finset.mem_filter.mp hm).1⟩
    exact (Subsingleton.elim j i) ▸ (Finset.mem_filter.mp hm).2
  have hq : layout.sourceOrder i = q := by
    let e : (Σ j : S, Fin (layout.sourceOrder j)) ≃ Fin (layout.sourceOrder i) :=
      { toFun := fun x => Fin.cast (congrArg layout.sourceOrder (Subsingleton.elim x.1 i)) x.2
        invFun := fun x => ⟨i,x⟩
        left_inv := by
          rintro ⟨j,x⟩
          have hj : j = i := Subsingleton.elim _ _
          subst j
          rfl
        right_inv := fun _ => rfl }
    have he := Fintype.card_congr (layout.sourceSlots.trans e)
    simpa only [Fintype.card_fin] using he.symm
  have hrq := congrArg Finset.card (layout.labels_eq i)
  rw [hi, Finset.card_map, Finset.card_univ, Fintype.card_fin,
    Finset.card_univ, Fintype.card_fin, hq] at hrq
  exact ⟨hi, by omega,hq⟩
/-- Sum the single-input estimate over any finite set of retained
degrees, with a reserve for at least one contracted pair. -/
theorem referenceUV_singleInputDegreeWeight_le
    (f : ℕ) (E : Finset ℕ) (a G A : ℝ)
    (ha : 0 ≤ a) (hG : 0 ≤ G) (hA : 0 < A)
    (hsmall : a/A + G/A ≤ 4/5) :
    (∑ e ∈ E, a^e * (if 2 ≤ f-e then (f.choose e : ℝ)*G^(f-e) else 0)) ≤
      (25 * (G/A)^2) * A^f := by
  classical
  simp_rw [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  by_cases hf : 2 ≤ f
  swap
  · have hE : E.filter (fun e => 2 ≤ f-e) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have hpos := (Finset.mem_filter.mp he).2
      omega
    rw [hE, Finset.sum_empty]
    positivity
  obtain ⟨m,hm⟩ : ∃ m, f = m+2 := ⟨f-2, by omega⟩
  subst f
  let C (e : ℕ) := a^e * ((m+2).choose e : ℝ) * G^(m+2-e)
  have hC : ∀ e, 0 ≤ C e := fun e => by unfold C; positivity
  simp_rw [← mul_assoc]
  calc
    _ ≤ ∑ e ∈ Finset.range (m+1), C e := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro e he
        have hh := (Finset.mem_filter.mp he).2
        exact Finset.mem_range.mpr (by omega)
      · intro e _ _
        exact hC e
    _ = ∑ i ∈ Finset.range (m+1), ((m+2).choose (i+2) : ℝ) * a^(m-i) * G^(i+2) := by
      rw [← Finset.sum_range_reflect C (m+1)]
      apply Finset.sum_congr rfl
      intro i hi
      have hit := Finset.mem_range.mp hi
      have h₁ : m+1-1-i = m-i := by omega
      have h₂ : m+2-(m-i) = i+2 := by omega
      unfold C
      rw [h₁, h₂, ← Nat.choose_symm (show m-i ≤ m+2 by omega), h₂]
      ring
    _ = A^(m+2) * ∑ i ∈ Finset.range (m+1),
        ((m+2).choose (i+2) : ℝ) * (a/A)^(m-i) * (G/A)^(i+2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have he : m-i+(i+2) = m+2 := by have hit := Finset.mem_range.mp hi; omega
      have hpow : A^(m+2) = A^(m-i)*A^(i+2) := by rw [← pow_add, he]
      rw [div_pow, div_pow, hpow]
      field_simp
    _ ≤ _ := by
      rw [mul_comm (25 * (G/A)^2)]
      exact mul_le_mul_of_nonneg_left (referenceUV_linearShell_pairReserve_le m _ _
        (div_nonneg ha hA.le) (div_nonneg hG hA.le) hsmall) (pow_nonneg hA.le _)

/-- Raw input mass, summed over the chiralities and kinds at a fixed
fermion degree and source order. The norm incorporates the input
degree weight later. -/
@[expose] noncomputable def referenceUV_torusInputVariation
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (δ : ℝ) (r q f : ℕ) : ℝ≥0∞ :=
  if hj : 0 < f+q then
    ∑ χ : Fin q → Bool, ∑ β : Fin f → Bool × Bool, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
      (referenceUV_torusCoefficient (r := r) L hL v χ β M h n
        (finSumFinEquiv.symm ⟨0,hj⟩)).variation
  else 0

private noncomputable def firstBlockOfSingle {r q : ℕ}
    (S : referenceUV_incomingFamilies (r := r) (q := q)) (hS : S.val.card = 1) : S.val := by
  classical
  have hp : S.val.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨Classical.choose hp, Classical.choose_spec hp⟩

private theorem block_eq_single {r q : ℕ}
    {S : referenceUV_incomingFamilies (r := r) (q := q)} (hS : S.val.card = 1) :
    S.val = {(firstBlockOfSingle S hS).val} := by
  classical
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hS
  let i := firstBlockOfSingle S hS
  have hi : i.val ∈ ({x} : Finset _) := by rw [← hx]; exact i.property
  rw [Finset.mem_singleton] at hi
  change S.val = {i.val}
  rw [hi]
  exact hx

private theorem singleFamily_degree_injective {r q : ℕ} :
    Function.Injective (fun S : {S : referenceUV_incomingFamilies (r := r) (q := q) // S.val.card = 1} =>
      (firstBlockOfSingle S.val S.property).val.2.val) := by
  classical
  intro S T hd
  let A := firstBlockOfSingle S.val S.property
  let B := firstBlockOfSingle T.val T.property
  apply Subtype.ext
  apply Subtype.ext
  rw [block_eq_single S.property, block_eq_single T.property]
  change {A.val} = {B.val}
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    have ha := (referenceUV_singleIncomingBlock_orders S.val.val (referenceUV_incomingFamily_full S.val)
      S.property (referenceUV_incomingBlockEnumeration S.val.val (referenceUV_incomingFamily_full S.val)) A).1
    have hb := (referenceUV_singleIncomingBlock_orders T.val.val (referenceUV_incomingFamily_full T.val)
      T.property (referenceUV_incomingBlockEnumeration T.val.val (referenceUV_incomingFamily_full T.val)) B).1
    exact ha.trans hb.symm
  · exact Fin.ext hd

/-- The actual single-input increment satisfies the weighted degree
estimate at fixed source and coupling order. The external sector
selection may omit any retained degrees. -/
theorem referenceUV_torusShellSingleArity_steinerNorm_le
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (hM : h ≤ M) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ η)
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
          (referenceUV_torusShellArityCoefficient (r := r) L hL M (h-1) 1 n 1 v χ u.val α (j u) -
            referenceUV_torusShellArityCoefficient (r := r) L hL M h 0 n 1 v χ u.val α (j u)).variation))
    ≤ ENNReal.ofReal (25 * (G/A)^2) * ∑' f, if allowed f then
      referenceUV_torusSteinerInputMass L hL v M h n δ A r q f else 0 := by
  classical
  intro G
  let Z := referenceUV_incomingFamilies (r := r) (q := q)
  let P := Z.attach.filter (fun S => S.val.card = 1)
  let deg (S : P) := (firstBlockOfSingle S.val (Finset.mem_filter.mp S.property).2).val.2.val
  let W (f : ℕ) := referenceUV_torusInputVariation L hL M h n v δ r q f
  let C (f e : ℕ) := if 2 ≤ f-e then (f.choose e : ℝ)*G^(f-e) else 0
  let K (S : Z) (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :=
    let lay := referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S)
    let D := referenceUV_torusShellBlockContraction L hL M (h-1) 1 n v S.val lay χ u.val α -
      referenceUV_torusShellBlockContraction L hL M h 0 n v S.val lay χ u.val α
    ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L (j u) D
  let Q (S : Z) (u : U) := ∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
    ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K S u χ α).variation
  have ht (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :
      ((referenceUV_torusShellArityCoefficient (r := r) L hL M (h-1) 1 n 1 v χ u.val α (j u)) -
        (referenceUV_torusShellArityCoefficient (r := r) L hL M h 0 n 1 v χ u.val α (j u))) =
      ∑ S ∈ P, K S u χ α := by
    unfold P K referenceUV_torusShellArityCoefficient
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
    exact referenceUV_torusShellSingleBlock_increment_colors_le L hL hL₁ M h hh hM n v hv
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
      referenceUV_torusSteinerInputMass L hL v M h n δ A r q f := by
    by_cases hf : Even f
    · by_cases hs : 2 ≤ f
      · have hp : 0 < f+q := by omega
        have he : 2 ≤ f ∧ Even f := ⟨hs,hf⟩
        simp only [W, referenceUV_torusInputVariation, dite_eq_left hp,
          referenceUV_torusSteinerInputMass, dite_eq_left he, ite_eq_left hs, ENNReal.ofReal_one, mul_one,
          mul_comm, one_mul]
      · simp [referenceUV_torusSteinerInputMass, hs]
    · have hzero : W f = 0 := by
        unfold W referenceUV_torusInputVariation
        split_ifs with hj
        · simp_rw [referenceUV_torusCoefficient_eq_zero_of_odd (r := r) (Nat.not_even_iff_odd.mp hf) L hL v _ _ M h n _]
          simp
        · rfl
      simp [hzero, referenceUV_torusSteinerInputMass, hf]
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
        referenceUV_torusSteinerInputMass L hL v M h n δ A r q (deg S) else 0) := by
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
      let W₀ (f : ℕ) := if allowed f then referenceUV_torusSteinerInputMass L hL v M h n δ A r q f else 0
      change (∑ S : P, W₀ (e S)) ≤ ∑' f, W₀ f
      calc
        _ = ∑ f ∈ Finset.univ.image e, W₀ f := by rw [Finset.sum_image hi.injOn]
        _ ≤ _ := ENNReal.sum_le_tsum _

/-- The actual single-input increment satisfies the weighted degree
estimate at fixed source and coupling order. The external sector
selection may omit any retained degrees. -/
theorem referenceUV_torusShellSingleArity_cutoffDifference_steinerNorm_le
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (hM : h ≤ M) (n n' : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ η)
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
          ((referenceUV_torusShellArityCoefficient (r := r) L hL M (h-1) 1 n 1 v χ u.val α (j u) -
            referenceUV_torusShellArityCoefficient (r := r) L hL M h 0 n 1 v χ u.val α (j u)) - (referenceUV_torusShellArityCoefficient (r := r) L hL M (h-1) 1 n' 1 v χ u.val α (j u) -
            referenceUV_torusShellArityCoefficient (r := r) L hL M h 0 n' 1 v χ u.val α (j u))).variation))
    ≤ ENNReal.ofReal (25 * (G/A)^2) * ∑' f, if allowed f then
      referenceUV_torusSteinerInputDifferenceMass L hL v M h n n' δ A r q f else 0 := by
  classical
  intro G
  let Z := referenceUV_incomingFamilies (r := r) (q := q)
  let P := Z.attach.filter (fun S => S.val.card = 1)
  let deg (S : P) := (firstBlockOfSingle S.val (Finset.mem_filter.mp S.property).2).val.2.val
  let W (f : ℕ) := if hj : 0 < f+q then
    let j : Fin f ⊕ Fin q := finSumFinEquiv.symm ⟨0,hj⟩
    ∑ χ : Fin q → Bool, ∑ β : Fin f → Bool × Bool,
      ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
        (referenceUV_torusCoefficient (r := r) L hL v χ β M h n j -
          referenceUV_torusCoefficient (r := r) L hL v χ β M h n' j).variation
    else 0
  let C (f e : ℕ) := if 2 ≤ f-e then (f.choose e : ℝ)*G^(f-e) else 0
  let K (S : Z) (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :=
    let lay := referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S)
    let D (cut : ℕ) := referenceUV_torusShellBlockContraction L hL M (h-1) 1 cut v S.val lay χ u.val α -
      referenceUV_torusShellBlockContraction L hL M h 0 cut v S.val lay χ u.val α
    ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L (j u) (D n-D n')
  let Q (S : Z) (u : U) := ∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
    ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K S u χ α).variation
  have ht (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :
      (referenceUV_torusShellArityCoefficient (r := r) L hL M (h-1) 1 n 1 v χ u.val α (j u) -
        referenceUV_torusShellArityCoefficient (r := r) L hL M h 0 n 1 v χ u.val α (j u)) -
      (referenceUV_torusShellArityCoefficient (r := r) L hL M (h-1) 1 n' 1 v χ u.val α (j u) -
        referenceUV_torusShellArityCoefficient (r := r) L hL M h 0 n' 1 v χ u.val α (j u)) =
      ∑ S ∈ P, K S u χ α := by
    unfold P K referenceUV_torusShellArityCoefficient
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
    exact referenceUV_torusShellSingleBlock_cutoffDifference_colors_le L hL hL₁ M h hh hM n n' v hv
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
      referenceUV_torusSteinerInputDifferenceMass L hL v M h n n' δ A r q f := by
    by_cases hf : Even f
    · by_cases hs : 2 ≤ f
      · have hp : 0 < f+q := by omega
        have he : 2 ≤ f ∧ Even f := ⟨hs,hf⟩
        simp only [W, dite_eq_left hp,
          referenceUV_torusSteinerInputDifferenceMass, dite_eq_left he, ite_eq_left hs, ENNReal.ofReal_one, mul_one,
          mul_comm, one_mul]
      · simp [referenceUV_torusSteinerInputDifferenceMass, hs]
    · have hzero : W f = 0 := by
        unfold W
        split_ifs with hj
        · simp_rw [referenceUV_torusCoefficient_eq_zero_of_odd (r := r) (Nat.not_even_iff_odd.mp hf) L hL v _ _ M h n _,
            referenceUV_torusCoefficient_eq_zero_of_odd (r := r) (Nat.not_even_iff_odd.mp hf) L hL v _ _ M h n' _]
          simp
        · rfl
      simp [hzero, referenceUV_torusSteinerInputDifferenceMass, hf]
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
        referenceUV_torusSteinerInputDifferenceMass L hL v M h n n' δ A r q (deg S) else 0) := by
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
      let W₀ (f : ℕ) := if allowed f then referenceUV_torusSteinerInputDifferenceMass L hL v M h n n' δ A r q f else 0
      change (∑ S : P, W₀ (e S)) ≤ ∑' f, W₀ f
      calc
        _ = ∑ f ∈ Finset.univ.image e, W₀ f := by rw [Finset.sum_image hi.injOn]
        _ ≤ _ := ENNReal.sum_le_tsum _

end TiltedIsing.Impl.RG
