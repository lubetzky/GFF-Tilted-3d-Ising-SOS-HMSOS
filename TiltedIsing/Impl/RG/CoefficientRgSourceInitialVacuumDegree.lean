-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumMass
public import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickOccurrenceCharge
import Mathlib.Tactic

/-! # Degree and history counts for the first running vacuum shell -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- A vacuum datum retains no occurrence in any input word. -/
theorem SourceRGVacuumColorDatum.retained_eq_zero {r : ℕ} (d : SourceRGVacuumColorDatum r)
    (i : Fin r) : d.retained i = 0 := by
  have h := (jetKernelOneStepInputRole_external_count d.selection _).symm.trans d.vacuum
  exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun j _ => Nat.zero_le (d.retained j))
    (Finset.mem_univ i)).trans_eq h)

private theorem SourceRGVacuumColorDatum.selection_eq_empty {r : ℕ} (d : SourceRGVacuumColorDatum r)
    (i : Fin r) : (d.selection i).val = ∅ :=
  Finset.card_eq_zero.mp ((d.selection i).property.trans (d.retained_eq_zero i))

theorem vacuumDegreeFiber_color_injective {r : ℕ} (degree : Fin r → ℕ) :
    Function.Injective
      (fun d : {d : SourceRGVacuumColorDatum r // d.degree = degree} =>
        fun i (j : Fin (degree i + 2)) =>
          d.val.color i (Fin.cast (congrArg (fun f : Fin r → ℕ => f i + 2) d.property.symm) j)) := by
  rintro ⟨d, hd⟩ ⟨d', hd'⟩ he
  apply Subtype.ext
  have hret (i) := d.retained_eq_zero i
  have hret' (i) := d'.retained_eq_zero i
  have hsel (i) := d.selection_eq_empty i
  have hsel' (i) := d'.selection_eq_empty i
  cases d with
  | mk arity f e S color hb hv hEven =>
    cases d' with
    | mk arity' f' e' S' color' hb' hv' hEven' =>
      dsimp only at hd hd'
      subst f f'
      have hzero : e = e' := funext fun i => (hret i).trans (hret' i).symm
      subst e'
      have hS : S = S' := funext fun i => Subtype.ext ((hsel i).trans (hsel' i).symm)
      have hcolor : color = color' := he
      subst S' color'
      rfl

/-- The only discrete choices at fixed vacuum degree are the original
word colors. In particular the degree sum does not pay a second
selection factor for an empty retained word. -/
theorem sourceRGVacuumDegreeFiber_card_le {r : ℕ} (degree : Fin r → ℕ) :
    Nat.card {d : SourceRGVacuumColorDatum r // d.degree = degree} ≤
      ∏ i, 2 ^ (degree i + 2) := by
  let f (d : {d : SourceRGVacuumColorDatum r // d.degree = degree}) :=
    fun i (j : Fin (degree i + 2)) =>
      d.val.color i (Fin.cast (congrArg (fun f : Fin r → ℕ => f i + 2) d.property.symm) j)
  let : Finite {d : SourceRGVacuumColorDatum r // d.degree = degree} :=
    Finite.of_injective f (vacuumDegreeFiber_color_injective degree)
  refine (Nat.card_le_card_of_injective f (vacuumDegreeFiber_color_injective degree)).trans_eq ?_
  simp only [Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

noncomputable instance sourceRGVacuumDegreeFiberFintype {r : ℕ} (degree : Fin r → ℕ) :
    Fintype {d : SourceRGVacuumColorDatum r // d.degree = degree} :=
  letI : Finite {d : SourceRGVacuumColorDatum r // d.degree = degree} :=
    Finite.of_injective _ (vacuumDegreeFiber_color_injective degree)
  Fintype.ofFinite _

/-- The color sum of a fixed vacuum degree allocates the color count
only to marked children whose masses have already been bounded
independently of color. The ordinary masses remain disjoint
through this sum (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceRGVacuumDegreeFiber_mixedColorMass_le {r : ℕ} (degree : Fin r → ℕ)
    {p : Fin 2 → ℝ × ℝ} (U : JetKernel p) {κ ρ s : ℝ}
    (hU : U.FiniteAt κ ρ s) (hρ : 0 < ρ) (hs : 0 < s)
    (M : Finset (Fin r)) (B : Fin r → ℝ) (hB : ∀ i ∈ M, 0 ≤ B i) :
    (∑ d : {d : SourceRGVacuumColorDatum r // d.degree = degree},
      ∏ i, if i ∈ M then B i else
        (U.maskedDegreeNorm κ s (d.val.degree i)
          (fun α => d.val.mask i (fun j => α (Fin.cast (d.val.length i) j)))).toReal) ≤
      ∏ i, if i ∈ M then (2 : ℝ) ^ (degree i + 2) * B i
        else (U.degreeNorm κ s (degree i)).toReal := by
  let mass (i : Fin r) (b : Fin (degree i + 2) → Bool) :=
    if i ∈ M then B i
    else (U.maskedDegreeNorm κ s (degree i) (jetKernelOneStepWordColorMask b)).toReal
  let color (d : {d : SourceRGVacuumColorDatum r // d.degree = degree})
      (i : Fin r) (j : Fin (degree i + 2)) :=
    d.val.color i (Fin.cast (congrArg (fun f : Fin r → ℕ => f i + 2) d.property.symm) j)
  have hmass (i) (b) : 0 ≤ mass i b := by
    by_cases hi : i ∈ M
    · simpa only [mass, if_pos hi] using hB i hi
    · simp only [mass, if_neg hi, ENNReal.toReal_nonneg]
  have hTransport (d : {d : SourceRGVacuumColorDatum r // d.degree = degree}) (i : Fin r) :
      (if i ∈ M then B i else (U.maskedDegreeNorm κ s (d.val.degree i)
        (fun α => d.val.mask i (fun j => α (Fin.cast (d.val.length i) j)))).toReal) =
      mass i (color d i) := by
    rcases d with ⟨d, hd⟩
    subst degree
    dsimp only [mass, color]
    congr 3
    funext α
    apply propext
    unfold SourceRGVacuumColorDatum.mask jetKernelOneStepWordColorMask
    constructor
    · intro h j
      simpa using h (Fin.cast (d.length i).symm j)
    · intro h j
      simpa using h (Fin.cast (d.length i) j)
  simp_rw [hTransport]
  calc
    _ ≤ ∑ b : (i : Fin r) → Fin (degree i + 2) → Bool, ∏ i, mass i (b i) :=
      Finset.sum_le_sum_of_injOn color
        (vacuumDegreeFiber_color_injective degree).injOn (by simp)
        (fun _ _ => le_rfl) (fun b _ _ => Finset.prod_nonneg fun i _ => hmass i (b i))
    _ = ∏ i, ∑ b : Fin (degree i + 2) → Bool, mass i b := (Fintype.prod_sum mass).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ M
      · simp only [mass, if_pos hi, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      · simpa only [mass, if_neg hi] using hU.sum_wordColorMask_toReal hρ hs (degree i)

/-- The vacuum has as many contracted fields as the sum of its
complete child word lengths. -/
theorem SourceRGVacuumColorDatum.sum_degree_eq {r : ℕ} (d : SourceRGVacuumColorDatum r) :
    let q := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
        (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack
    (∑ i, (d.degree i + 2)) = q + q := by
  intro q
  have h := jetKernelOneStep_sum_occurrences d.family (fun _ => (1 : ℕ))
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    d.length, d.vacuum, Nat.add_zero, Nat.cast_id] using h

private theorem vacuumOccurrence_capacity {r q n : ℕ} (hn : n = 0)
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n)) (i : Fin r) :
    Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = i} =
      (a.words i).length := by
  subst n
  let e : (Fin q ⊕ Fin q) ≃ Fin (q + q + 0) :=
    finSumFinEquiv.trans (finCongr (Nat.add_zero (q + q)).symm)
  have he (j : Fin q ⊕ Fin q) : Sum.elim a.blackVertex a.whiteVertex j = a.owner (e j) := by
    cases j with
    | inl j =>
      simp only [Sum.elim_inl, GaussianOccurrenceFamily.blackVertex, e, Equiv.trans_apply,
        finSumFinEquiv_apply_left]
      exact congrArg a.owner (Fin.ext rfl)
    | inr j =>
      simp only [Sum.elim_inr, GaussianOccurrenceFamily.whiteVertex, e, Equiv.trans_apply,
        finSumFinEquiv_apply_right]
      exact congrArg a.owner (Fin.ext rfl)
  have hsum :
      (∑ j : Fin (q + q + 0), if a.owner j = i then (1 : ℕ) else 0) = (a.words i).length := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_id] using (a.sum_word_eq_ownerFiber (fun _ => (1 : ℕ)) i).symm
  have hc : (∑ j : Fin q ⊕ Fin q, if Sum.elim a.blackVertex a.whiteVertex j = i then (1 : ℕ) else 0)
      = (a.words i).length := (Fintype.sum_equiv e _ _ fun j => by rw [he]).trans hsum
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole,
    Nat.cast_id] using hc

/-- The complete Wick count for a vacuum datum after its arity
factorial costs at most an exponential in the sum of its field degrees.
This is the same compatible history family used in the signed row. -/
theorem sourceRGVacuumHistories_card_le {r : ℕ} (d : SourceRGVacuumColorDatum (r + 1)) :
    Nat.card (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) ≤
      (r + 1).factorial * ∏ i, 4 ^ (d.degree i + 2) := by
  by_cases hr : 2 ≤ r + 1
  · have h := jetKernelOneStep_wick_histories_four_reserve
      d.family.blackVertex d.family.whiteVertex hr
    simp_rw [vacuumOccurrence_capacity d.vacuum d.family, d.length] at h
    refine (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ (r + 1))).trans (h.trans ?_)
    exact Nat.mul_le_mul_right _ (Nat.factorial_le (Nat.sub_le _ _))
  · have hr₀ : r = 0 := by omega
    subst r
    let Hist := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
    have hEmpty (x : Hist) : x.1.val = ∅ := by
      apply Finset.card_eq_zero.mp
      have h := wickSpanningTrees_card x.1.property
      rw [Fintype.card_fin] at h
      omega
    let q := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
      (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack
    let : Subsingleton Hist := ⟨fun x y => by
      have hx : x.1 = y.1 := Subtype.ext ((hEmpty x).trans (hEmpty y).symm)
      cases x with
      | mk S h =>
        cases y with
        | mk T k =>
          dsimp only at hx
          subst T
          have hS : S.val = ∅ := hEmpty ⟨S, h⟩
          have h0 : S.val.toList.length = 0 := by
            rw [Finset.length_toList, hS, Finset.card_empty]
          let : Subsingleton (ContractionHistory q S.val.toList.length) := by
            rw [h0]
            exact inferInstanceAs (Subsingleton Unit)
          have hk : h = k := Subtype.ext (Subsingleton.elim _ _)
          subst k
          rfl⟩
    have hcard : Nat.card Hist ≤ 1 := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    refine hcard.trans ?_
    exact Nat.succ_le_of_lt (by positivity)

end TiltedIsing.Impl.RG

end
