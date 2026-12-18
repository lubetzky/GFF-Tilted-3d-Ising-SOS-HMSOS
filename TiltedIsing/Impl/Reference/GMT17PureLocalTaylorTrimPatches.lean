-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorWordSupport
import Mathlib.Tactic

/-! # Ordered terms of the complete Taylor remainder

The low-degree subtraction consists of at most three replacements.
Each is anchored at the first occurrence and samples exactly one leg.
The surrounding word records the original order and any previously
anchored occurrences without changing their color or chirality.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG SiteCluster

/-- A term with one sampled Taylor replacement in an ordered word. -/
structure TaylorTrimPatch (N : ℕ) where
  replacement : TaylorReplacement
  anchor : TaylorTrimLeg N
  moved : TaylorTrimLeg N
  anchored : List (TaylorTrimLeg N)
  suffix : List (TaylorTrimLeg N)

namespace TaylorTrimPatch

variable {N : ℕ}

/-- The unmodified word that produced the patch. -/
def sourceWord (p : TaylorTrimPatch N) : List (TaylorTrimLeg N) :=
  p.anchor :: p.anchored ++ p.moved :: p.suffix

/-- The generator list after inserting the sampled coordinate jet. -/
def word (p : TaylorTrimPatch N) (j : Fin N × Fin N) (i : Fin 3) :
    List (TaylorTrimLeg N) :=
  p.anchor :: (p.anchored.map (fun a => a.anchorAt p.anchor)) ++
    p.replacement.leg p.moved j i :: p.suffix

/-- The surrounding anchored fields contribute their antiperiodic signs. -/
noncomputable def sign (p : TaylorTrimPatch N) (L : ℝ) : ℂ :=
  (p.anchored.map (p.anchor.liftSign L)).prod

/-- The algebra term before expanding the sampled field into coordinates. -/
noncomputable def value (p : TaylorTrimPatch N) (c0 L : ℝ) (k : ℕ) :
    Algebra (taylorJetDim N) :=
  (p.anchor.field * (p.anchored.map (taylorTrimAnchorField L p.anchor)).prod *
      p.replacement.field c0 L k p.anchor p.moved) * (p.suffix.map TaylorTrimLeg.field).prod

private theorem prod_anchorFields (p : TaylorTrimPatch N) (L : ℝ) :
    (p.anchored.map (taylorTrimAnchorField L p.anchor)).prod =
      p.sign L • (p.anchored.map (fun a => (a.anchorAt p.anchor).field)).prod := by
  unfold sign
  induction p.anchored with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, ih, taylorTrimAnchorField,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm (TaylorTrimLeg.liftSign L p.anchor a)]

/-- The full signed algebra term is a grid sum of ordered words. -/
theorem value_eq_sum (p : TaylorTrimPatch N) (c0 L : ℝ) (k : ℕ) :
    let x := samplePoint L N p.anchor.point
    let d := nearestTaylorDisplacement L (p.anchor.displacement L p.moved)
    p.value c0 L k = ∑ j, ∑ i : Fin 3,
      (p.sign L * p.anchor.liftSign L p.moved *
        p.replacement.row c0 L N k p.moved.plus x d j *
          p.replacement.direction p.moved.plus d i) •
        ((p.word j i).map TaylorTrimLeg.field).prod := by
  dsimp only
  rw [value, prod_anchorFields, p.replacement.field_eq_sum c0 L k]
  simp only [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
    smul_smul, word, List.map_cons, List.map_append, List.prod_cons, List.prod_append,
    List.map_map, Function.comp_def, mul_assoc]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  congr 1
  ring

/-- A patch keeps the number of generator occurrences. -/
theorem length_word (p : TaylorTrimPatch N) (j : Fin N × Fin N) (i : Fin 3) :
    (p.word j i).length = p.sourceWord.length := by
  simp [word, sourceWord]

/-- A patch keeps the ordered color and chirality labels. -/
theorem map_species_word (p : TaylorTrimPatch N) (j : Fin N × Fin N) (i : Fin 3) :
    (p.word j i).map (fun a => (a.plus, a.site.1.2)) =
      p.sourceWord.map (fun a => (a.plus, a.site.1.2)) := by
  simp only [word, sourceWord, List.map_cons, List.map_append, List.map_map]
  rfl

/-- The output points of a patch lie among the source points and its
single sample point. -/
theorem point_mem_of_mem_word (p : TaylorTrimPatch N) (j : Fin N × Fin N)
    (i : Fin 3) (a : TaylorTrimLeg N) (ha : a ∈ p.word j i) :
    a.point ∈ p.sourceWord.map TaylorTrimLeg.point ∨ a.point = j := by
  simp only [word, List.mem_cons, List.mem_append, List.mem_map] at ha
  rcases ha with (rfl | ⟨b, _, rfl⟩) | (rfl | ha)
  · left
    simp [sourceWord]
  · left
    simp [sourceWord, TaylorTrimLeg.anchorAt, TaylorTrimLeg.point]
  · exact Or.inr rfl
  · left
    apply List.mem_map.mpr
    exact ⟨a, by simp [sourceWord, ha], rfl⟩

end TaylorTrimPatch

/-- The ordered small-degree replacements in the signed Taylor rule.
An absent list denotes the unchanged word. The empty input is scalar
and emits an empty list. -/
noncomputable def taylorTrimPatches {N : ℕ} :
    List (TaylorTrimLeg N) → Option (List (TaylorTrimPatch N))
  | [] => some []
  | [a, b] =>
    if a.order = (0, 0) ∧ b.order = (0, 0) then some [⟨.second, a, b, [], []⟩]
    else if b.order = (0, 0) ∧ (a.order = taylorCoordinateOrder false ∨
        a.order = taylorCoordinateOrder true) then some [⟨.first, a, b, [], []⟩]
    else if a.order = (0, 0) ∧ b.order = taylorCoordinateOrder false then
      some [⟨.derivative false, a, b, [], []⟩]
    else if a.order = (0, 0) ∧ b.order = taylorCoordinateOrder true then
      some [⟨.derivative true, a, b, [], []⟩]
    else none
  | [a, b, d, e] =>
    if b.order = (0, 0) ∧ d.order = (0, 0) ∧ e.order = (0, 0) ∧ a.order = (0, 0) then
      some [⟨.first, a, b, [], [d, e]⟩, ⟨.first, a, d, [b], [e]⟩, ⟨.first, a, e, [b, d], []⟩]
    else none
  | _ => none

/-- The exact ordered patch expansion of the remainder on every word. -/
theorem taylorTrimWord_remainder_eq_patches (c0 L : ℝ) (k : ℕ) {N : ℕ}
    (word : List (TaylorTrimLeg N)) :
    (taylorTrimWord c0 L k word).2 =
      match taylorTrimPatches word with
      | none => (word.map TaylorTrimLeg.field).prod
      | some ps => (ps.map (fun p => p.value c0 L k)).sum := by
  match word with
  | [] => rfl
  | [_] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => rfl
  | [a, b] =>
    simp only [taylorTrimWord, taylorTrimPatches]
    split_ifs <;> simp [TaylorTrimPatch.value, TaylorReplacement.field]
  | [a, b, d, e] =>
    simp only [taylorTrimWord, taylorTrimPatches]
    split_ifs <;> simp [TaylorTrimPatch.value, TaylorReplacement.field, mul_assoc, add_assoc]

/-- A sampled Taylor patch comes from the given input and all its output
words have the derivative reserve required at their valence. -/
theorem taylorTrimPatch_support {N : ℕ} (word : List (TaylorTrimLeg N))
    (ps : List (TaylorTrimPatch N)) (hps : taylorTrimPatches word = some ps)
    (p : TaylorTrimPatch N) (hp : p ∈ ps) (j : Fin N × Fin N) (i : Fin 3) :
    p.sourceWord = word ∧
      shortMemoryLocalizationGain word.length ≤
        ((p.word j i).map (fun a => taylorJetDegree a.order)).sum := by
  have hcoordinate (a : Bool) : taylorJetDegree (taylorCoordinateOrder a) = 1 := by
    cases a <;> rfl
  match word with
  | [] => simp_all [taylorTrimPatches]
  | [_] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [taylorTrimPatches] at hps
  | [a, b] =>
    simp only [taylorTrimPatches] at hps
    split_ifs at hps with h₂ h₁ hₓ hᵧ
    · simp only [Option.some.injEq] at hps
      subst ps
      simp only [List.mem_singleton] at hp
      subst p
      simp [TaylorTrimPatch.sourceWord, TaylorTrimPatch.word, TaylorReplacement.leg,
        TaylorTrimLeg.order, TaylorReplacement.degree_order, shortMemoryLocalizationGain,
        TaylorTrimLeg.order] at *
    · simp only [Option.some.injEq] at hps
      subst ps
      simp only [List.mem_singleton] at hp
      subst p
      rcases h₁.2 with h | h <;>
        simp [TaylorTrimPatch.sourceWord, TaylorTrimPatch.word, shortMemoryLocalizationGain,
          TaylorReplacement.leg, TaylorTrimLeg.order, TaylorReplacement.degree_order,
          show taylorJetDegree a.site.2 = 1 from (congrArg taylorJetDegree h).trans (hcoordinate _)]
    · simp only [Option.some.injEq] at hps
      subst ps
      simp only [List.mem_singleton] at hp
      subst p
      simp [TaylorTrimPatch.sourceWord, TaylorTrimPatch.word, shortMemoryLocalizationGain,
        TaylorReplacement.leg, TaylorTrimLeg.order, TaylorReplacement.degree_order]
    · simp only [Option.some.injEq] at hps
      subst ps
      simp only [List.mem_singleton] at hp
      subst p
      simp [TaylorTrimPatch.sourceWord, TaylorTrimPatch.word, shortMemoryLocalizationGain,
        TaylorReplacement.leg, TaylorTrimLeg.order, TaylorReplacement.degree_order]
  | [a, b, d, e] =>
    simp only [taylorTrimPatches] at hps
    split_ifs at hps with h
    simp only [Option.some.injEq] at hps
    subst ps
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      simp [TaylorTrimPatch.sourceWord, TaylorTrimPatch.word, shortMemoryLocalizationGain,
        TaylorReplacement.leg, TaylorTrimLeg.order, TaylorReplacement.degree_order,
        TaylorTrimLeg.anchorAt] <;> omega

private theorem degree_eq_zero_iff (a : TaylorJetOrder) :
    taylorJetDegree a = 0 ↔ a = (0, 0) := by
  rcases a with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;> decide

private theorem degree_eq_one_iff (a : TaylorJetOrder) :
    taylorJetDegree a = 1 ↔ a = taylorCoordinateOrder false ∨ a = taylorCoordinateOrder true := by
  rcases a with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;> decide

/-- An unchanged even word is either high enough in valence or already
has the derivative reserve required by Taylor trimming. -/
theorem taylorTrimPatches_none_support {N : ℕ} (word : List (TaylorTrimLeg N))
    (he : Even word.length) (hn : taylorTrimPatches word = none) :
    2 ≤ word.length ∧ shortMemoryLocalizationGain word.length ≤
      (word.map (fun a => taylorJetDegree a.order)).sum := by
  have h0 : word.length ≠ 0 := by
    intro h
    have hw := List.length_eq_zero_iff.mp h
    simp [hw, taylorTrimPatches] at hn
  have hlen : 2 ≤ word.length := by obtain ⟨n, hn'⟩ := he; omega
  refine ⟨hlen, ?_⟩
  by_cases h₂ : word.length = 2
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp h₂
    simp only [taylorTrimPatches] at hn
    split_ifs at hn with hab hba hbx hby
    simp only [List.length_cons, List.length_nil, shortMemoryLocalizationGain,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.reduceAdd,
      ite_true, ite_false, show (4 : ℕ) ≠ 2 by decide]
    by_contra h
    have hcases : (taylorJetDegree a.order = 0 ∧ taylorJetDegree b.order = 0) ∨
        (taylorJetDegree a.order = 1 ∧ taylorJetDegree b.order = 0) ∨
        (taylorJetDegree a.order = 0 ∧ taylorJetDegree b.order = 1) := by omega
    simp only [degree_eq_zero_iff, degree_eq_one_iff] at hcases
    rcases hcases with h | h | ⟨ha, hb | hb⟩
    · exact hab h
    · exact hba h.symm
    · exact hbx ⟨ha, hb⟩
    · exact hby ⟨ha, hb⟩
  by_cases h₄ : word.length = 4
  · obtain ⟨a, b, d, e, rfl⟩ := List.length_eq_four.mp h₄
    simp only [taylorTrimPatches] at hn
    split_ifs at hn with h
    simp only [List.length_cons, List.length_nil, shortMemoryLocalizationGain,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.reduceAdd,
      ite_true, ite_false, show (4 : ℕ) ≠ 2 by decide]
    by_contra hsmall
    apply h
    rw [← degree_eq_zero_iff, ← degree_eq_zero_iff, ← degree_eq_zero_iff, ← degree_eq_zero_iff]
    omega
  simp [shortMemoryLocalizationGain, h₂, h₄]

private theorem support_of_orderedWord {N : ℕ} (word : List (TaylorTrimLeg N))
    (he : Even word.length) (h2 : 2 ≤ word.length)
    (hm : shortMemoryLocalizationGain word.length ≤ (word.map (fun a => taylorJetDegree a.order)).sum)
    (S : Finset (Fin (2 * taylorJetDim N)))
    (hS : (monomialBasis (taylorJetDim N)).repr (word.map TaylorTrimLeg.field).prod S ≠ 0) :
    Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
      ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2 := by
  classical
  obtain ⟨hinj, himage⟩ := coord_taylorWord_ne_zero_support word S hS
  have hcard : S.card = word.length := by
    rw [← himage, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hsum := sum_taylorWord_labels_of_coord_ne_zero
    (fun i => taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) word S hS
  simp only [TaylorTrimLeg.genSite_index, Equiv.symm_apply_apply] at hsum
  rw [hcard, hsum]
  exact ⟨he, h2, hm⟩

/-- Coefficients of the signed Taylor remainder lie in the required
irrelevant sectors. This includes all even input degrees and the scalar. -/
theorem taylorTrimWord_irrelevant_of_even {N : ℕ} (c0 L : ℝ) (k : ℕ)
    (word : List (TaylorTrimLeg N)) (he : Even word.length)
    (S : Finset (Fin (2 * taylorJetDim N)))
    (hS : (monomialBasis (taylorJetDim N)).repr (taylorTrimWord c0 L k word).2 S ≠ 0) :
    Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
      ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2 := by
  classical
  rw [taylorTrimWord_remainder_eq_patches] at hS
  cases hps : taylorTrimPatches word with
  | none =>
    rw [hps] at hS
    obtain ⟨h2, hm⟩ := taylorTrimPatches_none_support word he hps
    exact support_of_orderedWord word he h2 hm S hS
  | some ps =>
    rw [hps] at hS
    have hex : ∃ p ∈ ps, (monomialBasis (taylorJetDim N)).repr (p.value c0 L k) S ≠ 0 := by
      by_contra! h
      apply hS
      change (monomialBasis (taylorJetDim N)).coord S (ps.map (fun p => p.value c0 L k)).sum = 0
      rw [map_list_sum, List.map_map]
      exact List.sum_eq_zero fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact h p hp
    obtain ⟨p, hp, h⟩ := hex
    rw [p.value_eq_sum] at h
    simp only [map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
    have hex : ∃ j i, (monomialBasis (taylorJetDim N)).repr ((p.word j i).map TaylorTrimLeg.field).prod S ≠ 0 := by
      by_contra! hh
      apply h
      simp [hh]
    obtain ⟨j, i, hj⟩ := hex
    obtain ⟨horig, hm⟩ := taylorTrimPatch_support word ps hps p hp j i
    have hlen := (p.length_word j i).trans (congrArg List.length horig)
    have hnp : 0 < (p.word j i).length := by simp [TaylorTrimPatch.word]
    exact support_of_orderedWord (p.word j i) (hlen.symm ▸ he)
      (by have hEven := hlen.symm ▸ he; obtain ⟨n, hn⟩ := hEven; omega) (by rwa [hlen]) S hj

/-- The complete Taylor subtraction sends even inputs to the irrelevant
coefficient sectors used by the linear carry estimate. -/
theorem taylorTrimLinear_irrelevant_of_even {N : ℕ} (c0 L : ℝ) (k : ℕ)
    (Y : Algebra (taylorJetDim N))
    (hY : ∀ T, (monomialBasis (taylorJetDim N)).repr Y T ≠ 0 → Even T.card)
    (S : Finset (Fin (2 * taylorJetDim N)))
    (hS : (monomialBasis (taylorJetDim N)).repr (taylorTrimLinear c0 L k false Y) S ≠ 0) :
    Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
      ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2 := by
  classical
  have h : taylorTrimLinear c0 L k false Y =
      ∑ T, (monomialBasis (taylorJetDim N)).repr Y T • (taylorTrimWord c0 L k (taylorTrimBasisWord T)).2 := by
    conv_lhs => rw [← (monomialBasis (taylorJetDim N)).sum_repr Y]
    simp only [taylorTrimLinear, map_sum, map_smul, Module.Basis.constr_basis,
      Bool.false_eq_true, ite_false]
  rw [h, map_sum, Finsupp.finsetSum_apply] at hS
  obtain ⟨T, hT⟩ : ∃ T, (monomialBasis (taylorJetDim N)).repr Y T ≠ 0 ∧
      (monomialBasis (taylorJetDim N)).repr (taylorTrimWord c0 L k (taylorTrimBasisWord T)).2 S ≠ 0 := by
    by_contra! hzero
    apply hS
    refine Finset.sum_eq_zero fun T _ => ?_
    by_cases hT : (monomialBasis (taylorJetDim N)).repr Y T = 0
    · simp [hT]
    · simp [hzero T hT]
  exact taylorTrimWord_irrelevant_of_even c0 L k (taylorTrimBasisWord T)
    (by simpa [taylorTrimBasisWord] using hY T hT.1) S hT.2

end TiltedIsing.Impl.Reference.GMT20Parameters
