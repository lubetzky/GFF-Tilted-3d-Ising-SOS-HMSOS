-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchChildReflection
public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementD4
import all TiltedIsing.Impl.Reference.GMT17PrintedPlacementD4
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedLineReflection
import Mathlib.Tactic

/-! # Absolute placement mass during one-child reflection -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private def horizontalLegEquiv : Equiv.Perm Leg :=
  (show Function.Involutive (fun a : Leg => (reflectY a.1, a.2)) from
    fun a => by rcases a with ⟨⟨x, y⟩, γ⟩; simp [reflectY]).toPerm _

private theorem printedHorizontalField_apply_reflected (F : PlaneField) (a : Leg) :
    printedHorizontalField F (horizontalLegEquiv a) = star (F a) * horizontalFieldSign a.2 := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG => simp only [map_add, Finsupp.add_apply, star_add, add_mul, hF, hG]
  | single b c =>
    rw [printedHorizontalField_single]
    by_cases h : a = b
    · subst a
      simp [planeFieldAt, horizontalLegEquiv, smul_eq_mul]
    · have h' : horizontalLegEquiv a ≠ horizontalLegEquiv b := fun e =>
        h (horizontalLegEquiv.injective e)
      change (star c * horizontalFieldSign b.2) * Finsupp.single (horizontalLegEquiv b) (1 : ℂ)
        (horizontalLegEquiv a) = _
      simp only [Finsupp.single_eq_of_ne h', Finsupp.single_eq_of_ne h, mul_zero, star_zero, zero_mul]

private theorem norm_printedHorizontalField_reflected (F : PlaneField) (a : Leg) :
    ‖printedHorizontalField F (horizontalLegEquiv a)‖ = ‖F a‖ := by
  rw [printedHorizontalField_apply_reflected, norm_mul, norm_star]
  have h : ‖horizontalFieldSign a.2‖ = 1 := by
    generalize a.2 = γ
    fin_cases γ <;> simp [horizontalFieldSign]
  rw [h, mul_one]

private theorem support_printedHorizontalField (F : PlaneField) :
    (printedHorizontalField F).support = F.support.map horizontalLegEquiv.toEmbedding := by
  classical
  ext b
  obtain ⟨a, rfl⟩ := horizontalLegEquiv.surjective b
  rw [Finset.mem_map_equiv]
  simp only [Equiv.symm_apply_apply, Finsupp.mem_support_iff]
  exact not_congr (norm_eq_zero.symm.trans
    ((Iff.of_eq (congrArg (· = 0) (norm_printedHorizontalField_reflected F a))).trans norm_eq_zero))

private theorem fieldMass_printedHorizontalField (F : PlaneField) :
    fieldMass (printedHorizontalField F) = fieldMass F := by
  change (∑ b ∈ (printedHorizontalField F).support, ‖printedHorizontalField F b‖) =
    ∑ b ∈ F.support, ‖F b‖
  rw [support_printedHorizontalField, Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ => norm_printedHorizontalField_reflected F a

private theorem FieldWithin.horizontal {x : Position} {R : ℝ} {F : PlaneField}
    (h : FieldWithin (reflectY x) R F) : FieldWithin x R (printedHorizontalField F) := by
  intro b hb
  rw [support_printedHorizontalField] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
  have he : dist (realPosition x) (realPosition (horizontalLegEquiv a).1) =
      dist (realPosition (reflectY x)) (realPosition a.1) := by
    rcases a with ⟨⟨u, v⟩, γ⟩
    rcases x with ⟨x, y⟩
    change dist ((x : ℝ), (y : ℝ)) ((u : ℝ), ((-v : ℤ) : ℝ)) =
      dist ((x : ℝ), ((-y : ℤ) : ℝ)) ((u : ℝ), (v : ℝ))
    simp only [Int.cast_neg, Prod.dist_eq]
    congr 1
    rw [dist_eq_norm, dist_eq_norm]
    have he : (-(y : ℝ) - (v : ℝ)) = -((y : ℝ) - -(v : ℝ)) := by ring
    rw [he, norm_neg]
  change dist (realPosition x) (realPosition (horizontalLegEquiv a).1) ≤ R
  rw [he]
  exact h a ha

private theorem weightMass_map_printedHorizontalWord (P : TreeWords) :
    TreeWords.weightMass (P.map printedHorizontalWord) = P.weightMass := by
  simp only [TreeWords.weightMass, List.map_map, Function.comp_def, printedHorizontalWord, norm_star]

/-- D4's placement control also applies when a child's words are
reflected and conjugated, with its input anchor reflected as well. -/
theorem PlacedWordControl.horizontal {P : Type} {w : P → ℝ} {F : Position → P → TreeWords}
    {N : ℕ} (h : PlacedWordControl w F N) :
    PlacedWordControl w (fun x p => (F (reflectY x) p).map printedHorizontalWord) N := by
  obtain ⟨K, hK, hfield⟩ := h.fields
  refine ⟨h.weight_ge_one, ?_, ⟨K, hK, ?_⟩, ?_⟩
  · intro x p M hM
    obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hM
    exact h.valence (reflectY x) p L hL
  · intro x p M hM i
    obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hM
    have hL' := hfield _ _ _ hL i
    exact ⟨hL'.1.horizontal, (fieldMass_printedHorizontalField _).le.trans hL'.2⟩
  · intro m
    obtain ⟨C, hC, hM⟩ := h.moments m
    exact ⟨C, hC, fun x p => by rw [weightMass_map_printedHorizontalWord]; exact hM _ _⟩

/-- The fixed-valence parent with individually reflected or original
child families has an absolutely summable conserving test. The same
D4 placement weights work during replacement of any subset of children. -/
theorem printedPreparedBranch_summable_of_placedControl {s J d : ℕ}
    {P : Fin (s + 1) → Type} [Countable (ChildPositions P)] (w : ∀ i, P i → ℝ) (F : ∀ i, Position → P i → TreeWords)
    (N : Fin (s + 1) → ℕ) {z : ℝ} (hD : dressingDefined J z) (hZ : 1 + z ≠ 0)
    (hF : ∀ i, PlacedWordControl (w i) (F i) (N i))
    (hs : Summable (fun p : ChildPositions P => ((childPlacementWeight w p) ^ 4)⁻¹))
    (q : Probe (J + 1) (2 * (d + 1))) :
    Summable (fun p : ChildPositions P => ‖torusPairing q ((placedChildren J z 0 p F).symbol d q.color)‖) := by
  let h := placedChildControl_of_children hD hZ w F N hF
  obtain ⟨K, hK, hfield⟩ := h.fields
  let n := 2 * (d + 1)
  obtain ⟨C, hC, hm⟩ := h.moments (n + 4)
  let pWeight := childPlacementWeight w
  let S := fun p : ChildPositions P => placedChildren J z 0 p F
  have hb (p : ChildPositions P) : (S p).symbolMass d * pWeight p ^ 4 ≤
      ((n.factorial : ℝ) * K ^ n) * C := by
    have hw : 0 ≤ pWeight p := zero_le_one.trans (h.weight_ge_one p)
    have hk : 0 ≤ K := zero_le_one.trans hK
    refine (mul_le_mul_of_nonneg_right
      (TreeWords.symbolMass_le_weightMass_of_field_bound (S p) d (K * pWeight p)
        (mul_nonneg hk hw) (fun M hM i => (hfield 0 p M hM i).2)) (pow_nonneg hw _)).trans ?_
    calc
      _ = ((n.factorial : ℝ) * K ^ n) * ((S p).weightMass * pWeight p ^ (n + 4)) := by
        change _ * ((n.factorial : ℝ) * (K * pWeight p) ^ n) * pWeight p ^ 4 = _
        rw [mul_pow, pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hm 0 p) (by positivity)
  have hmass : Summable (fun p : ChildPositions P => (S p).symbolMass d) := by
    apply (hs.mul_left (((n.factorial : ℝ) * K ^ n) * C)).of_nonneg_of_le
    · intro p
      exact (norm_nonneg _).trans (norm_treeWords_symbol_le (S p) d q.color 0)
    · intro p
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ (pow_pos (zero_lt_one.trans_le (h.weight_ge_one p)) _)).mpr (hb p)
  exact (torusPairing_hasSum_of_norm_bound q (fun p => (S p).symbol d q.color)
    (fun p => (S p).continuous_symbol d q.color) hmass
    (fun p k => norm_treeWords_symbol_le (S p) d q.color k)).summable.norm

end TiltedIsing.Impl.Reference.GMT17Printed
