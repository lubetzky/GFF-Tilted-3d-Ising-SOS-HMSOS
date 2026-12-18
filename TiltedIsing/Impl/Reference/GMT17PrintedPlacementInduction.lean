-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementContractionMass
public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementWeights
public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementValence
import all TiltedIsing.Impl.Reference.GMT17PrintedPlacementContractionBound
import all TiltedIsing.Impl.Reference.GMT17PrintedPlacementValence
import Mathlib.Tactic

/-! # Stability of polynomial moments at a printed tree vertex -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The induction invariant at arbitrary anchor. The support and
individual field masses grow at most linearly in the placement weight,
and the coefficient mass has every polynomial moment. -/
structure PlacedWordControl {P : Type} (w : P → ℝ) (F : Position → P → TreeWords)
    (N : ℕ) : Prop where
  weight_ge_one : ∀ p, 1 ≤ w p
  valence : ∀ x p M, M ∈ F x p → M.1 + 1 ≤ N
  fields : ∃ K : ℝ, 1 ≤ K ∧ ∀ x p M, M ∈ F x p → ∀ i,
    FieldWithin x (K * w p) (M.2.field i) ∧ fieldMass (M.2.field i) ≤ K * w p
  moments : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x p, (F x p).weightMass * w p ^ m ≤ C

/-- The finite rescaling and the exact remainders spend four powers of
the stronger child weight moment to pay for the resolved field factors. -/
theorem PlacedWordControl.prepare {P : Type} {w : P → ℝ} {F : Position → P → TreeWords}
    {N : ℕ} (h : PlacedWordControl w F N) (z : ℝ) :
    PlacedWordControl w (fun x p => (F x p).flatMap (prepareWord z)) N := by
  obtain ⟨K, hK, hfields⟩ := h.fields
  refine ⟨h.weight_ge_one, ?_, ⟨2 + 4 * K, by linarith, ?_⟩, ?_⟩
  · intro x p M hM
    obtain ⟨L, hL, hh⟩ := List.mem_flatMap.mp hM
    rw [prepareWord_mem_degree hh]
    exact h.valence x p L hL
  · intro x p M hM i
    obtain ⟨L, hL, hh⟩ := List.mem_flatMap.mp hM
    have hA := one_le_mul_of_one_le_of_one_le hK (h.weight_ge_one p)
    have hn := zero_le_one.trans hA
    have hb := (prepareWord_mem_bounds hn hA (fun k => (hfields x p L hL k).1)
      (fun k => (hfields x p L hL k).2) hh).2 i
    have hR : K * w p + 1 ≤ (2 + 4 * K) * w p := by
      nlinarith [h.weight_ge_one p, hK, hn]
    have hA' : max (K * w p) (2 + 4 * (K * w p)) ≤ (2 + 4 * K) * w p := by
      exact max_le (by nlinarith [h.weight_ge_one p, hn]) (by nlinarith [h.weight_ge_one p])
    exact ⟨hb.1.mono hR, hb.2.trans hA'⟩
  · intro m
    obtain ⟨C, hC, hm⟩ := h.moments (m + 4)
    let S := ∑ d ∈ Finset.range N, ‖rescaleEven z d‖
    have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    refine ⟨3 * S * K ^ 4 * C, by positivity, fun x p => ?_⟩
    have hA := one_le_mul_of_one_le_of_one_le hK (h.weight_ge_one p)
    have hp := weightMass_prepareWords_le z (K * w p) hA (F x p) N
      (fun L hl => h.valence x p L hl) (fun L hl k => (hfields x p L hl k).2)
    refine (mul_le_mul_of_nonneg_right hp (by have := h.weight_ge_one p; positivity)).trans ?_
    calc
      _ = (3 * S * K ^ 4) * ((F x p).weightMass * w p ^ (m + 4)) := by
        simp only [S, mul_pow, pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hm x p) (by positivity)

private theorem contractChildren_mem_field {s j : ℕ} {z : ℝ}
    {P : Fin (s + 1) → TreeWords} {M : Σ d : ℕ, PlaneGroupedMonomial d}
    (hm : M ∈ contractChildren j z P) (i : Fin (2 * (M.1 + 1))) :
    ∃ k : Fin (s + 1), ∃ L ∈ P k, ∃ t, M.2.field i = L.2.field t := by
  rw [contractChildren, List.mem_append] at hm
  rcases hm with hc | hf
  · by_cases hs : s = 0
    · exact ⟨0, M, by simpa only [ite_eq_left hs] using hc, i, rfl⟩
    · simp [hs] at hc
  · unfold contractFastChildren at hf
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hf
    obtain ⟨e, he, _⟩ := contractFastWords_mem_selection hk
    exact ⟨(e i).1, (P (e i).1).get (k (e i).1), List.get_mem _ _, (e i).2, congrFun he i⟩

private theorem one_le_prod_anchor {s : ℕ} (x : Fin (s + 1) → Position) :
    1 ≤ ∏ i, (1 + dist (realPosition (x i)) (realPosition (x 0))) :=
  Finset.one_le_prod₀ fun _ _ => le_add_of_nonneg_right dist_nonneg

private theorem le_prod_of_one_le {I : Type*} [Fintype I] (f : I → ℝ)
    (h : ∀ i, 1 ≤ f i) (i : I) : f i ≤ ∏ k, f k := by
  classical
  calc
    f i = ∏ k, (if k = i then f i else 1) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun k _ => by split <;> linarith [h i])
      (fun k _ => by by_cases hk : k = i <;> simp [hk, h])

private theorem dist_le_prod_anchor {s : ℕ} (x : Fin (s + 1) → Position) (i : Fin (s + 1)) :
    dist (realPosition (x 0)) (realPosition (x i)) ≤
      ∏ k, (1 + dist (realPosition (x k)) (realPosition (x 0))) := by
  rw [dist_comm]
  refine (le_add_of_nonneg_left zero_le_one).trans ?_
  exact le_prod_of_one_le (fun k => 1 + dist (realPosition (x k)) (realPosition (x 0)))
    (fun k => le_add_of_nonneg_right (dist_nonneg (x := realPosition (x k)) (y := realPosition (x 0)))) i

private theorem one_le_product_child {s : ℕ} {P : Fin (s + 1) → Type} {w : ∀ i, P i → ℝ}
    (h : ∀ i p, 1 ≤ w i p) (p : ∀ i, P i) : 1 ≤ ∏ i, w i (p i) :=
  Finset.one_le_prod₀ fun i _ => h i (p i)

private theorem child_weight_le_product {s : ℕ} {P : Fin (s + 1) → Type} {w : ∀ i, P i → ℝ}
    (h : ∀ i p, 1 ≤ w i p) (p : ∀ i, P i) (i : Fin (s + 1)) :
    w i (p i) ≤ ∏ l, w l (p l) :=
  le_prod_of_one_le _ (fun l => h l (p l)) i

private theorem childPlacementWeight_eq_anchor_mul {s : ℕ} {P : Fin (s + 1) → Type}
    (w : ∀ i, P i → ℝ) (p : ChildPositions P) (x : Position) :
    let a : Fin (s + 1) → Position := Fin.cons x (fun i => x + (p.2 i).1)
    let u := Fin.cons p.1 (fun i => (p.2 i).2)
    childPlacementWeight w p =
        (∏ i, (1 + dist (realPosition (a i)) (realPosition (a 0)))) * ∏ i, w i (u i) := by
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, dist_self, add_zero, one_mul,
    childPlacementWeight, Finset.prod_mul_distrib]
  have h (i : Fin s) : dist (realPosition (x + (p.2 i).1)) (realPosition x) =
      ‖realPosition (p.2 i).1‖ := by
    rw [← norm_realPosition_sub, add_sub_cancel_left]
  simp only [h, placementWeight]
  ring

private theorem childGeometry_bound {x y : Position} {F : PlaneField}
    {L W H : ℝ} (hL : 1 ≤ L) (hW : 1 ≤ W) (hH : 1 ≤ H)
    (hd : dist (realPosition x) (realPosition y) ≤ W)
    (hf : FieldWithin y (L * H) F) (hm : fieldMass F ≤ L * H) :
    FieldWithin x ((L + 1) * (W * H)) F ∧ fieldMass F ≤ (L + 1) * (W * H) := by
  have hR : L * H ≤ L * (W * H) := mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (zero_le_one.trans hH) hW) (zero_le_one.trans hL)
  have hD : W ≤ W * H := le_mul_of_one_le_right (zero_le_one.trans hW) hH
  have he : (L + 1) * (W * H) = W * H + L * (W * H) := by ring
  rw [he]
  exact ⟨hf.changeAnchor.mono (add_le_add (hd.trans hD) hR),
    hm.trans (hR.trans (le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans hW) (zero_le_one.trans hH))))⟩

private theorem contractMoment_factor {L H : ℝ} (hL : 1 ≤ L) (hH : 1 ≤ H) (e B : ℕ) :
    ((L * H) ^ 2 * (1 + L * H) ^ e) ^ B ≤
      (L ^ 2 * (1 + L) ^ e) ^ B * H ^ ((2 + e) * B) := by
  have h₁ : 1 + L * H ≤ (1 + L) * H := by nlinarith
  have hL₀ := zero_le_one.trans hL
  have hH₀ := zero_le_one.trans hH
  calc
    _ ≤ ((L * H) ^ 2 * ((1 + L) * H) ^ e) ^ B := by gcongr
    _ = _ := by simp only [pow_mul, pow_add, mul_pow]; ring

/-- One step of the depth induction for (6.58), p. 58. The arbitrary
child moments absorb the finite field and support powers from the
guarded contraction. -/
theorem placedChildControl_of_children {s j : ℕ} {z : ℝ}
    (hd : dressingDefined j z) (hz : 1 + z ≠ 0)
    {P : Fin (s + 1) → Type} (w : ∀ i, P i → ℝ)
    (F : ∀ i, Position → P i → TreeWords) (N : Fin (s + 1) → ℕ)
    (h : ∀ i, PlacedWordControl (w i) (F i) (N i)) :
    PlacedWordControl (childPlacementWeight w) (fun x p => placedChildren j z x p F) (∑ i, N i) := by
  classical
  choose K hK hfields using fun i => (h i).fields
  let L := ∑ i, K i
  have hL : 1 ≤ L :=
    (hK 0).trans (Finset.single_le_sum (fun i _ => zero_le_one.trans (hK i)) (Finset.mem_univ 0))
  have hKle (i : Fin (s + 1)) : K i ≤ L :=
    Finset.single_le_sum (fun i _ => zero_le_one.trans (hK i)) (Finset.mem_univ i)
  let a (x : Position) (p : ChildPositions P) : Fin (s + 1) → Position :=
    Fin.cons x (fun i => x + (p.2 i).1)
  let u (p : ChildPositions P) := Fin.cons p.1 (fun i => (p.2 i).2)
  let W (x : Position) (p : ChildPositions P) :=
    ∏ i, (1 + dist (realPosition (a x p i)) (realPosition (a x p 0)))
  let H (p : ChildPositions P) := ∏ i, w i (u p i)
  let U (x : Position) (p : ChildPositions P) (i : Fin (s + 1)) := F i (a x p i) (u p i)
  have hW x p : 1 ≤ W x p := one_le_prod_anchor _
  have hH p : 1 ≤ H p := one_le_product_child (fun i => (h i).weight_ge_one) _
  have hwh x p : childPlacementWeight w p = W x p * H p := childPlacementWeight_eq_anchor_mul w p x
  have hchild x p i M (hm : M ∈ U x p i) t :
      FieldWithin (a x p i) (L * H p) (M.2.field t) ∧ fieldMass (M.2.field t) ≤ L * H p := by
    have hh := hfields i (a x p i) (u p i) M hm t
    have hle := mul_le_mul (hKle i) (child_weight_le_product (fun i => (h i).weight_ge_one) (u p) i)
      (zero_le_one.trans ((h i).weight_ge_one _)) (zero_le_one.trans hL)
    exact ⟨hh.1.mono hle, hh.2.trans hle⟩
  have heq x p : placedChildren j z x p F = contractChildren j z (U x p) := by
    unfold placedChildren
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  refine ⟨fun p => by rw [hwh 0 p]; exact one_le_mul_of_one_le_of_one_le (hW 0 p) (hH p),
    ?_, ⟨L + 1, by linarith, ?_⟩, ?_⟩
  · intro x p M hm
    rw [heq] at hm
    exact contractChildren_mem_valence_le (fun i M hc => (h i).valence _ _ M hc) hm
  · intro x p M hm t
    rw [heq] at hm
    obtain ⟨i, Q, hQ, v, he⟩ := contractChildren_mem_field hm t
    rw [he, hwh x p]
    have hh := hchild x p i Q hQ v
    have hd := dist_le_prod_anchor (a x p) i
    have hzero : a x p 0 = x := Fin.cons_zero _ _
    rw [hzero] at hd
    exact childGeometry_bound hL (hW x p) (hH p) hd hh.1 hh.2
  · intro m
    let B : ℕ := 1 + ∑ i, 2 * N i
    let e : ℕ := 2 * (m * (s + 1))
    let r : ℕ := m + (2 + e) * B
    obtain ⟨C, hC, hm⟩ := contractChildren_mass_anchor_bound_of_dressingDefined (s := s) hd hz m B
      (by dsimp only [B]; omega)
    choose D hD hmoment using fun i => (h i).moments r
    let A := (L ^ 2 * (1 + L) ^ e) ^ B
    have hA₀ : 0 ≤ A := by
      have hL₀ := zero_le_one.trans hL
      dsimp only [A]
      positivity
    refine ⟨C * A * ∏ i, D i, mul_nonneg (mul_nonneg hC hA₀)
      (Finset.prod_nonneg (fun i _ => hD i)), fun x p => ?_⟩
    have hR := one_le_mul_of_one_le_of_one_le hL (hH p)
    have hR₀ := zero_le_one.trans hR
    have hV (M : Fin (s + 1) → (Σ d : ℕ, PlaneGroupedMonomial d)) (hM : ∀ i, M i ∈ U x p i) :
        (∑ i, 2 * ((M i).1 + 1)) ≤ B := by
      refine (Finset.sum_le_sum fun i _ =>
        Nat.mul_le_mul_left 2 ((h i).valence _ _ (M i) (hM i))).trans ?_
      dsimp only [B]
      omega
    have hvertex := hm (U x p) (a x p) (L * H p) (L * H p) hR hR₀ hV
      (fun i M hM t => (hchild x p i M hM t).1)
      (fun i M hM t => (hchild x p i M hM t).2)
    have hwpos : 0 ≤ H p := zero_le_one.trans (hH p)
    have hA := contractMoment_factor hL (hH p) e B
    have hmass : (∏ i, (U x p i).weightMass) * H p ^ r ≤ ∏ i, D i := by
      rw [show H p ^ r = ∏ i, w i (u p i) ^ r from
        (Finset.prod_pow Finset.univ r (fun i => w i (u p i))).symm, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (TreeWords.weightMass_nonneg _)
        (pow_nonneg (zero_le_one.trans ((h i).weight_ge_one _)) _))
        (fun i _ => hmoment i (a x p i) (u p i))
    rw [heq, hwh x p, mul_pow, ← mul_assoc]
    have hv : (contractChildren j z (U x p)).weightMass * W x p ^ m ≤
        C * (((L * H p) ^ 2 * (1 + L * H p) ^ e) ^ B) * ∏ i, (U x p i).weightMass := by
      dsimp only [W]
      rw [← Finset.prod_pow]
      exact hvertex
    refine (mul_le_mul_of_nonneg_right hv (pow_nonneg hwpos _)).trans ?_
    calc
      _ ≤ (C * (A * H p ^ ((2 + e) * B)) * ∏ i, (U x p i).weightMass) * H p ^ m := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hwpos _)
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hC)
        exact Finset.prod_nonneg (fun _ _ => TreeWords.weightMass_nonneg _)
      _ = C * A * ((∏ i, (U x p i).weightMass) * H p ^ r) := by
        simp only [r, pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (mul_nonneg hC hA₀)

end TiltedIsing.Impl.Reference.GMT17Printed
