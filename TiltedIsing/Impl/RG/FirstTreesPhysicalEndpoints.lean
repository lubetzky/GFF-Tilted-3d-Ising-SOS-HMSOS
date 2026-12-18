-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesMarkings
public import TiltedIsing.Impl.RG.FirstTreesLeafSum
import Mathlib.Tactic

/-! # From occurrence slots to physical support attachment marks

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Different inputs may use the same physical site.
Within an input, the slot-to-site map is injective separately for
each colour. This is precisely the multiplicity needed to replace
independent black/white endpoint sums by support sums.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Sum over one input's occurrence slots is bounded by the sum over
its physical support. Injectivity is only required within that input. -/
theorem firstTreeSlotFibre_sum_le {A V X : Type*} [Fintype A] [DecidableEq V]
    (label : A → V) (position : A → X) (support : V → Finset X)
    (hinj : Function.Injective (fun a => (label a,position a)))
    (hmem : ∀ a, position a ∈ support (label a)) (v : V) (f : X → ℝ≥0∞) :
    (∑ a, if label a = v then f (position a) else 0) ≤ ∑ x ∈ support v, f x := by
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_injOn position
  · intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    exact hinj (Prod.ext (ha'.trans hb'.symm) hab)
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    have ha' := (Finset.mem_filter.mp ha).2
    simpa only [← ha'] using hmem a
  · intro a ha
    exact le_rfl
  · intro x hx hnot
    exact bot_le

/-- The actual norm of every covariance slot is retained in an
oriented black/white endpoint sum. -/
@[expose] noncomputable def firstTreeOrientedEndpointWeight {V : Type*} [LinearOrder V] {q : ℕ}
    (b w : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ) (u v : V) : ℝ≥0∞ :=
  ∑ i, if b i = u then
    ∑ j, if w j = v then ENNReal.ofReal ‖C i j‖ else 0 else 0

/-- The oriented marked covariance sum is bounded by the actual
support-to-support kernel sum. No factorial or input-order count
is used in this endpoint comparison. -/
theorem firstTreeOrientedEndpointWeight_le {V X : Type*} [LinearOrder V] {q : ℕ}
    (b w : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ)
    (black white : Fin q → X) (support : V → Finset X) (k : X → X → ℝ≥0∞)
    (hb : Function.Injective (fun i => (b i,black i)))
    (hw : Function.Injective (fun j => (w j,white j)))
    (hblack : ∀ i, black i ∈ support (b i)) (hwhite : ∀ j, white j ∈ support (w j))
    (hC : ∀ i j, ENNReal.ofReal ‖C i j‖ ≤ k (black i) (white j)) (u v : V) :
    firstTreeOrientedEndpointWeight b w C u v ≤ firstTreeSupportEdge k (support u) (support v) := by
  unfold firstTreeOrientedEndpointWeight firstTreeSupportEdge
  calc
    _ ≤ ∑ i, if b i = u then ∑ y ∈ support v, k (black i) y else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      split_ifs
      · apply le_trans _ (firstTreeSlotFibre_sum_le w white support hw hwhite v (k (black i)))
        apply Finset.sum_le_sum
        intro j hj
        split_ifs
        · exact hC i j
        · exact le_rfl
      · exact le_rfl
    _ ≤ _ := firstTreeSlotFibre_sum_le b black support hb hblack u
      (fun x => ∑ y ∈ support v, k x y)

/-- The two possible black/white orientations of one unordered tree
edge are disjoint, because its endpoint labels are distinct. -/
theorem firstTreeEdgeWeight_ofReal {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (e : ForestPair V) (b w : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ) :
    ENNReal.ofReal (firstTreeEdgeWeight e b w C) =
      firstTreeOrientedEndpointWeight b w C e.1.1 e.1.2 +
        firstTreeOrientedEndpointWeight b w C e.1.2 e.1.1 := by
  classical
  let f : Fin q → Fin q → ℝ := fun i j => ‖C i j‖
  have hf (i j : Fin q) : 0 ≤ f i j := norm_nonneg _
  unfold firstTreeEdgeWeight firstTreeOrientedEndpointWeight
  change ENNReal.ofReal (∑ i, ∑ j,
    if s(b i,w j) = s(e.1.1,e.1.2) then f i j else 0) =
    (∑ i, if b i = e.1.1 then ∑ j, if w j = e.1.2 then ENNReal.ofReal (f i j) else 0 else 0) +
    (∑ i, if b i = e.1.2 then ∑ j, if w j = e.1.1 then ENNReal.ofReal (f i j) else 0 else 0)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => Finset.sum_nonneg (fun j hj => by split_ifs <;> first | exact hf _ _ | exact le_rfl))]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
    (f := fun j : Fin q => if s(b i,w j) = s(e.1.1,e.1.2) then f i j else 0)
    (fun j hj => by split_ifs <;> first | exact hf _ _ | exact le_rfl)]
  have hh (u v : V) : (if b i = u then
      ∑ j, if w j = v then ENNReal.ofReal (f i j) else 0 else 0) =
      ∑ j, if b i = u ∧ w j = v then ENNReal.ofReal (f i j) else 0 := by
    by_cases h : b i = u <;> simp [h]
  rw [hh, hh, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hl : b i = e.1.1 ∧ w j = e.1.2
  · have hr : ¬(b i = e.1.2 ∧ w j = e.1.1) := by
      intro h
      exact (ne_of_lt e.2) (hl.1.symm.trans h.1)
    have he : s(b i,w j) = s(e.1.1,e.1.2) := Sym2.eq_iff.mpr (Or.inl hl)
    rw [if_pos he, if_pos hl, if_neg hr, add_zero]
  · by_cases hr : b i = e.1.2 ∧ w j = e.1.1
    · have he : s(b i,w j) = s(e.1.1,e.1.2) := Sym2.eq_iff.mpr (Or.inr hr)
      rw [if_pos he, if_neg hl, if_pos hr, zero_add]
    · have he : s(b i,w j) ≠ s(e.1.1,e.1.2) := by
        intro h
        exact (Sym2.eq_iff.mp h).elim hl hr
      rw [if_neg he, if_neg hl, if_neg hr, ENNReal.ofReal_zero, zero_add]

/-- With a symmetric common propagator majorant, both contraction
orientations cost at most twice the support-edge weight. -/
theorem firstTreeEdgeWeight_le_support {V X : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (e : ForestPair V) (b w : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ)
    (black white : Fin q → X) (support : V → Finset X) (k : X → X → ℝ≥0∞)
    (hsymm : ∀ x y, k x y = k y x)
    (hb : Function.Injective (fun i => (b i,black i)))
    (hw : Function.Injective (fun j => (w j,white j)))
    (hblack : ∀ i, black i ∈ support (b i)) (hwhite : ∀ j, white j ∈ support (w j))
    (hC : ∀ i j, ENNReal.ofReal ‖C i j‖ ≤ k (black i) (white j)) :
    ENNReal.ofReal (firstTreeEdgeWeight e b w C) ≤
      2*firstTreeSupportEdge k (support e.1.1) (support e.1.2) := by
  rw [firstTreeEdgeWeight_ofReal]
  have h₁ := firstTreeOrientedEndpointWeight_le b w C black white support k hb hw hblack hwhite hC e.1.1 e.1.2
  have h₂ := firstTreeOrientedEndpointWeight_le b w C black white support k hb hw hblack hwhite hC e.1.2 e.1.1
  have he : firstTreeSupportEdge k (support e.1.2) (support e.1.1) =
      firstTreeSupportEdge k (support e.1.1) (support e.1.2) := by
    unfold firstTreeSupportEdge
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    exact hsymm y x
  rw [he] at h₂
  simpa only [two_mul] using add_le_add h₁ h₂

end TiltedIsing.Impl.RG
