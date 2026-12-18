-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.PlanarContourAnimalBudget
public import TiltedIsing.Impl.Ising.ContourKernelGenericPathWeight
public import TiltedIsing.Impl.Ising.ContourKernelFullLatticeCarrier

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

/-! # Planar contour filling, ancestor, and path budgets

The full-lattice contour carrier has the same exponentially small rooted activity estimates as the
cylinder carrier. The constants below use the planar filled-cube radius `5m` from
`FillingGeometryPlanar` (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

open TiltedIsing.Impl.Tetris
open scoped BigOperators

namespace TiltedIsing.Impl.Ising
attribute [local instance] Classical.propDecidable

/-- Boltzmann activity for a planar contour. -/
@[expose] def planarContourActivity (β : ℝ) (γ : PlanarContour) : ℝ :=
  Real.exp (-β * (planarContourSize γ : ℝ))

/-- Source path activity, including the `exp((β/8)m)` factor. -/
@[expose] def planarContourPathActivity (β : ℝ) (γ : PlanarContour) : ℝ :=
  planarContourActivity β γ * Real.exp (β / 8 * (planarContourSize γ : ℝ))

/-- Planar contours are incompatible when their boundaries touch. -/
@[expose] def planarContourIncompatible (γ δ : PlanarContour) : Prop :=
  ∃ p ∈ planarFillingBoundary γ.filling,
    ∃ q ∈ planarFillingBoundary δ.filling,
      p = q ∨ planarPlaquetteGraph.Adj p q

/-- Plaquettes within a coordinate box around a filled cube, retaining all three orientations. -/
@[expose] def planarNearbyPlaquettes (v : Cube) (r : ℕ) : Finset Bond :=
  ((fullLatticeCubeBox r).product (Finset.univ : Finset (Fin 3))).image
    (fun d => (v + d.1, d.2))

/-- Finset form of the finite planar boundary, used for weighted sums. -/
@[expose] def planarContourBoundarySupport (γ : PlanarContour) : Finset Bond :=
  γ.boundary_finite.toFinset

theorem mem_planarContourBoundarySupport (γ : PlanarContour) (p : Bond) :
    p ∈ planarContourBoundarySupport γ ↔ p ∈ planarFillingBoundary γ.filling := by
  simp [planarContourBoundarySupport]

theorem planarContourBoundarySupport_card (γ : PlanarContour) :
    (planarContourBoundarySupport γ).card = planarContourSize γ := by
  change γ.boundary_finite.toFinset.card = _
  exact (Set.ncard_eq_toFinset_card _ γ.boundary_finite).symm

private theorem fullLatticeCubeBox_card (r : ℕ) :
    (fullLatticeCubeBox r).card = (2 * r + 1) ^ 3 := by
  change ((Finset.Icc (-(r : ℤ)) (r : ℤ)).product
    ((Finset.Icc (-(r : ℤ)) (r : ℤ)).product
      (Finset.Icc (-(r : ℤ)) (r : ℤ)))).card = _
  have hI : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [Finset.product_eq_sprod, Finset.card_product, hI]
  ring

theorem planarNearbyPlaquettes_card_le (v : Cube) (r : ℕ) :
    (planarNearbyPlaquettes v r).card ≤ 3 * (2 * r + 1) ^ 3 := by
  calc
    _ ≤ ((fullLatticeCubeBox r).product (Finset.univ : Finset (Fin 3))).card :=
      Finset.card_image_le
    _ = (fullLatticeCubeBox r).card * 3 := by simp
    _ = 3 * (2 * r + 1) ^ 3 := by rw [fullLatticeCubeBox_card]; ring

theorem mem_planarNearbyPlaquettes_of_distance {v : Cube} {p : Bond} {r : ℕ}
    (h : planarDistanceWithin v p.1 r) :
    p ∈ planarNearbyPlaquettes v r := by
  rcases h with ⟨h₁, h₂, h₃⟩
  apply Finset.mem_image.mpr
  refine ⟨(p.1 - v, p.2), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
  · unfold fullLatticeCubeBox
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_Icc.mpr
      have hh : |(p.1 - v).1| ≤ (r : ℤ) := by
        simpa [abs_sub_comm] using h₁
      exact abs_le.mp hh
    · apply Finset.mem_product.mpr
      constructor
      · apply Finset.mem_Icc.mpr
        have hh : |(p.1 - v).2.1| ≤ (r : ℤ) := by
          simpa [abs_sub_comm] using h₂
        exact abs_le.mp hh
      · apply Finset.mem_Icc.mpr
        have hh : |(p.1 - v).2.2| ≤ (r : ℤ) := by
          simpa [abs_sub_comm] using h₃
        exact abs_le.mp hh
  · congr 1
    · congr 1
      ext <;> simp [Prod.add_def, Prod.sub_def]

private theorem planarContourSize_pos (γ : PlanarContour) :
    1 ≤ planarContourSize γ := by
  have hfinite := γ.boundary_finite
  haveI : Fintype ↥(planarFillingBoundary γ.filling) := hfinite.fintype
  have hpos : 0 < planarContourSize γ := by
    dsimp [planarContourSize]
    rw [Set.ncard_eq_toFinset_card _ hfinite]
    exact Finset.card_pos.mpr ⟨γ.boundary_nonempty.choose,
      hfinite.mem_toFinset.mpr γ.boundary_nonempty.choose_spec⟩
  exact Nat.succ_le_iff.mpr hpos

/-- Root count for planar contours filling one prescribed cube. -/
theorem planarFillingRootCount (s : Finset PlanarContour) (v : Cube) (m : ℕ) :
    (s.filter fun γ => γ.filling v = true ∧ planarContourSize γ = m).card ≤
      3 * 11 ^ 3 * m ^ 3 * 324 ^ (m - 1) := by
  classical
  let t := s.filter fun γ => γ.filling v = true ∧ planarContourSize γ = m
  let roots := planarNearbyPlaquettes v (5 * m)
  let fiber := fun p => s.filter fun γ =>
    p ∈ planarFillingBoundary γ.filling ∧ planarContourSize γ = m
  have ht : t ⊆ roots.biUnion fiber := by
    intro γ hγ
    have h := (Finset.mem_filter.mp hγ).2
    obtain ⟨p, hp, hnear⟩ := planarContour_filledCube_near γ v h.1
    apply Finset.mem_biUnion.mpr
    refine ⟨p, ?_, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hγ).1, hp, h.2⟩⟩
    simpa [roots, h.2] using mem_planarNearbyPlaquettes_of_distance hnear
  by_cases hm : m = 0
  · subst m
    have he : t = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro γ hγ
      have hsize := (Finset.mem_filter.mp hγ).2.2
      have hpos := planarContourSize_pos γ
      omega
    change t.card ≤ _
    rw [he]
    simp
  · have hmpos : 1 ≤ m := by omega
    have hnearCard : roots.card ≤ 3 * 11 ^ 3 * m ^ 3 := by
      calc
        roots.card ≤ 3 * (2 * (5 * m) + 1) ^ 3 := planarNearbyPlaquettes_card_le _ _
        _ ≤ 3 * (11 * m) ^ 3 := by
          apply Nat.mul_le_mul_left
          gcongr
          omega
        _ = 3 * 11 ^ 3 * m ^ 3 := by ring
    calc
      t.card ≤ (roots.biUnion fiber).card := Finset.card_le_card ht
      _ ≤ ∑ p ∈ roots, (fiber p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ roots, 18 ^ (2 * (m - 1)) := by
        apply Finset.sum_le_sum
        intro p hp
        exact planarRootedContourCount s p m
      _ = roots.card * 18 ^ (2 * (m - 1)) := by simp
      _ ≤ (3 * 11 ^ 3 * m ^ 3) * 18 ^ (2 * (m - 1)) :=
        Nat.mul_le_mul_right _ hnearCard
      _ = 3 * 11 ^ 3 * m ^ 3 * 324 ^ (m - 1) := by
        rw [show (18 : ℕ) ^ (2 * (m - 1)) = 324 ^ (m - 1) by
          rw [show 324 = 18 ^ 2 by norm_num, ← pow_mul]]

/-- The mass factor is absorbed by one unit of exponential decay. -/
private theorem planarActivity_mass_le (β : ℝ) (γ : PlanarContour) :
    planarContourActivity β γ * Real.exp (β / 8 * (planarContourSize γ : ℝ)) *
      (planarContourSize γ : ℝ) ≤
      Real.exp (-(7 * β / 8 - 1) * (planarContourSize γ : ℝ)) := by
  have hm : (planarContourSize γ : ℝ) ≤ Real.exp (planarContourSize γ : ℝ) := by
    linarith [Real.add_one_le_exp (planarContourSize γ : ℝ)]
  have hcoef : 0 ≤ planarContourActivity β γ *
      Real.exp (β / 8 * (planarContourSize γ : ℝ)) := by
    unfold planarContourActivity
    positivity
  calc
    _ ≤ planarContourActivity β γ *
        Real.exp (β / 8 * (planarContourSize γ : ℝ)) *
        Real.exp (planarContourSize γ : ℝ) :=
      mul_le_mul_of_nonneg_left hm hcoef
    _ = _ := by
      rw [planarContourActivity, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

/-- Per-cube filling activity bound on the planar carrier. -/
theorem planarFillingWeight_sum_le (s : Finset PlanarContour) (v : Cube)
    (β : ℝ) (hβ : 1000 ≤ β) :
    (∑ γ ∈ s with γ.filling v = true,
      planarContourActivity β γ *
        Real.exp (β / 8 * (planarContourSize γ : ℝ)) *
        (planarContourSize γ : ℝ)) ≤
      (6 * 11 ^ 3) * Real.exp (-β / 2) := by
  let t := s.filter fun γ => γ.filling v = true
  let D : ℝ := 3 * 11 ^ 3
  let α : ℝ := 7 * β / 8 - 4
  have hα : 871 ≤ α := by dsimp [α]; linarith
  have hexp : 872 ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
  have hsmall : Real.exp (-α) ≤ 1 / 872 := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hexp
  have hr : 324 * Real.exp (-α) ≤ 1 / 2 := by linarith
  have hslice (m : ℕ) :
      (∑ γ ∈ t with planarContourSize γ = m,
        planarContourActivity β γ *
          Real.exp (β / 8 * (planarContourSize γ : ℝ)) *
          (planarContourSize γ : ℝ)) ≤
      D * ((324 : ℝ) ^ (m - 1) * Real.exp (-α * (m : ℝ))) := by
    have hc : ((t.filter fun γ => planarContourSize γ = m).card : ℝ) ≤
        D * (m : ℝ) ^ 3 * (324 : ℝ) ^ (m - 1) := by
      have hn := planarFillingRootCount s v m
      have hn' : ((s.filter fun γ => γ.filling v = true ∧
          planarContourSize γ = m).card : ℝ) ≤
          (3 : ℝ) * 11 ^ 3 * (m : ℝ) ^ 3 * 324 ^ (m - 1) := by exact_mod_cast hn
      simpa [t, D, Finset.filter_filter, and_comm] using hn'
    have hmexp : (m : ℝ) ^ 3 ≤ Real.exp (3 * (m : ℝ)) := by
      have h : (m : ℝ) ≤ Real.exp (m : ℝ) := by
        linarith [Real.add_one_le_exp (m : ℝ)]
      calc
        _ ≤ (Real.exp (m : ℝ)) ^ 3 := by gcongr
        _ = _ := by rw [← Real.exp_nat_mul]; norm_num
    have hpoly : (m : ℝ) ^ 3 *
        Real.exp (-(7 * β / 8 - 1) * (m : ℝ)) ≤ Real.exp (-α * (m : ℝ)) := by
      calc
        _ ≤ Real.exp (3 * (m : ℝ)) *
            Real.exp (-(7 * β / 8 - 1) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hmexp (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [α]; ring
    calc
      _ ≤ ∑ γ ∈ t with planarContourSize γ = m,
          Real.exp (-(7 * β / 8 - 1) * (planarContourSize γ : ℝ)) := by
        apply Finset.sum_le_sum
        intro γ hγ
        have hm := (Finset.mem_filter.mp hγ).2
        simpa only [hm] using planarActivity_mass_le β γ
      _ = ((t.filter fun γ => planarContourSize γ = m).card : ℝ) *
          Real.exp (-(7 * β / 8 - 1) * (m : ℝ)) := by
        calc
          _ = ∑ γ ∈ t.filter (fun γ => planarContourSize γ = m),
              Real.exp (-(7 * β / 8 - 1) * (m : ℝ)) := by
            apply Finset.sum_congr rfl
            intro γ hγ
            have hsize := (Finset.mem_filter.mp hγ).2
            simp [hsize]
          _ = _ := by simp
      _ ≤ (D * (m : ℝ) ^ 3 * (324 : ℝ) ^ (m - 1)) *
          Real.exp (-(7 * β / 8 - 1) * (m : ℝ)) :=
        mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)
      _ = (D * (324 : ℝ) ^ (m - 1)) *
          ((m : ℝ) ^ 3 * Real.exp (-(7 * β / 8 - 1) * (m : ℝ))) := by ring
      _ ≤ (D * (324 : ℝ) ^ (m - 1)) * Real.exp (-α * (m : ℝ)) := by
        apply mul_le_mul_of_nonneg_left hpoly
        dsimp [D]
        positivity
      _ = _ := by ring
  have hsum := finiteMassWeight_sum_le t planarContourSize
    (fun γ => planarContourActivity β γ *
      Real.exp (β / 8 * (planarContourSize γ : ℝ)) *
      (planarContourSize γ : ℝ))
    (fun γ hγ => planarContourSize_pos γ) D (by dsimp [D]; positivity)
    α hr hslice
  calc
    _ ≤ D * (2 * Real.exp (-α)) := by
      simpa [t, Finset.sum_filter] using hsum
    _ ≤ D * (2 * Real.exp (-β / 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [D]; positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      dsimp [α]
      linarith
    _ = (6 * 11 ^ 3) * Real.exp (-β / 2) := by dsimp [D]; ring

/-- Incompatible planar contours obey the uniform ancestor estimate. -/
theorem planarIncompatibleWeight_sum_le (s : Finset PlanarContour)
    (γ : PlanarContour) (α : ℝ) (hr : 324 * Real.exp (-α) ≤ 1 / 2) :
    (∑ δ ∈ s with planarContourIncompatible γ δ,
      Real.exp (-α * (planarContourSize δ : ℝ))) ≤
      (38 * Real.exp (-α)) * (planarContourSize γ : ℝ) := by
  let closedNeighbors (p : Bond) : Finset Bond :=
    insert p (planarPlaquetteNeighbor_card_le p).1.toFinset
  have hclosedCard (p : Bond) : (closedNeighbors p).card ≤ 19 := by
    let t := (planarPlaquetteNeighbor_card_le p).1.toFinset
    calc
      _ ≤ t.card + 1 := by
        change (insert p t).card ≤ t.card + 1
        exact Finset.card_insert_le _ _
      _ = 1 + t.card := by omega
      _ = 1 + (planarPlaquetteGraph.neighborSet p).ncard := by
        change 1 + (planarPlaquetteNeighbor_card_le p).1.toFinset.card = _
        rw [← Set.ncard_eq_toFinset_card _ (planarPlaquetteNeighbor_card_le p).1]
      _ ≤ 19 := by
        have hdeg := (planarPlaquetteNeighbor_card_le p).2
        omega
  have hmem (p q : Bond) :
      q ∈ closedNeighbors p ↔ p = q ∨ planarPlaquetteGraph.Adj p q := by
    simp [closedNeighbors, SimpleGraph.mem_neighborSet, eq_comm]
  let w := fun δ : PlanarContour => Real.exp (-α * (planarContourSize δ : ℝ))
  have hterm (δ : PlanarContour) :
      (if planarContourIncompatible γ δ then w δ else 0) ≤
        ∑ p ∈ planarContourBoundarySupport γ,
          ∑ q ∈ closedNeighbors p,
            if q ∈ planarContourBoundarySupport δ then w δ else 0 := by
    by_cases hi : planarContourIncompatible γ δ
    · rw [if_pos hi]
      rcases hi with ⟨p, hp, q, hq, hnear⟩
      have hq' : q ∈ closedNeighbors p := (hmem p q).2 hnear
      have hp' : p ∈ planarContourBoundarySupport γ :=
        (mem_planarContourBoundarySupport γ p).2 hp
      have hq'' : q ∈ planarContourBoundarySupport δ :=
        (mem_planarContourBoundarySupport δ q).2 hq
      have hinner : w δ ≤ ∑ q' ∈ closedNeighbors p,
          if q' ∈ planarContourBoundarySupport δ then w δ else 0 := by
        simpa only [if_pos hq''] using Finset.single_le_sum
          (f := fun q' => if q' ∈ planarContourBoundarySupport δ then w δ else 0)
          (fun _ _ => by split_ifs <;> positivity) hq'
      exact hinner.trans (Finset.single_le_sum
        (f := fun p => ∑ q ∈ closedNeighbors p,
          if q ∈ planarContourBoundarySupport δ then w δ else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) hp')
    · rw [if_neg hi]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs <;> positivity
  calc
    _ = ∑ δ ∈ s, if planarContourIncompatible γ δ then w δ else 0 := by
      simp [w, Finset.sum_filter]
    _ ≤ ∑ δ ∈ s, ∑ p ∈ planarContourBoundarySupport γ,
        ∑ q ∈ closedNeighbors p,
          if q ∈ planarContourBoundarySupport δ then w δ else 0 :=
      Finset.sum_le_sum fun δ _ => hterm δ
    _ = ∑ p ∈ planarContourBoundarySupport γ,
        ∑ q ∈ closedNeighbors p, ∑ δ ∈ s,
          if q ∈ planarContourBoundarySupport δ then w δ else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ planarContourBoundarySupport γ,
        ∑ _q ∈ closedNeighbors p, 2 * Real.exp (-α) := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro q hq
      simpa [w, Finset.sum_filter, mem_planarContourBoundarySupport] using
        planarRootWeight_sum_le s q α hr
    _ ≤ ∑ _p ∈ planarContourBoundarySupport γ, 19 * (2 * Real.exp (-α)) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hclosedCard p
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [planarContourBoundarySupport_card γ]
      ring

private theorem finiteRestrictedSum_le_planar {ι : Type*} (s : Finset ι)
    (P : ι → Prop) (f : ι → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hs : Summable (fun x : {x // P x} => f x.val)) :
    (∑ x ∈ s with P x, f x) ≤ ∑' x : {x // P x}, f x.val := by
  rw [← Finset.sum_subtype_eq_sum_filter]
  exact hs.sum_le_tsum _ (fun x _ => hf x.val)

/-- Activity times mass on a planar contour, including the path reserve. -/
private theorem planarActivityMass_le (β : ℝ) (γ : PlanarContour) :
    planarContourPathActivity β γ * (planarContourSize γ : ℝ) ≤
      Real.exp (-(7 * β / 8 - 1) * (planarContourSize γ : ℝ)) := by
  simpa [planarContourPathActivity] using planarActivity_mass_le β γ

/-- Ancestor budget for the planar contour carrier. -/
theorem planarAncestorBudget :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∃ κβ : ℝ, 0 ≤ κβ ∧ κβ < 1 / 2 ∧
        ∀ γ : PlanarContour,
          Summable (fun δ : {δ : PlanarContour // planarContourIncompatible γ δ} =>
            planarContourPathActivity β δ.val * (planarContourSize δ.val : ℝ)) ∧
          (∑' δ : {δ : PlanarContour // planarContourIncompatible γ δ},
            planarContourPathActivity β δ.val * (planarContourSize δ.val : ℝ)) ≤
            κβ * (planarContourSize γ : ℝ) := by
  refine ⟨1000, by norm_num, ?_⟩
  intro β hβ
  let α := 7 * β / 8 - 1
  have hα : 874 ≤ α := by dsimp [α]; linarith
  have he : 875 ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
  have hsmall : Real.exp (-α) ≤ 1 / 875 := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) he
  have hr : 324 * Real.exp (-α) ≤ 1 / 2 := by linarith
  refine ⟨38 * Real.exp (-α), by positivity, by linarith, ?_⟩
  intro γ
  let f := fun δ : {δ : PlanarContour // planarContourIncompatible γ δ} =>
    planarContourPathActivity β δ.val * (planarContourSize δ.val : ℝ)
  have hf : 0 ≤ f := fun δ => by
    dsimp [f, planarContourPathActivity, planarContourActivity]
    positivity
  have hsum (s : Finset {δ : PlanarContour // planarContourIncompatible γ δ}) :
      ∑ δ ∈ s, f δ ≤ (38 * Real.exp (-α)) * (planarContourSize γ : ℝ) := by
    let t := s.image Subtype.val
    have ht : t.filter (planarContourIncompatible γ) = t := by
      apply Finset.filter_eq_self.mpr
      intro δ hδ
      rcases Finset.mem_image.mp hδ with ⟨δ, _, rfl⟩
      exact δ.property
    calc
      _ ≤ ∑ δ ∈ s, Real.exp (-α * (planarContourSize δ.val : ℝ)) := by
        apply Finset.sum_le_sum
        intro δ hδ
        exact planarActivityMass_le β δ.val
      _ = ∑ δ ∈ t, Real.exp (-α * (planarContourSize δ : ℝ)) := by
        rw [Finset.sum_image]
        exact fun _ _ _ _ h => Subtype.ext h
      _ = ∑ δ ∈ t with planarContourIncompatible γ δ,
          Real.exp (-α * (planarContourSize δ : ℝ)) := by rw [ht]
      _ ≤ _ := planarIncompatibleWeight_sum_le t γ α hr
  exact ⟨summable_of_sum_le hf hsum, Real.tsum_le_of_sum_le hf hsum⟩

/-- Numerical transfer bound for the planar contour path-weight series. -/
theorem planarContourPathWeightBound :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∃ κβ : ℝ, 0 ≤ κβ ∧ κβ < 1 / 2 ∧
          ∀ (s : Finset PlanarContour) (A : Finset Cube),
            Summable (contourWindowPathLevel
              (fun γ δ : s => if planarContourIncompatible γ.val δ.val
                then planarContourPathActivity β δ.val else 0)
              (fun γ : s => planarContourPathActivity β γ.val)
              (fun v γ => γ.val.filling v = true) A) ∧
            (∑' n, contourWindowPathLevel
              (fun γ δ : s => if planarContourIncompatible γ.val δ.val
                then planarContourPathActivity β δ.val else 0)
              (fun γ : s => planarContourPathActivity β γ.val)
              (fun v γ => γ.val.filling v = true) A n) ≤
              C * (A.card : ℝ) * Real.exp (-c * β) / (1 - κβ) := by
  obtain ⟨β₀a, hβ₀a, ha⟩ := planarAncestorBudget
  refine ⟨max 1000 β₀a, 12 * 11 ^ 3, 1 / 2,
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), by positivity, by norm_num, ?_⟩
  intro β hβ
  have hβlarge : 1000 ≤ β := (le_max_left _ _).trans hβ
  have hβa : β₀a ≤ β := (le_max_right _ _).trans hβ
  have hβnonneg : 0 ≤ β := by linarith
  obtain ⟨κ, hκ, hκ', hbudget⟩ := ha β hβa
  refine ⟨κ, hκ, hκ', ?_⟩
  intro s A
  classical
  let w := fun γ : s => planarContourPathActivity β γ.val
  let m := fun γ : s => (planarContourSize γ.val : ℝ)
  let hits : Cube → s → Prop := fun v γ => γ.val.filling v = true
  let T := fun γ δ : s => if planarContourIncompatible γ.val δ.val then w δ else 0
  let η : ℝ := (6 * 11 ^ 3) * Real.exp (-β / 2)
  have hw (γ : s) : 0 ≤ w γ := by
    dsimp [w, planarContourPathActivity, planarContourActivity]
    positivity
  have hm (γ : s) : 1 ≤ m γ := by
    change (1 : ℝ) ≤ (planarContourSize γ.val : ℝ)
    exact_mod_cast planarContourSize_pos γ.val
  have hT (γ δ : s) : 0 ≤ T γ δ := by
    dsimp [T]
    split_ifs
    · exact hw δ
    · rfl
  have hancestor (γ : s) : (∑ δ : s, T γ δ * m δ) ≤ κ * m γ := by
    have h := hbudget γ.val
    have hle := finiteRestrictedSum_le_planar s
      (fun δ => planarContourIncompatible γ.val δ)
      (fun δ => planarContourPathActivity β δ * (planarContourSize δ : ℝ))
      (fun δ => by
        dsimp [planarContourPathActivity, planarContourActivity]
        positivity) h.1
    have heq : (∑ δ : s, T γ δ * m δ) =
        ∑ δ ∈ s with planarContourIncompatible γ.val δ,
          planarContourPathActivity β δ * (planarContourSize δ : ℝ) := by
      symm
      rw [Finset.sum_filter,
        Finset.sum_subtype (p := fun δ => δ ∈ s) s (by simp)]
      apply Finset.sum_congr rfl
      intro δ hδ
      dsimp [T, w, m]
      split_ifs <;> ring
    exact heq ▸ hle.trans h.2
  have hfilling (v : Cube) (_hv : v ∈ A) :
      (∑ γ : s, if hits v γ then w γ * m γ else 0) ≤ η := by
    have heq : (∑ γ : s, if hits v γ then w γ * m γ else 0) =
        ∑ γ ∈ s with γ.filling v = true,
          planarContourPathActivity β γ * (planarContourSize γ : ℝ) := by
      symm
      rw [Finset.sum_filter,
        Finset.sum_subtype (p := fun γ => γ ∈ s) s (by simp)]
    rw [heq]
    have hf := planarFillingWeight_sum_le s v β hβlarge
    simpa [planarContourPathActivity, planarContourActivity] using hf
  have hh := contourCarrierPathWeightBound_of_budgets T w m hits A κ η
    hT hw hm hκ (by linarith) (by dsimp [η]; positivity) hancestor (by
      intro v hv
      convert hfilling v hv using 1
      apply Finset.sum_congr rfl
      intro γ hγ
      by_cases h : hits v γ <;> simp [h])
  refine ⟨hh.1, hh.2.trans_eq ?_⟩
  congr 1
  dsimp [η]
  rw [show -(1 / 2 : ℝ) * β = -β / 2 by ring]
  ring

end TiltedIsing.Impl.Ising
end
