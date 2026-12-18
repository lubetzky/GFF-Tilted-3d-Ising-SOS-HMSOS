-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.FillingGeometry
public import TiltedIsing.Impl.Ising.ContourGas

import Mathlib.Tactic

/-!
# Bridge from the physical cylinder to a matching cylinder

For the physical period subgroup `Γ`, a closed finite-cylinder contour descends to the infinite
matching cylinder whenever `Γ_M = Γ`. Its zero-end filling agrees on every lifted cube with the
finite-cylinder filling (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

private theorem periodic_add_bridge (τ : Cube → Bool) {v w : Cube}
    (hv : Function.Periodic τ v) (hw : Function.Periodic τ w) :
    Function.Periodic τ (v + w) := by
  intro c
  calc
    τ (c + (v + w)) = τ ((c + w) + v) := by congr 1 <;> abel
    _ = τ (c + w) := hv (c + w)
    _ = τ c := hw c

private theorem closedContourConfig_periodic (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (τ : Cube → Bool) (hτ : IsClosedContourConfig n Θ₁ Θ₂ M τ)
    (v : Cube) (hv : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v) :
    Function.Periodic τ v := by
  rcases hv with ⟨a, b, rfl⟩
  let N : ℤ := (n : ℕ)
  let A : ℤ := (Θ₁ : ℕ)
  let B : ℤ := (Θ₂ : ℕ)
  let g₁ : Cube := (N, 0, -A)
  let g₂ : Cube := (0, N, -B)
  have hp₁ : Function.Periodic τ g₁ := by
    intro c
    rcases c with ⟨x, y, z⟩
    simpa [g₁, N, A, Prod.mk_add_mk, sub_eq_add_neg] using
      (hτ.1 (x, y, z)).1
  have hp₂ : Function.Periodic τ g₂ := by
    intro c
    rcases c with ⟨x, y, z⟩
    simpa [g₂, N, B, Prod.mk_add_mk, sub_eq_add_neg] using
      (hτ.1 (x, y, z)).2
  have hrepr : (a * N, b * N, -(a * A) - b * B) = a • g₁ + b • g₂ := by
    ext <;> simp [g₁, g₂, Prod.smul_def] <;> ring
  rw [hrepr]
  exact periodic_add_bridge τ (hp₁.zsmul a) (hp₂.zsmul b)

/-- Choose a representative to evaluate a finite-cylinder configuration on the matching
cylinder. Well-definedness is proved by `finiteCylinderContourMatching` below. -/
noncomputable def finiteCylinderConfigDescend
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (τ : Cube → Bool) (q : MatchingCylinderCube P) : Bool :=
  τ (QuotientAddGroup.mk_surjective q).choose

theorem finiteCylinderConfigDescend_mk
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (τ : Cube → Bool)
    (hτ : ∀ v ∈ matchingPeriodLattice P, Function.Periodic τ v)
    (c : Cube) :
    finiteCylinderConfigDescend P τ
      (QuotientAddGroup.mk c : MatchingCylinderCube P) = τ c := by
  classical
  let q : MatchingCylinderCube P := QuotientAddGroup.mk c
  change τ (QuotientAddGroup.mk_surjective q).choose = τ c
  let r := (QuotientAddGroup.mk_surjective q).choose
  have hr : (QuotientAddGroup.mk r : MatchingCylinderCube P) = q :=
    (QuotientAddGroup.mk_surjective q).choose_spec
  have hmem : r - c ∈ matchingPeriodLattice P :=
    QuotientAddGroup.eq_iff_sub_mem.mp hr
  have hstep := hτ (r - c) hmem c
  have heq : c + (r - c) = r := by abel
  rw [heq] at hstep
  exact hstep

private theorem closedContourConfig_periodic_normalize (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (τ : Cube → Bool) (hτ : IsClosedContourConfig n Θ₁ Θ₂ M τ)
    (x y z : ℤ) :
    τ (x, y, z) = τ
      (x % (n : ℕ), y % (n : ℕ),
        z + (x / (n : ℕ)) * (Θ₁ : ℕ) + (y / (n : ℕ)) * (Θ₂ : ℕ)) := by
  let N : ℤ := (n : ℕ)
  let A : ℤ := (Θ₁ : ℕ)
  let B : ℤ := (Θ₂ : ℕ)
  have hp₁ : Function.Periodic τ (N, 0, -A) := by
    intro c
    rcases c with ⟨x, y, z⟩
    simpa [N, A, Prod.mk_add_mk, sub_eq_add_neg] using
      (hτ.1 (x, y, z)).1
  have hp₂ : Function.Periodic τ (0, N, -B) := by
    intro c
    rcases c with ⟨x, y, z⟩
    simpa [N, B, Prod.mk_add_mk, sub_eq_add_neg] using
      (hτ.1 (x, y, z)).2
  have hx : x % N + (x / N) * N = x := by
    rw [mul_comm]
    exact Int.emod_add_mul_ediv x N
  have hy : y % N + (y / N) * N = y := by
    rw [mul_comm]
    exact Int.emod_add_mul_ediv y N
  have hpx := (hp₁.zsmul (x / N)) (x % N, y, z + (x / N) * A)
  have hpy := (hp₂.zsmul (y / N))
    (x % N, y % N, z + (x / N) * A + (y / N) * B)
  have hz₁ : z + (x / N) * A - (x / N) * A = z := by ring
  have hz₂ : z + (x / N) * A + (y / N) * B - (y / N) * B =
      z + (x / N) * A := by ring
  calc
    τ (x, y, z) = τ
        (x % N + (x / N) * N, y,
          z + (x / N) * A - (x / N) * A) := by rw [hx, hz₁]
    _ = τ (x % N, y, z + (x / N) * A) := by simpa [Prod.smul_def] using hpx
    _ = τ (x % N, y % N + (y / N) * N,
          z + (x / N) * A + (y / N) * B - (y / N) * B) := by rw [hy, hz₂]
    _ = τ (x % N, y % N, z + (x / N) * A + (y / N) * B) := by
          simpa [Prod.smul_def] using hpy

private def physicalCylinderCubeBox (n Θ₁ Θ₂ : ℕ+) (M : ℕ) : Set Cube :=
  Set.Ico (0 : ℤ) (n : ℕ) ×ˢ
    (Set.Ico (0 : ℤ) (n : ℕ) ×ˢ
      Set.Icc (-(M : ℤ) - (Θ₁ : ℕ) - (Θ₂ : ℕ)) (M : ℤ))

private theorem physicalCylinderCubeBox_finite (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    (physicalCylinderCubeBox n Θ₁ Θ₂ M).Finite := by
  let X : Set ℤ := Set.Ico 0 (n : ℕ)
  let Y : Set ℤ := Set.Ico 0 (n : ℕ)
  let Z : Set ℤ := Set.Icc (-(M : ℤ) - (Θ₁ : ℕ) - (Θ₂ : ℕ)) (M : ℤ)
  have hX : X.Finite := Set.finite_Ico _ _
  have hY : Y.Finite := Set.finite_Ico _ _
  have hZ : Z.Finite := Set.finite_Icc _ _
  have hprod : (X ×ˢ (Y ×ˢ Z)).Finite := hX.prod (hY.prod hZ)
  apply hprod.subset
  intro c hc
  change c.1 ∈ X ∧ c.2.1 ∈ Y ∧ c.2.2 ∈ Z at hc
  change c.1 ∈ Set.Ico (0 : ℤ) (n : ℕ) ∧
    c.2.1 ∈ Set.Ico (0 : ℤ) (n : ℕ) ∧
      c.2.2 ∈ Set.Icc (-(M : ℤ) - (Θ₁ : ℕ) - (Θ₂ : ℕ)) (M : ℤ)
  exact hc

private theorem normalized_true_cube_in_box (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (τ : Cube → Bool) (hτ : IsClosedContourConfig n Θ₁ Θ₂ M τ)
    (c : Cube) (hc : τ c = true)
    (hxy : 0 ≤ c.1 ∧ c.1 < (n : ℕ) ∧ 0 ≤ c.2.1 ∧ c.2.1 < (n : ℕ)) :
    c ∈ physicalCylinderCubeBox n Θ₁ Θ₂ M := by
  rcases c with ⟨x, y, z⟩
  rcases hxy with ⟨hx₀, hxn, hy₀, hyn⟩
  have hnotbot : ¬ TiltedIsing.InBottomSlab n Θ₁ Θ₂ M (x, y, z) := by
    intro hb
    have hfalse := hτ.2.1 (x, y, z) hb
    simp [hc] at hfalse
  have hnottop : ¬ TiltedIsing.InTopSlab n Θ₁ Θ₂ M (x, y, z) := by
    intro ht
    have hfalse := hτ.2.2.1 (x, y, z) ht
    simp [hc] at hfalse
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have ht₁ : (0 : ℝ) < (Θ₁ : ℕ) := by exact_mod_cast Θ₁.pos
  have ht₂ : (0 : ℝ) < (Θ₂ : ℕ) := by exact_mod_cast Θ₂.pos
  have hxR₀ : 0 ≤ (x : ℝ) := by exact_mod_cast hx₀
  have hxRN : (x : ℝ) < (n : ℕ) := by exact_mod_cast hxn
  have hyR₀ : 0 ≤ (y : ℝ) := by exact_mod_cast hy₀
  have hyRN : (y : ℝ) < (n : ℕ) := by exact_mod_cast hyn
  have harg₁ : 0 ≤ ((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1 / 2) := by positivity
  have harg₂ : 0 ≤ ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1 / 2) := by positivity
  have hxplus : (x : ℝ) + 1 ≤ (n : ℕ) := by
    have hxn' : x < (n : ℕ) := by exact_mod_cast hxn
    have hxInt : x + 1 ≤ (n : ℕ) := by omega
    exact_mod_cast hxInt
  have hyplus : (y : ℝ) + 1 ≤ (n : ℕ) := by
    have hyn' : y < (n : ℕ) := by exact_mod_cast hyn
    have hyInt : y + 1 ≤ (n : ℕ) := by omega
    exact_mod_cast hyInt
  have hnum_le :
      ((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1 / 2) ≤
      (((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ)) * (n : ℕ) := by
    have h₁ := mul_le_mul_of_nonneg_left (by linarith : (x : ℝ) + 1 / 2 ≤ (n : ℕ))
      (le_of_lt ht₁)
    have h₂ := mul_le_mul_of_nonneg_left (by linarith : (y : ℝ) + 1 / 2 ≤ (n : ℕ))
      (le_of_lt ht₂)
    nlinarith
  have hS₀ : 0 ≤
      (((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1 / 2)) / (n : ℕ) := by
    exact div_nonneg (add_nonneg harg₁ harg₂) (le_of_lt hn)
  have hSle :
      (((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1 / 2)) / (n : ℕ) ≤
      (Θ₁ : ℕ) + (Θ₂ : ℕ) := (div_le_iff₀ hn).2 hnum_le
  have hbotReal :
      -(M : ℝ) -
        (((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1 / 2) +
          ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1 / 2)) / (n : ℕ) ≤ (z : ℝ) + 1 / 2 := by
    have := hnotbot
    simp only [TiltedIsing.InBottomSlab, not_lt] at this
    exact this
  have htopReal : (z : ℝ) + 1 / 2 ≤ (M : ℝ) -
      (((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1 / 2)) / (n : ℕ) := by
    have := hnottop
    simp only [TiltedIsing.InTopSlab, not_lt] at this
    exact this
  have hzlo : -(M : ℤ) - (Θ₁ : ℕ) - (Θ₂ : ℕ) ≤ z := by
    by_contra h
    have hzInt : z ≤ -(M : ℤ) - (Θ₁ : ℕ) - (Θ₂ : ℕ) - 1 := by omega
    have hzReal : (z : ℝ) ≤ -(M : ℝ) - (Θ₁ : ℕ) - (Θ₂ : ℕ) - 1 := by
      exact_mod_cast hzInt
    linarith
  have hzhi : z ≤ (M : ℤ) := by
    by_contra h
    have hzInt : (M : ℤ) + 1 ≤ z := by omega
    have hzReal : (M : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hzInt
    linarith
  change x ∈ Set.Ico (0 : ℤ) (n : ℕ) ∧
    y ∈ Set.Ico (0 : ℤ) (n : ℕ) ∧
      z ∈ Set.Icc (-(M : ℤ) - (Θ₁ : ℕ) - (Θ₂ : ℕ)) (M : ℤ)
  exact ⟨⟨hx₀, hxn⟩, ⟨⟨hy₀, hyn⟩, ⟨hzlo, hzhi⟩⟩⟩

theorem finiteCylinderConfigDescend_true_finite (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (τ : Cube → Bool) (hτ : IsClosedContourConfig n Θ₁ Θ₂ M τ)
    (hΓ : ∀ v, v ∈ matchingPeriodLattice P ↔ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v) :
    ({q | finiteCylinderConfigDescend P τ q = true}).Finite := by
  classical
  apply (physicalCylinderCubeBox_finite n Θ₁ Θ₂ M).image
    (fun c : Cube => (QuotientAddGroup.mk c : MatchingCylinderCube P)) |>.subset
  intro q hq
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective q
  have hτr : τ r = true := by
    have hmk := finiteCylinderConfigDescend_mk P τ
      (fun v hv => closedContourConfig_periodic n Θ₁ Θ₂ M τ hτ v ((hΓ v).mp hv)) r
    rw [← hr] at hq
    simpa [hmk] using hq
  rcases r with ⟨x, y, z⟩
  let c₀ : Cube :=
    (x % (n : ℕ), y % (n : ℕ),
      z + (x / (n : ℕ)) * (Θ₁ : ℕ) + (y / (n : ℕ)) * (Θ₂ : ℕ))
  have hnorm : τ (x, y, z) = τ c₀ :=
    closedContourConfig_periodic_normalize n Θ₁ Θ₂ M τ hτ x y z
  have hc₀ : τ c₀ = true := by simpa [c₀] using hnorm.symm.trans hτr
  have hxy : 0 ≤ c₀.1 ∧ c₀.1 < (n : ℕ) ∧ 0 ≤ c₀.2.1 ∧ c₀.2.1 < (n : ℕ) := by
    simp only [c₀]
    exact ⟨Int.emod_nonneg _ (by exact_mod_cast n.pos.ne'),
      Int.emod_lt_of_pos _ (by exact_mod_cast n.pos),
      Int.emod_nonneg _ (by exact_mod_cast n.pos.ne'),
      Int.emod_lt_of_pos _ (by exact_mod_cast n.pos)⟩
  have hbox := normalized_true_cube_in_box n Θ₁ Θ₂ M τ hτ c₀ hc₀ hxy
  have hperiod : TiltedIsing.InPeriodLattice n Θ₁ Θ₂
      ((x, y, z) - c₀) := by
    refine ⟨x / (n : ℕ), y / (n : ℕ), ?_⟩
    dsimp [c₀]
    have hx : x % (n : ℕ) + (x / (n : ℕ)) * (n : ℕ) = x := by
      rw [mul_comm]
      exact Int.emod_add_mul_ediv x (n : ℕ)
    have hy : y % (n : ℕ) + (y / (n : ℕ)) * (n : ℕ) = y := by
      rw [mul_comm]
      exact Int.emod_add_mul_ediv y (n : ℕ)
    have hx' : x - x % (n : ℕ) = (x / (n : ℕ)) * (n : ℕ) := by
      calc
        x - x % (n : ℕ) =
            (x % (n : ℕ) + (x / (n : ℕ)) * (n : ℕ)) - x % (n : ℕ) := by rw [hx]
        _ = (x / (n : ℕ)) * (n : ℕ) := by ring
    have hy' : y - y % (n : ℕ) = (y / (n : ℕ)) * (n : ℕ) := by
      calc
        y - y % (n : ℕ) =
            (y % (n : ℕ) + (y / (n : ℕ)) * (n : ℕ)) - y % (n : ℕ) := by rw [hy]
        _ = (y / (n : ℕ)) * (n : ℕ) := by ring
    apply Prod.ext
    · exact hx'
    · apply Prod.ext
      · exact hy'
      · dsimp [c₀]
        ring_nf
  have hquot : (QuotientAddGroup.mk (x, y, z) : MatchingCylinderCube P) =
      QuotientAddGroup.mk c₀ := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    exact (hΓ _).2 hperiod
  refine ⟨c₀, hbox, ?_⟩
  rw [← hr, hquot]

theorem finiteCylinderConfigDescend_boundary_finite (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (τ : Cube → Bool) (hτ : IsClosedContourConfig n Θ₁ Θ₂ M τ)
    (hΓ : ∀ v, v ∈ matchingPeriodLattice P ↔ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v) :
    (matchingCylinderBoundary P (finiteCylinderConfigDescend P τ)).Finite := by
  classical
  let T := {q | finiteCylinderConfigDescend P τ q = true}
  have hT : T.Finite := finiteCylinderConfigDescend_true_finite n Θ₁ Θ₂ M P τ hτ hΓ
  let A : Set (MatchingCylinderPlaquette P) :=
    (fun p : MatchingCylinderCube P × Fin 3 => p) ''
      (T ×ˢ (Set.univ : Set (Fin 3)))
  let B : Set (MatchingCylinderPlaquette P) :=
    (fun p : MatchingCylinderCube P × Fin 3 =>
      (p.1 - QuotientAddGroup.mk (TiltedIsing.unitVec p.2), p.2)) ''
      (T ×ˢ (Set.univ : Set (Fin 3)))
  have hA : A.Finite := (hT.prod (Set.toFinite _)).image _
  have hB : B.Finite := (hT.prod (Set.toFinite _)).image _
  have hsub : matchingCylinderBoundary P (finiteCylinderConfigDescend P τ) ⊆ A ∪ B := by
    intro p hp
    rcases p with ⟨q, i⟩
    change finiteCylinderConfigDescend P τ q ≠
      finiteCylinderConfigDescend P τ (q + QuotientAddGroup.mk (TiltedIsing.unitVec i)) at hp
    cases hleft : finiteCylinderConfigDescend P τ q with
    | false =>
      cases hright : finiteCylinderConfigDescend P τ
          (q + QuotientAddGroup.mk (TiltedIsing.unitVec i)) with
      | false => exact (hp (hleft.trans hright.symm)).elim
      | true =>
        right
        change ∃ p' ∈ T ×ˢ (Set.univ : Set (Fin 3)),
          (fun p : MatchingCylinderCube P × Fin 3 =>
            (p.1 - QuotientAddGroup.mk (TiltedIsing.unitVec p.2), p.2)) p' = (q, i)
        refine ⟨(q + QuotientAddGroup.mk (TiltedIsing.unitVec i), i), ?_, ?_⟩
        · exact ⟨hright, Set.mem_univ _⟩
        · apply Prod.ext
          · simp
          · rfl
    | true =>
      left
      change ∃ p' ∈ T ×ˢ (Set.univ : Set (Fin 3)),
        (fun p : MatchingCylinderCube P × Fin 3 => p) p' = (q, i)
      exact ⟨(q, i), ⟨hleft, Set.mem_univ _⟩, rfl⟩
  exact (hA.union hB).subset hsub

private theorem matchingCylinder_reflTransGen_to_reachable
    {V : Type} (G : SimpleGraph V) {a b : V}
    (h : Relation.ReflTransGen (fun p q : V => p = q ∨ G.Adj p q) a b) :
    G.Reachable a b := by
  rw [G.reachable_iff_reflTransGen]
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y hxy hstep ih =>
    rcases hstep with heq | hadj
    · subst y
      exact ih
    · exact Relation.ReflTransGen.tail ih hadj

theorem finiteCylinderContourDescend_boundary_iff
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) {L : AddSubgroup HexCoord}
    (P : PeriodicHoneycombMatching L) (γ : IsingContour n Θ₁ Θ₂ M)
    (hΓ : ∀ v, v ∈ matchingPeriodLattice P ↔ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v)
    (b : Bond) :
    b ∈ γ.1 ↔ matchingCylinderPlaquetteMk P b ∈
      matchingCylinderBoundary P
        (finiteCylinderConfigDescend P (contourFilling n Θ₁ Θ₂ M γ)) := by
  let τ := contourFilling n Θ₁ Θ₂ M γ
  have hperiod : ∀ v ∈ matchingPeriodLattice P, Function.Periodic τ v := by
    intro v hv
    exact closedContourConfig_periodic n Θ₁ Θ₂ M τ
      (contourFilling_spec n Θ₁ Θ₂ M γ).1 v ((hΓ v).mp hv)
  change b ∈ γ.1 ↔
    finiteCylinderConfigDescend P τ (QuotientAddGroup.mk b.1) ≠
      finiteCylinderConfigDescend P τ
        (QuotientAddGroup.mk b.1 + QuotientAddGroup.mk (TiltedIsing.unitVec b.2))
  rw [finiteCylinderConfigDescend_mk P τ hperiod b.1]
  rw [← QuotientAddGroup.mk_add]
  rw [finiteCylinderConfigDescend_mk P τ hperiod (b.1 + TiltedIsing.unitVec b.2)]
  rw [← (contourFilling_spec n Θ₁ Θ₂ M γ).2.1]
  simp [τ, disagreementBonds]

private theorem component_chain_in_induced
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (γ : IsingContour n Θ₁ Θ₂ M)
    (S : Set (MatchingCylinderPlaquette P))
    (hΓ : ∀ v, v ∈ matchingPeriodLattice P ↔ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v)
    (hboundary : ∀ b, b ∈ γ.1 ↔ matchingCylinderPlaquetteMk P b ∈ S)
    {b b' : Bond}
    (hcomp : TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂
      (contourFilling n Θ₁ Θ₂ M γ) b b')
    (hb : b ∈ γ.1) (hb' : b' ∈ γ.1) :
    Relation.ReflTransGen
      (fun p q : {x : MatchingCylinderPlaquette P // x ∈ S} =>
        p = q ∨ ((matchingCylinderPlaquetteGraph P).induce S).Adj p q)
      ⟨matchingCylinderPlaquetteMk P b, (hboundary b).mp hb⟩
      ⟨matchingCylinderPlaquetteMk P b', (hboundary b').mp hb'⟩ := by
  let τ := contourFilling n Θ₁ Θ₂ M γ
  have hdis : disagreementBonds τ = γ.1 := (contourFilling_spec n Θ₁ Θ₂ M γ).2.1
  induction hcomp with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a a' hprev hstep ih =>
    rcases hstep with ⟨ha, ha', hadj⟩
    have haγ : a ∈ γ.1 := by
      have haDis : a ∈ disagreementBonds τ := by
        simpa [disagreementBonds, τ] using ha
      rw [hdis] at haDis
      exact haDis
    have ha'γ : a' ∈ γ.1 := by
      have ha'Dis : a' ∈ disagreementBonds τ := by
        simpa [disagreementBonds, τ] using ha'
      rw [hdis] at ha'Dis
      exact ha'Dis
    let p := matchingCylinderPlaquetteMk P a
    let q := matchingCylinderPlaquetteMk P a'
    have hstep' : p = q ∨ (matchingCylinderPlaquetteGraph P).Adj p q := by
      rcases hadj with hadj | ⟨hdir, hperiod⟩
      · by_cases heq : p = q
        · exact Or.inl heq
        · right
          change p ≠ q ∧
            (matchingCylinderPlaquetteAdj P p q ∨ matchingCylinderPlaquetteAdj P q p)
          exact ⟨heq, Or.inl ⟨a, a', rfl, rfl, hadj⟩⟩
      · left
        apply Prod.ext
        · exact (QuotientAddGroup.eq_iff_sub_mem.mpr
            ((hΓ (a'.1 - a.1)).2 hperiod)).symm
        · exact hdir.symm
    have hstepSubtype :
        (⟨p, (hboundary a).mp haγ⟩ : {x : MatchingCylinderPlaquette P // x ∈ S}) =
            ⟨q, (hboundary a').mp ha'γ⟩ ∨
          ((matchingCylinderPlaquetteGraph P).induce S).Adj
            ⟨p, (hboundary a).mp haγ⟩ ⟨q, (hboundary a').mp ha'γ⟩ := by
      rcases hstep' with heq | hadj
      · left
        apply Subtype.ext
        exact heq
      · right
        change (matchingCylinderPlaquetteGraph P).Adj p q
        exact hadj
    exact Relation.ReflTransGen.tail (ih haγ) hstepSubtype

theorem finiteCylinderContourMatching_boundary_connected
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) {L : AddSubgroup HexCoord}
    (P : PeriodicHoneycombMatching L) (γ : IsingContour n Θ₁ Θ₂ M)
    (hΓ : ∀ v, v ∈ matchingPeriodLattice P ↔ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v) :
    ((matchingCylinderPlaquetteGraph P).induce
      (matchingCylinderBoundary P
        (finiteCylinderConfigDescend P (contourFilling n Θ₁ Θ₂ M γ)))).Connected := by
  classical
  let S := matchingCylinderBoundary P
    (finiteCylinderConfigDescend P (contourFilling n Θ₁ Θ₂ M γ))
  let G := matchingCylinderPlaquetteGraph P
  have hboundary (b : Bond) : b ∈ γ.1 ↔ matchingCylinderPlaquetteMk P b ∈ S :=
    finiteCylinderContourDescend_boundary_iff n Θ₁ Θ₂ M P γ hΓ b
  obtain ⟨b₀, hb₀⟩ := (contourFilling_spec n Θ₁ Θ₂ M γ).2.2.1
  have hroot : matchingCylinderPlaquetteMk P b₀ ∈ S := (hboundary b₀).mp hb₀
  apply (SimpleGraph.connected_iff_exists_forall_reachable (G.induce S)).mpr
  refine ⟨⟨matchingCylinderPlaquetteMk P b₀, hroot⟩, ?_⟩
  intro q
  have hqSupport : ∃ b ∈ γ.1, matchingCylinderPlaquetteMk P b = q.1 := by
    rcases q with ⟨⟨qbase, idir⟩, hqmem⟩
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective qbase
    let b : Bond := (c, idir)
    have hproj : matchingCylinderPlaquetteMk P b = (qbase, idir) := by
      exact Prod.ext hc rfl
    have hqS : matchingCylinderPlaquetteMk P b ∈ S := by rw [hproj]; exact hqmem
    exact ⟨b, (hboundary b).mpr hqS, hproj⟩
  rcases hqSupport with ⟨b, hb, hproj⟩
  have hcomp := (contourFilling_spec n Θ₁ Θ₂ M γ).2.2.2 b₀ hb₀ b hb
  have hchain := component_chain_in_induced P n Θ₁ Θ₂ M γ S hΓ hboundary hcomp hb₀ hb
  have hreach := matchingCylinder_reflTransGen_to_reachable (G.induce S) hchain
  have hend : (⟨matchingCylinderPlaquetteMk P b, (hboundary b).mp hb⟩ :
      {x : MatchingCylinderPlaquette P // x ∈ S}) = q := by
    apply Subtype.ext
    exact hproj
  rw [← hend]
  exact hreach

/-- A physical finite-cylinder contour, viewed in the matching cylinder with `Γ_M = Γ`. The
descended filling is finite and its lifted values agree exactly with `contourFilling`.
The boundary plaquettes are precisely the images of the physical disagreement bonds.
-/
noncomputable def finiteCylinderContourMatching
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) {L : AddSubgroup HexCoord}
    (P : PeriodicHoneycombMatching L) (γ : IsingContour n Θ₁ Θ₂ M)
    (hΓ : ∀ v, v ∈ matchingPeriodLattice P ↔ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v) :
    MatchingCylinderContour P := by
  let τ := contourFilling n Θ₁ Θ₂ M γ
  refine ⟨finiteCylinderConfigDescend P τ, ?_, ?_, ?_, ?_⟩
  · exact finiteCylinderConfigDescend_true_finite n Θ₁ Θ₂ M P τ
      (contourFilling_spec n Θ₁ Θ₂ M γ).1 hΓ
  · rcases (contourFilling_spec n Θ₁ Θ₂ M γ).2.2.1 with ⟨b, hb⟩
    exact ⟨matchingCylinderPlaquetteMk P b,
      (finiteCylinderContourDescend_boundary_iff n Θ₁ Θ₂ M P γ hΓ b).mp hb⟩
  · exact finiteCylinderConfigDescend_boundary_finite n Θ₁ Θ₂ M P τ
      (contourFilling_spec n Θ₁ Θ₂ M γ).1 hΓ
  · exact finiteCylinderContourMatching_boundary_connected n Θ₁ Θ₂ M P γ hΓ

theorem finiteCylinderContourMatching_filling_mk
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) {L : AddSubgroup HexCoord}
    (P : PeriodicHoneycombMatching L) (γ : IsingContour n Θ₁ Θ₂ M)
    (hΓ : ∀ v, v ∈ matchingPeriodLattice P ↔ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v)
    (c : Cube) :
    (finiteCylinderContourMatching n Θ₁ Θ₂ M P γ hΓ).filling
        (QuotientAddGroup.mk c : MatchingCylinderCube P) =
      contourFilling n Θ₁ Θ₂ M γ c := by
  exact finiteCylinderConfigDescend_mk P _
    (fun v hv => closedContourConfig_periodic n Θ₁ Θ₂ M _
      (contourFilling_spec n Θ₁ Θ₂ M γ).1 v ((hΓ v).mp hv)) c

theorem finiteCylinderContourMatching_boundary_iff
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) {L : AddSubgroup HexCoord}
    (P : PeriodicHoneycombMatching L) (γ : IsingContour n Θ₁ Θ₂ M)
    (hΓ : ∀ v, v ∈ matchingPeriodLattice P ↔ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v)
    (b : Bond) :
    matchingCylinderPlaquetteMk P b ∈
        matchingCylinderBoundary P (finiteCylinderContourMatching n Θ₁ Θ₂ M P γ hΓ).filling ↔
      b ∈ γ.1 := by
  change matchingCylinderPlaquetteMk P b ∈
      matchingCylinderBoundary P
        (finiteCylinderConfigDescend P (contourFilling n Θ₁ Θ₂ M γ)) ↔ b ∈ γ.1
  exact (finiteCylinderContourDescend_boundary_iff n Θ₁ Θ₂ M P γ hΓ b).symm

end TiltedIsing.Impl.Ising

end
