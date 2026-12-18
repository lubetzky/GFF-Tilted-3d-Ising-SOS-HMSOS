-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusSurface
public import TiltedIsing.Impl.Tetris.Sorting

/-!
# The physical sector of torus tilings

The sector in §4.1.1 [`sec:canonical-extension`], is a sector of tilings on
the diagonal torus. We represent these tilings by the finite
`HoneycombTorusMatching` carrier. The matching surface and its period map are
the constructions in `TorusSurface.lean`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open TiltedIsing.Impl.Tetris

/-- The physical period homomorphism restricted to the diagonal torus period
subgroup (§4.1.1 [`sec:canonical-extension`]). -/
def physicalPeriodRestriction (n Θ₁ Θ₂ : ℕ+)
    (t : diagonalLattice n Θ₁ Θ₂) : ℤ × ℤ × ℤ :=
  physicalPeriods n Θ₁ Θ₂ t.val

private theorem int_mul_ne_one_of_large (A q : ℤ) (hA : 3 ≤ A) : q * A ≠ 1 := by
  intro h
  by_cases hq : q ≤ 0
  · have hm : q * A ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hq (by omega)
    linarith
  · have hq' : 1 ≤ q := by omega
    have hm : A ≤ q * A := by
      calc
        A = 1 * A := by ring
        _ ≤ q * A := mul_le_mul_of_nonneg_right hq' (by omega)
    linarith

private theorem int_mul_ne_neg_one_of_large (A q : ℤ) (hA : 3 ≤ A) : q * A ≠ -1 := by
  intro h
  by_cases hq : 0 ≤ q
  · have hm : 0 ≤ q * A := mul_nonneg hq (by omega)
    linarith
  · have hq' : q ≤ -1 := by omega
    have hm : q * A ≤ -A := by
      calc
        q * A ≤ -1 * A := mul_le_mul_of_nonneg_right hq' (by omega)
        _ = -A := by ring
    linarith

private theorem int_mul_ne_small_pos (A c q : ℤ) (hA : 0 < A)
    (hc : 0 < c) (hca : c < A) : q * A ≠ c := by
  intro h
  by_cases hq : q ≤ 0
  · have hm : q * A ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hq hA.le
    linarith
  · have hq' : 1 ≤ q := by omega
    have hm : A ≤ q * A := by
      calc
        A = 1 * A := by ring
        _ ≤ q * A := mul_le_mul_of_nonneg_right hq' hA.le
    linarith

private theorem int_mul_ne_small_neg (A c q : ℤ) (hA : 0 < A)
    (hc : 0 < c) (hca : c < A) : q * A ≠ -c := by
  intro h
  by_cases hq : 0 ≤ q
  · have hm : 0 ≤ q * A := mul_nonneg hq hA.le
    linarith
  · have hq' : q ≤ -1 := by omega
    have hm : q * A ≤ -A := by
      calc
        q * A ≤ -1 * A := mul_le_mul_of_nonneg_right hq' hA.le
        _ = -A := by ring
    linarith

private theorem pos_int_mul_eq_one (a b : ℤ) (ha : 0 < a) (hab : a * b = 1) :
    a = 1 ∧ b = 1 := by
  have hb : 0 < b := by
    by_contra hbn
    have hle : a * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le (by omega)
    omega
  have hbound : a ≤ a * b := by
    calc
      a = a * 1 := by ring
      _ ≤ a * b := mul_le_mul_of_nonneg_left (by omega) ha.le
  have hae : a = 1 := by omega
  constructor
  · exact hae
  · rw [hae] at hab
    omega

private theorem pos_int_mul_eq_neg_one (a b : ℤ) (ha : 0 < a)
    (hab : a * b = -1) : a = 1 ∧ b = -1 := by
  have h' : a * (-b) = 1 := by nlinarith
  obtain ⟨ha', hb'⟩ := pos_int_mul_eq_one a (-b) ha h'
  exact ⟨ha', by omega⟩

/-- No nonzero difference of two honeycomb offsets is a diagonal-torus
period. This holds for all positive `n, Θ₁, Θ₂`, including the small tori
outside the radius-five regime (§4.1.1 [`sec:canonical-extension`]). -/
private theorem offsetDifference_not_mem (n Θ₁ Θ₂ : ℕ+) (i j : Fin 3)
    (hij : i ≠ j) :
    honeycombOffset i - honeycombOffset j ∉ diagonalLattice n Θ₁ Θ₂ := by
  classical
  let d := honeycombOffset i - honeycombOffset j
  have hd : d = (-1, -1) ∨ d = (1, 1) ∨ d = (0, -1) ∨
      d = (0, 1) ∨ d = (1, 0) ∨ d = (-1, 0) := by
    fin_cases i <;> fin_cases j <;> simp_all [d, honeycombOffset]
  intro hmem
  obtain ⟨u, hu⟩ := hmem
  have hx : (diagonalPeriods n Θ₁ Θ₂ u).1 = d.1 := by
    simpa [d] using congrArg Prod.fst hu
  have hy : (diagonalPeriods n Θ₁ Θ₂ u).2 = d.2 := by
    simpa [d] using congrArg Prod.snd hu
  have hdiff : d.1 - d.2 = (n : ℕ) * (u.1 - u.2) := by
    rw [← hx, ← hy, diagonalPeriods_apply]
    ring
  let A : ℤ := (n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)
  have hnNat : 1 ≤ (n : ℕ) := n.pos
  have ht₁Nat : 1 ≤ (Θ₁ : ℕ) := Θ₁.pos
  have ht₂Nat : 1 ≤ (Θ₂ : ℕ) := Θ₂.pos
  have hA : 3 ≤ A := by
    dsimp [A]
    exact_mod_cast (show 3 ≤ (n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ) by omega)
  have hApos : 0 < A := by omega
  have hnpos : (0 : ℤ) < (n : ℕ) := by exact_mod_cast n.pos
  have ht₁ : (0 : ℤ) < (Θ₁ : ℕ) := by exact_mod_cast Θ₁.pos
  have ht₂ : (0 : ℤ) < (Θ₂ : ℕ) := by exact_mod_cast Θ₂.pos
  rcases hd with h | h | h | h | h | h
  ·
    have heq : (diagonalPeriods n Θ₁ Θ₂ u).1 =
        (diagonalPeriods n Θ₁ Θ₂ u).2 := by
      calc
        (diagonalPeriods n Θ₁ Θ₂ u).1 = d.1 := hx
        _ = d.2 := by rw [h]
        _ = (diagonalPeriods n Θ₁ Θ₂ u).2 := hy.symm
    have hzero : ((n : ℕ) : ℤ) * (u.1 - u.2) = 0 := by
      rw [diagonalPeriods_apply] at heq
      change u.1 * (n : ℕ) + u.1 * (Θ₁ : ℕ) + u.2 * (Θ₂ : ℕ) =
        u.2 * (n : ℕ) + u.1 * (Θ₁ : ℕ) + u.2 * (Θ₂ : ℕ) at heq
      nlinarith [heq]
    have hnne : ((n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
    have hu : u.1 = u.2 := by
      rcases mul_eq_zero.mp hzero with hnzero | hdelta
      · exact False.elim (hnne hnzero)
      · omega
    have hmul : u.1 * A = -1 := by
      rw [diagonalPeriods_apply] at hx
      rw [h] at hx
      change u.1 * (n : ℕ) + u.1 * (Θ₁ : ℕ) + u.2 * (Θ₂ : ℕ) = -1 at hx
      dsimp [A]
      nlinarith [hx, hu]
    exact int_mul_ne_neg_one_of_large A u.1 hA hmul
  ·
    have heq : (diagonalPeriods n Θ₁ Θ₂ u).1 =
        (diagonalPeriods n Θ₁ Θ₂ u).2 := by
      calc
        (diagonalPeriods n Θ₁ Θ₂ u).1 = d.1 := hx
        _ = d.2 := by rw [h]
        _ = (diagonalPeriods n Θ₁ Θ₂ u).2 := hy.symm
    have hzero : ((n : ℕ) : ℤ) * (u.1 - u.2) = 0 := by
      rw [diagonalPeriods_apply] at heq
      change u.1 * (n : ℕ) + u.1 * (Θ₁ : ℕ) + u.2 * (Θ₂ : ℕ) =
        u.2 * (n : ℕ) + u.1 * (Θ₁ : ℕ) + u.2 * (Θ₂ : ℕ) at heq
      nlinarith [heq]
    have hnne : ((n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
    have hu : u.1 = u.2 := by
      rcases mul_eq_zero.mp hzero with hnzero | hdelta
      · exact False.elim (hnne hnzero)
      · omega
    have hmul : u.1 * A = 1 := by
      rw [diagonalPeriods_apply] at hx
      rw [h] at hx
      change u.1 * (n : ℕ) + u.1 * (Θ₁ : ℕ) + u.2 * (Θ₂ : ℕ) = 1 at hx
      dsimp [A]
      nlinarith [hx, hu]
    exact int_mul_ne_one_of_large A u.1 hA hmul
  · have hdiff' := hdiff
    rw [h] at hdiff'
    norm_num at hdiff'
    have hprod : ((n : ℕ) : ℤ) * (u.1 - u.2) = 1 := hdiff'.symm
    obtain ⟨hn, hdelta⟩ := pos_int_mul_eq_one ((n : ℕ) : ℤ) (u.1 - u.2) hnpos hprod
    have hu : u.1 = u.2 + 1 := by omega
    have hmul : u.2 * A = -((n : ℕ) + (Θ₁ : ℕ)) := by
      rw [diagonalPeriods_apply] at hx
      rw [h] at hx
      change u.1 * (n : ℕ) + u.1 * (Θ₁ : ℕ) + u.2 * (Θ₂ : ℕ) = 0 at hx
      dsimp [A]
      nlinarith [hx, hu]
    have hcpos : (0 : ℤ) < (n : ℕ) + (Θ₁ : ℕ) := by exact_mod_cast Nat.add_pos_left n.pos _
    have hclt : ((n : ℕ) + (Θ₁ : ℕ) : ℤ) < A := by dsimp [A]; omega
    exact int_mul_ne_small_neg A ((n : ℕ) + (Θ₁ : ℕ)) u.2 hApos hcpos hclt hmul
  · have hdiff' := hdiff
    rw [h] at hdiff'
    norm_num at hdiff'
    have hprod : ((n : ℕ) : ℤ) * (u.1 - u.2) = -1 := hdiff'.symm
    obtain ⟨hn, hdelta⟩ := pos_int_mul_eq_neg_one ((n : ℕ) : ℤ) (u.1 - u.2) hnpos hprod
    have hu : u.1 = u.2 - 1 := by omega
    have hmul : u.2 * A = (n : ℕ) + (Θ₁ : ℕ) := by
      rw [diagonalPeriods_apply] at hx
      rw [h] at hx
      change u.1 * (n : ℕ) + u.1 * (Θ₁ : ℕ) + u.2 * (Θ₂ : ℕ) = 0 at hx
      dsimp [A]
      nlinarith [hx, hu]
    have hcpos : (0 : ℤ) < (n : ℕ) + (Θ₁ : ℕ) := by exact_mod_cast Nat.add_pos_left n.pos _
    have hclt : ((n : ℕ) + (Θ₁ : ℕ) : ℤ) < A := by dsimp [A]; omega
    exact int_mul_ne_small_pos A ((n : ℕ) + (Θ₁ : ℕ)) u.2 hApos hcpos hclt hmul
  · have hdiff' := hdiff
    rw [h] at hdiff'
    norm_num at hdiff'
    have hprod : ((n : ℕ) : ℤ) * (u.1 - u.2) = 1 := hdiff'.symm
    obtain ⟨hn, hdelta⟩ := pos_int_mul_eq_one ((n : ℕ) : ℤ) (u.1 - u.2) hnpos hprod
    have hnu : (n : ℕ) = 1 := by exact_mod_cast hn
    have hu : u.1 = u.2 + 1 := by omega
    have hmul : u.2 * A = -((Θ₁ : ℕ)) := by
      rw [diagonalPeriods_apply] at hy
      rw [h, hnu] at hy
      simp at hy
      rw [hu] at hy
      dsimp [A]
      rw [hnu]
      linear_combination hy
    have hcpos : (0 : ℤ) < (Θ₁ : ℕ) := ht₁
    have hclt : ((Θ₁ : ℕ) : ℤ) < A := by dsimp [A]; omega
    exact int_mul_ne_small_neg A (Θ₁ : ℕ) u.2 hApos hcpos hclt hmul
  · have hdiff' := hdiff
    rw [h] at hdiff'
    norm_num at hdiff'
    have hprod : ((n : ℕ) : ℤ) * (u.1 - u.2) = -1 := hdiff'.symm
    obtain ⟨hn, hdelta⟩ := pos_int_mul_eq_neg_one ((n : ℕ) : ℤ) (u.1 - u.2) hnpos hprod
    have hnu : (n : ℕ) = 1 := by exact_mod_cast hn
    have hu : u.1 = u.2 - 1 := by omega
    have hmul : u.2 * A = (Θ₁ : ℕ) := by
      rw [diagonalPeriods_apply] at hy
      rw [h, hnu] at hy
      simp at hy
      rw [hu] at hy
      dsimp [A]
      rw [hnu]
      linear_combination hy
    have hcpos : (0 : ℤ) < (Θ₁ : ℕ) := ht₁
    have hclt : ((Θ₁ : ℕ) : ℤ) < A := by dsimp [A]; omega
    exact int_mul_ne_small_pos A (Θ₁ : ℕ) u.2 hApos hcpos hclt hmul

/-- The three quotient-neighbor labels are distinct for every positive physical
torus. This lets its matchings use the stepped-surface period map. -/
theorem quotientNeighbor_injective_positive (n Θ₁ Θ₂ : ℕ+)
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    Function.Injective (quotientNeighbor (diagonalLattice n Θ₁ Θ₂) v) := by
  intro i j hij
  have h := congrArg Prod.fst hij
  simp only [quotientNeighbor, add_right_inj] at h
  have hquot :
      (QuotientAddGroup.mk (honeycombOffset i) : HexCoord ⧸
        diagonalLattice n Θ₁ Θ₂) = QuotientAddGroup.mk (honeycombOffset j) := by
    cases hv : v.2 <;> simpa [quotientNeighbor, hv] using h
  have hmem : honeycombOffset i - honeycombOffset j ∈ diagonalLattice n Θ₁ Θ₂ :=
    QuotientAddGroup.eq_iff_sub_mem.mp hquot
  by_contra hne
  exact offsetDifference_not_mem n Θ₁ Θ₂ i j hne hmem

/-- The all-positive-parameter correspondence between a torus matching and its
periodic lift to the existing plane honeycomb. -/
noncomputable def physicalMatchingEquiv (n Θ₁ Θ₂ : ℕ+) :
    HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) ≃
      PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂) :=
  matchingEquiv_of_injective _ (quotientNeighbor_injective_positive n Θ₁ Θ₂)

/-- The integer residue of the down-set threshold on a diagonal fiber
(§4.1.1 [`sec:canonical-extension`]). -/
private def downSetRaw (n Θ₁ Θ₂ : ℕ+) (m : ℤ) (p : HexCoord) : ℤ :=
  m - (Θ₁ : ℕ) * p.1 - (Θ₂ : ℕ) * p.2

private def downSetModulus (n Θ₁ Θ₂ : ℕ+) : ℤ :=
  (n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)

private theorem downSetModulus_pos (n Θ₁ Θ₂ : ℕ+) :
    0 < downSetModulus n Θ₁ Θ₂ := by
  have hn : (0 : ℤ) < (n : ℕ) := by exact_mod_cast n.pos
  have h₁ : (0 : ℤ) < (Θ₁ : ℕ) := by exact_mod_cast Θ₁.pos
  have h₂ : (0 : ℤ) < (Θ₂ : ℕ) := by exact_mod_cast Θ₂.pos
  dsimp [downSetModulus]
  omega

private def downSetResidue (n Θ₁ Θ₂ : ℕ+) (m : ℤ) (p : HexCoord) : ℤ :=
  downSetRaw n Θ₁ Θ₂ m p % downSetModulus n Θ₁ Θ₂

private def downSetLevel (n Θ₁ Θ₂ : ℕ+) (m : ℤ) (p : HexCoord) : ℤ :=
  downSetRaw n Θ₁ Θ₂ m p / downSetModulus n Θ₁ Θ₂

/-- The linear form defining the source down-set (§4.1.1 [`sec:canonical-extension`]). -/
def downSetHeight (n Θ₁ Θ₂ : ℕ+) (c : ℤ × ℤ × ℤ) : ℤ :=
  (Θ₁ : ℕ) * c.1 + (Θ₂ : ℕ) * c.2.1 + (n : ℕ) * c.2.2

/-- The occupied region below the source plane at nonintegral threshold `t`
(§4.1.1 [`sec:canonical-extension`]). -/
@[expose] noncomputable def downSetSurface (n Θ₁ Θ₂ : ℕ+) (t : ℝ)
    (c : ℤ × ℤ × ℤ) : Bool :=
  decide ((downSetHeight n Θ₁ Θ₂ c : ℝ) < t)

private theorem int_cast_lt_iff_le_floor (t : ℝ) (ht : ∀ z : ℤ, t ≠ (z : ℝ))
    (z : ℤ) : ((z : ℝ) < t) ↔ z ≤ Int.floor t := by
  constructor
  · intro h
    have h' : (z : ℝ) < (Int.floor t : ℝ) + 1 := h.trans (Int.lt_floor_add_one t)
    have h'' : z < Int.floor t + 1 := by exact_mod_cast h'
    omega
  · intro h
    have hne : (Int.floor t : ℝ) ≠ t := by
      intro heq
      exact ht (Int.floor t) heq.symm
    have hfloor : (Int.floor t : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) hne
    have hcast : (z : ℝ) ≤ Int.floor t := by exact_mod_cast h
    exact hcast.trans_lt hfloor

private theorem emod_add_shift (z A d : ℤ) :
    (z + d) % A = (z % A + d) % A := by
  calc
    (z + d) % A = (z % A + A * (z / A) + d) % A := by
      rw [Int.emod_add_mul_ediv]
    _ = ((z % A + d) + A * (z / A)) % A := by congr 1 <;> ring
    _ = (z % A + d) % A := by rw [Int.add_mul_emod_self_left]

private theorem emod_sub_shift (z A d : ℤ) :
    (z - d) % A = (z % A - d) % A := by
  simpa only [sub_eq_add_neg] using emod_add_shift z A (-d)

private theorem downSetResidue_bounds (n Θ₁ Θ₂ : ℕ+) (m : ℤ) (p : HexCoord) :
    0 ≤ downSetResidue n Θ₁ Θ₂ m p ∧
      downSetResidue n Θ₁ Θ₂ m p < downSetModulus n Θ₁ Θ₂ := by
  have hA := downSetModulus_pos n Θ₁ Θ₂
  unfold downSetResidue
  constructor
  · exact Int.emod_nonneg _ hA.ne'
  · have hlt := Int.emod_lt_abs (downSetRaw n Θ₁ Θ₂ m p) hA.ne'
    rw [abs_of_pos hA] at hlt
    exact hlt

private theorem downSetResidue_east (n Θ₁ Θ₂ : ℕ+) (m : ℤ) (p : HexCoord) :
    downSetResidue n Θ₁ Θ₂ m (p + (1, 0)) =
      (downSetResidue n Θ₁ Θ₂ m p - (Θ₁ : ℕ)) % downSetModulus n Θ₁ Θ₂ := by
  unfold downSetResidue
  rw [show downSetRaw n Θ₁ Θ₂ m (p + (1, 0)) =
      downSetRaw n Θ₁ Θ₂ m p - (Θ₁ : ℕ) by
        unfold downSetRaw
        simp
        ring]
  exact emod_sub_shift _ _ _

private theorem downSetResidue_north (n Θ₁ Θ₂ : ℕ+) (m : ℤ) (p : HexCoord) :
    downSetResidue n Θ₁ Θ₂ m (p + (0, 1)) =
      (downSetResidue n Θ₁ Θ₂ m p - (Θ₂ : ℕ)) % downSetModulus n Θ₁ Θ₂ := by
  unfold downSetResidue
  rw [show downSetRaw n Θ₁ Θ₂ m (p + (0, 1)) =
      downSetRaw n Θ₁ Θ₂ m p - (Θ₂ : ℕ) by
        unfold downSetRaw
        simp
        ring]
  exact emod_sub_shift _ _ _

private theorem downSetResidue_eastSub (n Θ₁ Θ₂ : ℕ+) (m : ℤ) (p : HexCoord) :
    downSetResidue n Θ₁ Θ₂ m (p - (1, 0)) =
      (downSetResidue n Θ₁ Θ₂ m p + (Θ₁ : ℕ)) % downSetModulus n Θ₁ Θ₂ := by
  unfold downSetResidue
  rw [show downSetRaw n Θ₁ Θ₂ m (p - (1, 0)) =
      downSetRaw n Θ₁ Θ₂ m p + (Θ₁ : ℕ) by
        unfold downSetRaw
        simp
        ring]
  exact emod_add_shift _ _ _

private theorem downSetResidue_northSub (n Θ₁ Θ₂ : ℕ+) (m : ℤ) (p : HexCoord) :
    downSetResidue n Θ₁ Θ₂ m (p - (0, 1)) =
      (downSetResidue n Θ₁ Θ₂ m p + (Θ₂ : ℕ)) % downSetModulus n Θ₁ Θ₂ := by
  unfold downSetResidue
  rw [show downSetRaw n Θ₁ Θ₂ m (p - (0, 1)) =
      downSetRaw n Θ₁ Θ₂ m p + (Θ₂ : ℕ) by
        unfold downSetRaw
        simp
        ring]
  exact emod_add_shift _ _ _

private theorem emod_add_of_lt (r A d : ℤ) (hA : 0 < A) (hr : 0 ≤ r)
    (h : r + d < A) (hd : 0 ≤ d) : (r + d) % A = r + d := by
  apply Int.emod_eq_of_lt
  · omega
  · simpa [abs_of_pos hA] using h

private theorem emod_sub_of_le (r A d : ℤ) (hA : 0 < A) (hr : 0 ≤ r)
    (h : d ≤ r) (hd : 0 ≤ d) (hrA : r < A) : (r - d) % A = r - d := by
  apply Int.emod_eq_of_lt
  · omega
  · simpa [abs_of_pos hA] using (sub_lt_iff_lt_add.mpr (by omega : r < A + d))

private theorem int_ediv_sub_small (z A d : ℤ) (hA : 0 < A)
    (hd : 0 < d) (hdA : d < A) :
    (z - d) / A = if z % A < d then z / A - 1 else z / A := by
  let q := z / A
  let r := z % A
  have hr0 : 0 ≤ r := Int.emod_nonneg z hA.ne'
  have hrA : r < A := by
    simpa [abs_of_pos hA] using (Int.emod_lt_abs z hA.ne')
  have hdecomp : r + A * q = z := by
    dsimp [q, r]
    rw [Int.emod_add_mul_ediv]
  by_cases hrd : r < d
  · have hrep : (r - d + A) + A * (q - 1) = z - d := by
      rw [← hdecomp]
      ring
    have hrem0 : 0 ≤ r - d + A := by omega
    have hremA : r - d + A < A := by omega
    have huniq := (Int.ediv_emod_unique'' hA.ne').2
      ⟨hrep, hrem0, by simpa [abs_of_pos hA] using hremA⟩
    simpa [q, r, hrd] using huniq.1
  · have hrep : (r - d) + A * q = z - d := by
      rw [← hdecomp]
      ring
    have hrem0 : 0 ≤ r - d := by omega
    have hremA : r - d < A := by omega
    have huniq := (Int.ediv_emod_unique'' hA.ne').2
      ⟨hrep, hrem0, by simpa [abs_of_pos hA] using hremA⟩
    simpa [q, r, hrd] using huniq.1

private theorem int_ediv_sub_mul (z A c : ℤ) (hA : 0 < A) :
    (z - A * c) / A = z / A - c := by
  let q := z / A - c
  let r := z % A
  have hr0 : 0 ≤ r := Int.emod_nonneg z hA.ne'
  have hrA : r < A := by
    simpa [abs_of_pos hA] using (Int.emod_lt_abs z hA.ne')
  have hrep : r + A * q = z - A * c := by
    dsimp [q, r]
    have hdecomp : z % A + A * (z / A) = z := by rw [Int.emod_add_mul_ediv]
    rw [mul_sub]
    nlinarith [hdecomp]
  have huniq := (Int.ediv_emod_unique'' hA.ne').2
    ⟨hrep, hr0, by simpa [abs_of_pos hA] using hrA⟩
  exact huniq.1

private theorem downSetLevel_east (n Θ₁ Θ₂ : ℕ+) (m : ℤ) (p : HexCoord) :
    downSetLevel n Θ₁ Θ₂ m (p + (1, 0)) =
      if downSetResidue n Θ₁ Θ₂ m p < (Θ₁ : ℕ) then
        downSetLevel n Θ₁ Θ₂ m p - 1 else downSetLevel n Θ₁ Θ₂ m p := by
  have hA := downSetModulus_pos n Θ₁ Θ₂
  have hd : (0 : ℤ) < (Θ₁ : ℕ) := by exact_mod_cast Θ₁.pos
  have hdA : (Θ₁ : ℕ) < downSetModulus n Θ₁ Θ₂ := by
    have hn : (0 : ℤ) < (n : ℕ) := by exact_mod_cast n.pos
    have h₂ : (0 : ℤ) < (Θ₂ : ℕ) := by exact_mod_cast Θ₂.pos
    dsimp [downSetModulus]
    omega
  have hraw : downSetRaw n Θ₁ Θ₂ m (p + (1, 0)) =
      downSetRaw n Θ₁ Θ₂ m p - (Θ₁ : ℕ) := by
    unfold downSetRaw
    simp
    ring
  unfold downSetLevel downSetResidue
  rw [hraw, int_ediv_sub_small _ _ _ hA hd hdA]

private theorem downSetLevel_north (n Θ₁ Θ₂ : ℕ+) (m : ℤ) (p : HexCoord) :
    downSetLevel n Θ₁ Θ₂ m (p + (0, 1)) =
      if downSetResidue n Θ₁ Θ₂ m p < (Θ₂ : ℕ) then
        downSetLevel n Θ₁ Θ₂ m p - 1 else downSetLevel n Θ₁ Θ₂ m p := by
  have hA := downSetModulus_pos n Θ₁ Θ₂
  have hd : (0 : ℤ) < (Θ₂ : ℕ) := by exact_mod_cast Θ₂.pos
  have hdA : (Θ₂ : ℕ) < downSetModulus n Θ₁ Θ₂ := by
    have hn : (0 : ℤ) < (n : ℕ) := by exact_mod_cast n.pos
    have h₁ : (0 : ℤ) < (Θ₁ : ℕ) := by exact_mod_cast Θ₁.pos
    dsimp [downSetModulus]
    omega
  have hraw : downSetRaw n Θ₁ Θ₂ m (p + (0, 1)) =
      downSetRaw n Θ₁ Θ₂ m p - (Θ₂ : ℕ) := by
    unfold downSetRaw
    simp
    ring
  unfold downSetLevel downSetResidue
  rw [hraw, int_ediv_sub_small _ _ _ hA hd hdA]

/-- The orientation on each triangle in the boundary matching of the down-set
at threshold `t` (§4.1.1 [`sec:canonical-extension`]). -/
private def downSetOrientation (n Θ₁ Θ₂ : ℕ+) (m : ℤ) (v : HexVertex) : Fin 3 :=
  let r := downSetResidue n Θ₁ Θ₂ m v.1
  if v.2 then
    if r < (Θ₁ : ℕ) then 0 else if r < (Θ₁ : ℕ) + (Θ₂ : ℕ) then 1 else 2
  else
    if r < (Θ₂ : ℕ) then 1 else if r < (Θ₁ : ℕ) + (Θ₂ : ℕ) then 0 else 2

/-- The residue of the down-set boundary is invariant under physical periods. -/
private theorem downSetResidue_periodic (n Θ₁ Θ₂ : ℕ+) (m : ℤ)
    (p q : HexCoord) (hpq : p - q ∈ diagonalLattice n Θ₁ Θ₂) :
    downSetResidue n Θ₁ Θ₂ m p = downSetResidue n Θ₁ Θ₂ m q := by
  obtain ⟨u, hu⟩ := hpq
  have hs : (Θ₁ : ℕ) * p.1 + (Θ₂ : ℕ) * p.2 -
      ((Θ₁ : ℕ) * q.1 + (Θ₂ : ℕ) * q.2) =
      downSetModulus n Θ₁ Θ₂ * ((Θ₁ : ℕ) * u.1 + (Θ₂ : ℕ) * u.2) := by
    calc
      (Θ₁ : ℕ) * p.1 + (Θ₂ : ℕ) * p.2 -
          ((Θ₁ : ℕ) * q.1 + (Θ₂ : ℕ) * q.2) =
          (Θ₁ : ℕ) * (p-q).1 + (Θ₂ : ℕ) * (p-q).2 := by simp; ring
      _ = (Θ₁ : ℕ) * (diagonalPeriods n Θ₁ Θ₂ u).1 +
          (Θ₂ : ℕ) * (diagonalPeriods n Θ₁ Θ₂ u).2 := by rw [← hu]
      _ = downSetModulus n Θ₁ Θ₂ * ((Θ₁ : ℕ) * u.1 + (Θ₂ : ℕ) * u.2) := by
          rw [diagonalPeriods_apply]
          simp [downSetModulus]
          ring
  have hraw : downSetRaw n Θ₁ Θ₂ m p =
      downSetRaw n Θ₁ Θ₂ m q -
        downSetModulus n Θ₁ Θ₂ * ((Θ₁ : ℕ) * u.1 + (Θ₂ : ℕ) * u.2) := by
    unfold downSetRaw
    linarith
  unfold downSetResidue
  rw [hraw]
  calc
    (downSetRaw n Θ₁ Θ₂ m q - downSetModulus n Θ₁ Θ₂ *
        ((Θ₁ : ℕ) * u.1 + (Θ₂ : ℕ) * u.2)) % downSetModulus n Θ₁ Θ₂ =
      (downSetRaw n Θ₁ Θ₂ m q + downSetModulus n Θ₁ Θ₂ *
        (-((Θ₁ : ℕ) * u.1 + (Θ₂ : ℕ) * u.2))) % downSetModulus n Θ₁ Θ₂ := by
          congr 1 <;> ring
    _ = downSetRaw n Θ₁ Θ₂ m q % downSetModulus n Θ₁ Θ₂ := by
      rw [Int.add_mul_emod_self_left]

/-- The periodic perfect matching cut out by the down-set boundary. -/
private noncomputable def downSetPeriodicMatching (n Θ₁ Θ₂ : ℕ+) (t : ℝ) :
    PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂) := by
  let m : ℤ := Int.floor t
  refine ⟨downSetOrientation n Θ₁ Θ₂ m, ?_, ?_⟩
  · intro v w hvw
    have hquot := (quotientHex_eq_iff _ _ _).mp hvw
    have hpq : v.1 - w.1 ∈ diagonalLattice n Θ₁ Θ₂ := hquot.1
    have hr := downSetResidue_periodic n Θ₁ Θ₂ m v.1 w.1 hpq
    simp [downSetOrientation, hr, hquot.2]
  · intro v
    rcases v with ⟨p, color⟩
    have hA := downSetModulus_pos n Θ₁ Θ₂
    have hsum : (Θ₁ : ℕ) + (Θ₂ : ℕ) < downSetModulus n Θ₁ Θ₂ := by
      have hn : (0 : ℤ) < (n : ℕ) := by exact_mod_cast n.pos
      dsimp [downSetModulus]
      omega
    rcases downSetResidue_bounds n Θ₁ Θ₂ m p with ⟨hr0, hrA⟩
    cases color
    · simp only [downSetOrientation, Bool.false_eq_true, ↓reduceIte]
      by_cases h₂ : downSetResidue n Θ₁ Θ₂ m p < (Θ₂ : ℕ)
      · have hshift := downSetResidue_eastSub n Θ₁ Θ₂ m p
        have hmod : (downSetResidue n Θ₁ Θ₂ m p + (Θ₁ : ℕ)) %
            downSetModulus n Θ₁ Θ₂ = downSetResidue n Θ₁ Θ₂ m p + (Θ₁ : ℕ) := by
          apply emod_add_of_lt <;> omega
        have hblack : downSetOrientation n Θ₁ Θ₂ m (blackVertex (p - (1, 0))) = 1 := by
          unfold downSetOrientation
          dsimp [blackVertex]
          simp only [hshift, hmod]
          split_ifs <;> omega
        simpa [downSetOrientation, lozengeNeighbor, honeycombWhiteNeighborCoord, h₂] using hblack
      · by_cases hsum' : downSetResidue n Θ₁ Θ₂ m p <
            (Θ₁ : ℕ) + (Θ₂ : ℕ)
        · have hshift := downSetResidue_north n Θ₁ Θ₂ m p
          have hmod : (downSetResidue n Θ₁ Θ₂ m p - (Θ₂ : ℕ)) %
              downSetModulus n Θ₁ Θ₂ = downSetResidue n Θ₁ Θ₂ m p - (Θ₂ : ℕ) := by
            apply emod_sub_of_le _ _ _ hA hr0 <;> omega
          have hblack : downSetOrientation n Θ₁ Θ₂ m (blackVertex (p + (0, 1))) = 0 := by
            unfold downSetOrientation
            dsimp [blackVertex]
            simp only [hshift, hmod]
            split_ifs <;> omega
          simpa [downSetOrientation, lozengeNeighbor, honeycombWhiteNeighborCoord, h₂, hsum'] using hblack
        · have hblack : downSetOrientation n Θ₁ Θ₂ m (blackVertex p) = 2 := by
            unfold downSetOrientation
            dsimp [blackVertex]
            split_ifs <;> omega
          simpa [downSetOrientation, lozengeNeighbor, honeycombWhiteNeighborCoord, h₂, hsum'] using hblack
    · simp only [downSetOrientation, ↓reduceIte]
      by_cases h₁ : downSetResidue n Θ₁ Θ₂ m p < (Θ₁ : ℕ)
      · have hshift := downSetResidue_northSub n Θ₁ Θ₂ m p
        have hmod : (downSetResidue n Θ₁ Θ₂ m p + (Θ₂ : ℕ)) %
            downSetModulus n Θ₁ Θ₂ = downSetResidue n Θ₁ Θ₂ m p + (Θ₂ : ℕ) := by
          apply emod_add_of_lt <;> omega
        have hwhite : downSetOrientation n Θ₁ Θ₂ m (whiteVertex (p - (0, 1))) = 0 := by
          unfold downSetOrientation
          dsimp [whiteVertex]
          simp only [hshift, hmod]
          split_ifs <;> omega
        simpa [downSetOrientation, lozengeNeighbor, honeycombNeighborCoord, h₁] using hwhite
      · by_cases h₂ : downSetResidue n Θ₁ Θ₂ m p <
            (Θ₁ : ℕ) + (Θ₂ : ℕ)
        · have hshift := downSetResidue_east n Θ₁ Θ₂ m p
          have hmod : (downSetResidue n Θ₁ Θ₂ m p - (Θ₁ : ℕ)) %
              downSetModulus n Θ₁ Θ₂ = downSetResidue n Θ₁ Θ₂ m p - (Θ₁ : ℕ) := by
            apply emod_sub_of_le _ _ _ hA hr0 <;> omega
          have hwhite : downSetOrientation n Θ₁ Θ₂ m (whiteVertex (p + (1, 0))) = 1 := by
            unfold downSetOrientation
            dsimp [whiteVertex]
            simp only [hshift, hmod]
            split_ifs <;> omega
          simpa [downSetOrientation, lozengeNeighbor, honeycombNeighborCoord, h₁, h₂] using hwhite
        · have hwhite : downSetOrientation n Θ₁ Θ₂ m (whiteVertex p) = 2 := by
            unfold downSetOrientation
            dsimp [whiteVertex]
            split_ifs <;> omega
          simpa [downSetOrientation, lozengeNeighbor, honeycombNeighborCoord, h₁, h₂] using hwhite

/-- The normalized height of the down-set matching is the threshold height
normalized at the origin. -/
private theorem downSetMatching_height (n Θ₁ Θ₂ : ℕ+) (t : ℝ)
    (p : HexCoord) :
    matchingHeight (downSetPeriodicMatching n Θ₁ Θ₂ t) p =
      downSetLevel n Θ₁ Θ₂ (Int.floor t) p -
        downSetLevel n Θ₁ Θ₂ (Int.floor t) 0 := by
  let M := downSetPeriodicMatching n Θ₁ Θ₂ t
  let m : ℤ := Int.floor t
  let H := fun p => downSetLevel n Θ₁ Θ₂ m p - downSetLevel n Θ₁ Θ₂ m 0
  have he : ∀ p, H (p + (1, 0)) = H p + matchingEastStep M p := by
    intro p
    have hl := downSetLevel_east n Θ₁ Θ₂ m p
    have hs : matchingEastStep M p =
        if downSetResidue n Θ₁ Θ₂ m p < (Θ₁ : ℕ) then -1 else 0 := by
      by_cases hr : downSetResidue n Θ₁ Θ₂ (Int.floor t) p < (Θ₁ : ℕ)
      · simp [matchingEastStep, M, downSetPeriodicMatching, downSetOrientation,
          blackVertex, m, hr]
      · simp [matchingEastStep, M, downSetPeriodicMatching, downSetOrientation,
          blackVertex, m, hr] <;> split_ifs <;> norm_num
    simp only [H]
    rw [hl, hs]
    split_ifs <;> ring
  have hn : ∀ p, H (p + (0, 1)) = H p + matchingNorthStep M p := by
    intro p
    have hl := downSetLevel_north n Θ₁ Θ₂ m p
    have hs : matchingNorthStep M p =
        if downSetResidue n Θ₁ Θ₂ m p < (Θ₂ : ℕ) then -1 else 0 := by
      by_cases hr : downSetResidue n Θ₁ Θ₂ (Int.floor t) p < (Θ₂ : ℕ)
      · simp [matchingNorthStep, M, downSetPeriodicMatching, downSetOrientation,
          whiteVertex, m, hr]
      · simp [matchingNorthStep, M, downSetPeriodicMatching, downSetOrientation,
          whiteVertex, m, hr] <;> split_ifs <;> norm_num
    simp only [H]
    rw [hl, hs]
    split_ifs <;> ring
  have h0 : H 0 = 0 := by simp [H]
  have h := matchingHeight_unique M H he hn p
  rw [h0, add_zero] at h
  simpa [H, M, m] using h.symm

/-- The down-set boundary is the matching surface up to a global diagonal
translation, which is the same torus tiling (§4.1.1 [`sec:canonical-extension`]). -/
private theorem downSetSurface_eq_matchingSurface_translate (n Θ₁ Θ₂ : ℕ+) (t : ℝ)
    (ht : ∀ z : ℤ, t ≠ (z : ℝ)) (c : ℤ × ℤ × ℤ) :
    downSetSurface n Θ₁ Θ₂ t c =
      matchingSurface (downSetPeriodicMatching n Θ₁ Θ₂ t)
        (c - (downSetLevel n Θ₁ Θ₂ (Int.floor t) 0,
          downSetLevel n Θ₁ Θ₂ (Int.floor t) 0,
          downSetLevel n Θ₁ Θ₂ (Int.floor t) 0)) := by
  rcases c with ⟨x, y, z⟩
  let p : HexCoord := (x-z, y-z)
  let A := downSetModulus n Θ₁ Θ₂
  let s := (Θ₁ : ℕ) * p.1 + (Θ₂ : ℕ) * p.2
  let H0 := downSetLevel n Θ₁ Θ₂ (Int.floor t) 0
  have hA : 0 < A := by dsimp [A]; exact downSetModulus_pos n Θ₁ Θ₂
  have hlinear : downSetHeight n Θ₁ Θ₂ (x, y, z) = s + A * z := by
    dsimp [downSetHeight, p, s, A, downSetModulus]
    ring
  have hcut := int_cast_lt_iff_le_floor t ht (downSetHeight n Θ₁ Θ₂ (x,y,z))
  have hdiv : (z : ℤ) ≤ downSetLevel n Θ₁ Θ₂ (Int.floor t) p ↔
      A * z ≤ Int.floor t - s := by
    dsimp [downSetLevel, downSetRaw, A, s]
    simpa [mul_comm, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
      (Int.le_ediv_iff_mul_le hA)
  have hsource : downSetHeight n Θ₁ Θ₂ (x,y,z) ≤ Int.floor t ↔
      z ≤ downSetLevel n Θ₁ Θ₂ (Int.floor t) p := by
    rw [hlinear]
    have hsum : s + A * z ≤ Int.floor t ↔ A * z ≤ Int.floor t - s := by
      constructor <;> intro h <;> nlinarith
    exact hsum.trans hdiv.symm
  have hleft : downSetSurface n Θ₁ Θ₂ t (x,y,z) =
      decide (z ≤ downSetLevel n Θ₁ Θ₂ (Int.floor t) p) := by
    by_cases hp : downSetHeight n Θ₁ Θ₂ (x, y, z) < t
    · have hz : z ≤ downSetLevel n Θ₁ Θ₂ (Int.floor t) p :=
        (hcut.trans hsource).mp hp
      simp [downSetSurface, hp, hz]
    · have hz : ¬ z ≤ downSetLevel n Θ₁ Θ₂ (Int.floor t) p := by
        intro hz
        exact hp ((hcut.trans hsource).mpr hz)
      simp [downSetSurface, hp, hz]
  have hcube : (x,y,z) - (H0,H0,H0) = matchingCube p (z-H0) := by
    ext <;> simp [matchingCube, p, diagProj, H0] <;> ring
  have hheight := downSetMatching_height n Θ₁ Θ₂ t p
  have hright : matchingSurface (downSetPeriodicMatching n Θ₁ Θ₂ t)
      ((x,y,z) - (H0,H0,H0)) = decide (z ≤ downSetLevel n Θ₁ Θ₂ (Int.floor t) p) := by
    rw [hcube, matchingSurface_diagonal_ends]
    rw [hheight]
    simp [H0]
  rw [hleft, hright]

/-- A torus tiling, represented by its perfect matching on the existing
diagonal honeycomb quotient (§4.1.1 [`sec:canonical-extension`]). -/
abbrev TorusTiling (n Θ₁ Θ₂ : ℕ+) :=
  HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)

/-- The physical sector `M_Γ`: matchings whose lifted stepped-surface periods
are exactly the physical periods (§4.1.1 [`sec:canonical-extension`]). -/
def gammaCompatible (n Θ₁ Θ₂ : ℕ+) : Set (TorusTiling n Θ₁ Θ₂) :=
  {M | ∀ p : HexCoord,
    matchingPeriodHom (physicalMatchingEquiv n Θ₁ Θ₂ M)
      ⟨diagonalPeriods n Θ₁ Θ₂ p, ⟨p, rfl⟩⟩ = physicalPeriods n Θ₁ Θ₂ p}

/-- The physical Gamma-compatible sector is finite because the honeycomb torus
has a finite vertex set and therefore only finitely many perfect matchings. -/
theorem gammaCompatible_finite (n Θ₁ Θ₂ : ℕ+) :
    (gammaCompatible n Θ₁ Θ₂).Finite := by
  classical
  letI : Finite (DiagonalTorus n Θ₁ Θ₂) := diagonalTorusFinite n Θ₁ Θ₂
  letI : Finite (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := inferInstance
  letI : Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Fintype.ofFinite _
  letI : Finite (TorusTiling n Θ₁ Θ₂) :=
    Finite.of_injective (fun M : TorusTiling n Θ₁ Θ₂ => M.mate) (by
      intro M N h
      exact HoneycombTorusMatching.ext h)
  exact Set.finite_univ.subset (by intro M hM; trivial)

/-- The explicit down-set boundary matching has the physical periods, so the
Gamma-compatible sector is nonempty for every nonintegral threshold
(§4.1.1 [`sec:canonical-extension`]). -/
theorem gammaCompatible_nonempty (n Θ₁ Θ₂ : ℕ+) (t : ℝ)
    (_ht : ∀ z : ℤ, t ≠ (z : ℝ)) :
    (gammaCompatible n Θ₁ Θ₂).Nonempty := by
  let P := (downSetPeriodicMatching n Θ₁ Θ₂ t).descend
  refine ⟨P, ?_⟩
  intro p
  have hequiv : physicalMatchingEquiv n Θ₁ Θ₂ P =
      downSetPeriodicMatching n Θ₁ Θ₂ t := by
    have hdesc : (physicalMatchingEquiv n Θ₁ Θ₂).symm
        (downSetPeriodicMatching n Θ₁ Θ₂ t) = P := rfl
    rw [← hdesc]
    exact (physicalMatchingEquiv n Θ₁ Θ₂).apply_symm_apply _
  have hperiod :
      matchingPeriodHom (physicalMatchingEquiv n Θ₁ Θ₂ P)
        ⟨diagonalPeriods n Θ₁ Θ₂ p, ⟨p, rfl⟩⟩ =
      matchingPeriodHom (downSetPeriodicMatching n Θ₁ Θ₂ t)
        ⟨diagonalPeriods n Θ₁ Θ₂ p, ⟨p, rfl⟩⟩ := by
    rw [hequiv]
  rw [hperiod]
  have hsum : (Θ₁ : ℕ) * (diagonalPeriods n Θ₁ Θ₂ p).1 +
      (Θ₂ : ℕ) * (diagonalPeriods n Θ₁ Θ₂ p).2 =
      downSetModulus n Θ₁ Θ₂ * ((Θ₁ : ℕ) * p.1 + (Θ₂ : ℕ) * p.2) := by
    rw [diagonalPeriods_apply]
    simp [downSetModulus]
    ring
  have hlevel : downSetLevel n Θ₁ Θ₂ (Int.floor t)
      (diagonalPeriods n Θ₁ Θ₂ p) =
      downSetLevel n Θ₁ Θ₂ (Int.floor t) 0 -
        ((Θ₁ : ℕ) * p.1 + (Θ₂ : ℕ) * p.2) := by
    change downSetRaw n Θ₁ Θ₂ (Int.floor t) (diagonalPeriods n Θ₁ Θ₂ p) /
        downSetModulus n Θ₁ Θ₂ = _
    have hraw : downSetRaw n Θ₁ Θ₂ (Int.floor t) (diagonalPeriods n Θ₁ Θ₂ p) =
        downSetRaw n Θ₁ Θ₂ (Int.floor t) 0 - downSetModulus n Θ₁ Θ₂ *
          ((Θ₁ : ℕ) * p.1 + (Θ₂ : ℕ) * p.2) := by
      unfold downSetRaw
      rw [← hsum]
      simp <;> ring
    rw [hraw]
    exact int_ediv_sub_mul _ _ _ (downSetModulus_pos n Θ₁ Θ₂)
  have hh := downSetMatching_height n Θ₁ Θ₂ t
    (diagonalPeriods n Θ₁ Θ₂ p)
  rw [hlevel] at hh
  change ( (diagonalPeriods n Θ₁ Θ₂ p).1 +
      matchingHeight (downSetPeriodicMatching n Θ₁ Θ₂ t)
        (diagonalPeriods n Θ₁ Θ₂ p),
      (diagonalPeriods n Θ₁ Θ₂ p).2 +
      matchingHeight (downSetPeriodicMatching n Θ₁ Θ₂ t)
        (diagonalPeriods n Θ₁ Θ₂ p),
      matchingHeight (downSetPeriodicMatching n Θ₁ Θ₂ t)
        (diagonalPeriods n Θ₁ Θ₂ p)) =
    physicalPeriods n Θ₁ Θ₂ p
  have hheight : matchingHeight (downSetPeriodicMatching n Θ₁ Θ₂ t)
      (diagonalPeriods n Θ₁ Θ₂ p) = -((Θ₁ : ℕ) * p.1 + (Θ₂ : ℕ) * p.2) := by
    rw [hh]
    ring
  have hfirst : (diagonalPeriods n Θ₁ Θ₂ p).1 -
      ((Θ₁ : ℕ) * p.1 + (Θ₂ : ℕ) * p.2) = p.1 * (n : ℕ) := by
    rw [diagonalPeriods_apply]
    ring
  have hsecond : (diagonalPeriods n Θ₁ Θ₂ p).2 -
      ((Θ₁ : ℕ) * p.1 + (Θ₂ : ℕ) * p.2) = p.2 * (n : ℕ) := by
    rw [diagonalPeriods_apply]
    ring
  rw [hheight]
  ext <;> simp [physicalPeriods, sub_eq_add_neg] <;> nlinarith [hfirst, hsecond]

/-- The kernel of diagonal projection consists of the integer diagonal. -/
private theorem diagonalProjection_kernel (v : ℤ × ℤ × ℤ)
    (hv : diagonalProjection v = 0) : ∃ k : ℤ, v = (k, k, k) := by
  rcases v with ⟨x, y, z⟩
  change (x - z, y - z) = (0, 0) at hv
  have hx : x = z := by exact sub_eq_zero.mp (congrArg Prod.fst hv)
  have hy : y = z := by exact sub_eq_zero.mp (congrArg Prod.snd hv)
  exact ⟨z, by simp [hx, hy]⟩

/-- The projection equation forces every period difference into the integer
diagonal kernel. This is the auxiliary-sector classification at §4.1.1 [`sec:canonical-extension`]. -/
theorem exactSector_period_classification (n Θ₁ Θ₂ : ℕ+)
    (M : TorusTiling n Θ₁ Θ₂)
    (_hM : M ∉ gammaCompatible n Θ₁ Θ₂) :
    ∀ p : HexCoord, ∃ k : ℤ,
      matchingPeriodHom (physicalMatchingEquiv n Θ₁ Θ₂ M)
        ⟨diagonalPeriods n Θ₁ Θ₂ p, ⟨p, rfl⟩⟩ =
        physicalPeriods n Θ₁ Θ₂ p + (k, k, k) := by
  intro p
  let t : diagonalLattice n Θ₁ Θ₂ :=
    ⟨diagonalPeriods n Θ₁ Θ₂ p, ⟨p, rfl⟩⟩
  have hproj : diagonalProjection (matchingPeriodHom
      (physicalMatchingEquiv n Θ₁ Θ₂ M) t) =
      diagonalProjection (physicalPeriods n Θ₁ Θ₂ p) := by
    rw [matchingPeriodHom_projection]
    rfl
  have hkernel : diagonalProjection
      (matchingPeriodHom (physicalMatchingEquiv n Θ₁ Θ₂ M) t -
        physicalPeriods n Θ₁ Θ₂ p) = 0 := by
    rw [map_sub, hproj, sub_self]
  obtain ⟨k, hk⟩ := diagonalProjection_kernel _ hkernel
  refine ⟨k, ?_⟩
  have hsub := sub_eq_iff_eq_add.mp hk
  simpa [t, add_comm] using hsub

/-!
### Statements

`gammaCompatible`:

```lean
def gammaCompatible (n Θ₁ Θ₂ : ℕ+) : Set (TorusTiling n Θ₁ Θ₂) :=
  {M | ∀ p : HexCoord,
    matchingPeriodHom (physicalMatchingEquiv n Θ₁ Θ₂ M)
      ⟨diagonalPeriods n Θ₁ Θ₂ p, ⟨p, rfl⟩⟩ = physicalPeriods n Θ₁ Θ₂ p}
```

- Fixed physical periods and torus: `n Θ₁ Θ₂` index the physical period homomorphism and the
  diagonal honeycomb quotient.
- For each torus tiling: `M` ranges over `TorusTiling`, the `HoneycombTorusMatching`
  carrier.
- Compatibility condition: for each period parameter `p`, the lifted period homomorphism equals
  the restriction of `physicalPeriods`; `matchingSurface` supplies the monotone lift and its
  diagonal ends.
- `M_Γ`: the set comprehension is the physical sector.

`gammaCompatible_nonempty`:

```lean
theorem gammaCompatible_nonempty (n Θ₁ Θ₂ : ℕ+) (t : ℝ)
    (_ht : ∀ z : ℤ, t ≠ (z : ℝ)) :
    (gammaCompatible n Θ₁ Θ₂).Nonempty
```

- Positive parameters: `n Θ₁ Θ₂ : ℕ+`.
- Nonintegral threshold: `t : ℝ` and `_ht` states it differs from every integer.
- For each such threshold: `t` is quantified before the conclusion.
- Down-set boundary and physical sector: the conclusion is nonemptiness, witnessed by the matching
  induced by the threshold down-set; `downSetSurface_eq_matchingSurface_translate` identifies its
  surface with the matching surface up to a global diagonal translation, and its periods are
  proved to equal `physicalPeriods`.

`exactSector_period_classification`:

```lean
theorem exactSector_period_classification (n Θ₁ Θ₂ : ℕ+)
    (M : TorusTiling n Θ₁ Θ₂)
    (_hM : M ∉ gammaCompatible n Θ₁ Θ₂) :
    ∀ p : HexCoord, ∃ k : ℤ,
      matchingPeriodHom (physicalMatchingEquiv n Θ₁ Θ₂ M)
        ⟨diagonalPeriods n Θ₁ Θ₂ p, ⟨p, rfl⟩⟩ =
        physicalPeriods n Θ₁ Θ₂ p + (k, k, k)
```

- Fixed torus and physical periods: `n Θ₁ Θ₂` and the associated diagonal lattice.
- Tiling outside the physical sector: `_hM` is the exclusion from `gammaCompatible`.
- For each tiling: `M` is quantified before the conclusion.
- Periods differ by integer multiples of `(1,1,1)`: the conclusion is for every `p`, with an
  existential diagonal coefficient `k`.
-/

end TiltedIsing.Impl.Lozenge

end
