-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.External.Defs.HexCoord
public import TiltedIsing.Impl.HoneycombParity.Moved

/-!
# A skew-adapted basis of a finite-index period lattice (honeycomb-parity input)

For a finite-index subgroup `L` of `ℤ²` we choose `d, k > 0` and `u ∈ L` such that the image of
`L` under the skew coordinate `s(x, y) = x - y` is `dℤ`, `L ∩ ker s = ℤ(k, k)`, `s(u) = d`; then
`L = ℤu ⊕ ℤ(k, k)`.
-/

@[expose] public section

namespace TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Lozenge

/-- A subgroup of `ℤ` with a positive element has a positive generator. -/
theorem exists_pos_dvd_generator (S : AddSubgroup ℤ) (hS : ∃ x ∈ S, 0 < x) :
    ∃ d : ℤ, 0 < d ∧ d ∈ S ∧ ∀ x ∈ S, d ∣ x := by
  obtain ⟨⟨g, hg⟩, hgen⟩ := (AddSubgroup.isAddCyclic S).exists_generator
  have hdvd : ∀ x ∈ S, g ∣ x := fun x hx => by
    have := hgen ⟨x, hx⟩
    rw [AddSubgroup.mem_zmultiples_iff] at this
    obtain ⟨n, hn⟩ := this
    exact ⟨n, by have := congrArg Subtype.val hn; simpa [mul_comm] using this.symm⟩
  obtain ⟨x, hx, hxpos⟩ := hS
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hdvd x hx
    omega
  refine ⟨|g|, abs_pos.mpr hg0, ?_, fun y hy => ?_⟩
  · rcases abs_choice g with h | h <;> rw [h]
    · exact hg
    · exact S.neg_mem hg
  · exact (abs_dvd g y).mpr (hdvd y hy)

/-- The diagonal embedding `m ↦ (m, m)`. -/
def diagHom : ℤ →+ HexCoord := (AddMonoidHom.id ℤ).prod (AddMonoidHom.id ℤ)

@[simp] theorem diagHom_apply (m : ℤ) : diagHom m = (m, m) := rfl

/-- Skew-adapted basis data of a finite-index period lattice. -/
theorem exists_skewBasis (L : AddSubgroup HexCoord) [Finite (HexCoord ⧸ L)] :
    ∃ (d k : ℕ) (u : HexCoord), 0 < d ∧ 0 < k ∧ u ∈ L ∧ (((k : ℤ), (k : ℤ)) : HexCoord) ∈ L ∧
      skew u = d ∧ ∀ t ∈ L, ∃ j m : ℤ, t = j • u + m • (((k : ℤ), (k : ℤ)) : HexCoord) := by
  have hfin : L.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  have hmem : ∀ x : HexCoord, L.index • x ∈ L := fun x => AddSubgroup.nsmul_index_mem L x
  have hI : (0 : ℤ) < L.index := by exact_mod_cast Nat.pos_of_ne_zero hfin
  -- the skew image `dℤ`
  obtain ⟨d, hd0, hdS, hdvd⟩ := exists_pos_dvd_generator (L.map skew)
    ⟨L.index, ⟨L.index • ((1 : ℤ), (0 : ℤ)), hmem _, by simp⟩, hI⟩
  obtain ⟨u, huL, hud⟩ := AddSubgroup.mem_map.mp hdS
  -- the diagonal part `kℤ`
  obtain ⟨k, hk0, hkK, hkdvd⟩ := exists_pos_dvd_generator (L.comap diagHom)
    ⟨L.index, by simpa using hmem ((1 : ℤ), (1 : ℤ)), hI⟩
  lift d to ℕ using hd0.le
  lift k to ℕ using hk0.le
  refine ⟨d, k, u, by omega, by omega, huL, hkK, hud, ?_⟩
  intro t ht
  obtain ⟨j, hj⟩ := hdvd (skew t) ⟨t, ht, rfl⟩
  have hmt : t - j • u ∈ L := L.sub_mem ht (L.zsmul_mem huL j)
  have hs0 : skew (t - j • u) = 0 := by
    rw [map_sub, map_zsmul, hud, hj, smul_eq_mul]; ring
  have hdiag : (t - j • u).1 = (t - j • u).2 := by
    have := hs0; simp only [skew_apply] at this; omega
  have hmem2 : diagHom (t - j • u).1 ∈ L := by
    have : diagHom (t - j • u).1 = t - j • u := by
      simp only [diagHom_apply]; exact Prod.ext rfl hdiag
    rw [this]; exact hmt
  obtain ⟨m, hm⟩ := hkdvd (t - j • u).1 hmem2
  refine ⟨j, m, ?_⟩
  have h1 : (t - j • u) = m • (((k : ℤ), (k : ℤ)) : HexCoord) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, smul_eq_mul]; rw [hm]; ring
    · simp only [Prod.smul_snd, smul_eq_mul]; rw [← hdiag, hm]; ring
  rw [← h1]; abel

/-- `(d, k, u)` is skew-adapted basis data of the period lattice `L`. -/
def IsSkewBasis (L : AddSubgroup HexCoord) (d k : ℕ) (u : HexCoord) : Prop :=
  0 < d ∧ 0 < k ∧ u ∈ L ∧ (((k : ℤ), (k : ℤ)) : HexCoord) ∈ L ∧ skew u = d ∧
    ∀ t ∈ L, ∃ j m : ℤ, t = j • u + m • (((k : ℤ), (k : ℤ)) : HexCoord)

/-- Every finite-index period lattice has skew-adapted basis data. -/
theorem exists_isSkewBasis (L : AddSubgroup HexCoord) [Finite (HexCoord ⧸ L)] :
    ∃ (d k : ℕ) (u : HexCoord), IsSkewBasis L d k u := by
  obtain ⟨d, k, u, h⟩ := exists_skewBasis L
  exact ⟨d, k, u, h⟩

end TiltedIsing.Impl.HoneycombParity

end
