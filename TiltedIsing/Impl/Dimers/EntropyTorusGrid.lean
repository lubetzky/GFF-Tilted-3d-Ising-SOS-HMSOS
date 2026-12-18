-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.EntropyTorusGeometry
public import TiltedIsing.Impl.Dimers.TorusPressureFourier
import Mathlib.Tactic

/-!
# Square-grid blocks on the finite honeycomb torus

The quotient black vertices are identified with the `(n+3) × (n+3)` residue grid using the
Fourier-coordinate equivalence. This module tiles the largest square whose side is a
multiple of a fixed block size and bounds the uncovered boundary strips (internal entropy route
for the proof of the free-liquid entropy–pressure input).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge

/-- The square torus represented as a finite coordinate grid. -/
@[expose] noncomputable def squareTorusFinGridEquiv (n : ℕ) :
    (Fin (n + 3) × Fin (n + 3)) ≃
      (HexCoord ⧸ squareHoneycombPeriod n) :=
  (Equiv.prodCongr (ZMod.finEquiv (n + 3)) (ZMod.finEquiv (n + 3))).trans
    (squareTorusCoordinateEquiv n).symm

theorem squareTorusGrid_side_mul_le (n L : ℕ) (_hL : 0 < L) :
    (n + 3) / L * L ≤ n + 3 := Nat.div_mul_le_self _ _

/-- A coordinate cell in the block indexed by `(i,j)`, with local coordinates `(x,y)`. -/
@[expose] def squareTorusGridCell (n L : ℕ) (hL : 0 < L)
    (i j : Fin ((n + 3) / L)) (x y : Fin L) : Fin (n + 3) × Fin (n + 3) :=
  (⟨i.1 * L + x.1, by
      have hi : (i.1 + 1) * L ≤ ((n + 3) / L) * L :=
        Nat.mul_le_mul_right L (Nat.succ_le_of_lt i.2)
      have hx := x.2
      have hm := squareTorusGrid_side_mul_le n L hL
      have hi' : i.1 * L + L ≤ ((n + 3) / L) * L := by
        simpa [Nat.succ_mul] using hi
      exact lt_of_lt_of_le (Nat.add_lt_add_left hx (i.1 * L))
        (le_trans hi' hm)⟩,
    ⟨j.1 * L + y.1, by
      have hj : (j.1 + 1) * L ≤ ((n + 3) / L) * L :=
        Nat.mul_le_mul_right L (Nat.succ_le_of_lt j.2)
      have hy := y.2
      have hm := squareTorusGrid_side_mul_le n L hL
      have hj' : j.1 * L + L ≤ ((n + 3) / L) * L := by
        simpa [Nat.succ_mul] using hj
      exact lt_of_lt_of_le (Nat.add_lt_add_left hy (j.1 * L))
        (le_trans hj' hm)⟩)

/-- The image of one `L × L` square in the `(n+3)`-periodic black-vertex grid. -/
@[expose] noncomputable def squareTorusGridBlock (n L : ℕ) (hL : 0 < L)
    (i j : Fin ((n + 3) / L)) : Finset (HexCoord ⧸ squareHoneycombPeriod n) :=
  (Finset.univ : Finset (Fin L × Fin L)).image fun xy =>
    squareTorusFinGridEquiv n (squareTorusGridCell n L hL i j xy.1 xy.2)

/-- All full square tiles in the quotient-coordinate grid. -/
@[expose] noncomputable def squareTorusGridBlockUnion (n L : ℕ) (hL : 0 < L) :
    Finset (HexCoord ⧸ squareHoneycombPeriod n) :=
  (Finset.univ : Finset (Fin ((n + 3) / L) × Fin ((n + 3) / L))).biUnion
    fun ij => squareTorusGridBlock n L hL ij.1 ij.2

/-- The uncovered boundary strip after taking every full `L × L` tile. -/
@[expose] noncomputable def squareTorusGridRemainder (n L : ℕ) (hL : 0 < L) :
    Finset (HexCoord ⧸ squareHoneycombPeriod n) :=
  Finset.univ \ squareTorusGridBlockUnion n L hL

/-- The coordinate square covered by the full tiles, viewed in the quotient torus. -/
@[expose] noncomputable def squareTorusGridInterior (n L : ℕ) (hL : 0 < L) :
    Finset (HexCoord ⧸ squareHoneycombPeriod n) :=
  let k := (n + 3) / L * L
  let hk : k ≤ n + 3 := squareTorusGrid_side_mul_le n L hL
  (Finset.univ : Finset (Fin k × Fin k)).image fun xy =>
    squareTorusFinGridEquiv n (Fin.castLE hk xy.1, Fin.castLE hk xy.2)

private theorem squareTorusGridInterior_card (n L : ℕ) (hL : 0 < L) :
    (squareTorusGridInterior n L hL).card = (((n + 3) / L * L) ^ 2) := by
  classical
  let k := (n + 3) / L * L
  let hk : k ≤ n + 3 := squareTorusGrid_side_mul_le n L hL
  have hinj : Function.Injective (fun xy : Fin k × Fin k =>
      squareTorusFinGridEquiv n (Fin.castLE hk xy.1, Fin.castLE hk xy.2)) := by
    intro xy zw h
    have h' := (squareTorusFinGridEquiv n).injective h
    have hfst : xy.1.1 = zw.1.1 := congrArg (fun p : Fin (n + 3) × Fin (n + 3) => p.1.1) h'
    have hsnd : xy.2.1 = zw.2.1 := congrArg (fun p : Fin (n + 3) × Fin (n + 3) => p.2.1) h'
    apply Prod.ext
    · apply Fin.ext
      exact hfst
    · apply Fin.ext
      exact hsnd
  rw [squareTorusGridInterior, Finset.card_image_of_injective _ hinj]
  simp [k, Finset.card_product, pow_two]

/-- Translation vector from the origin square to tile `(i,j)`. -/
@[expose] def squareTorusGridOffset (n L : ℕ)
    (i j : Fin ((n + 3) / L)) : HexCoord ⧸ squareHoneycombPeriod n :=
  QuotientAddGroup.mk (((i.1 * L : ℕ) : ℤ), ((j.1 * L : ℕ) : ℤ))

private theorem squareTorusFinEquiv_apply_val (n : ℕ) (x : Fin (n + 3)) :
    ZMod.finEquiv (n + 3) x = (x.1 : ZMod (n + 3)) := by
  apply ZMod.val_injective
  change x.1 = (x.1 : ZMod (n + 3)).val
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt x.2]

private theorem squareTorusFinGridEquiv_eq_mk (n : ℕ)
    (xy : Fin (n + 3) × Fin (n + 3)) :
    squareTorusFinGridEquiv n xy =
      QuotientAddGroup.mk ((xy.1.1 : ℤ), (xy.2.1 : ℤ)) := by
  have hleft : squareTorusCoordinateEquiv n (squareTorusFinGridEquiv n xy) =
      (ZMod.finEquiv (n + 3) xy.1, ZMod.finEquiv (n + 3) xy.2) := by
    simp only [squareTorusFinGridEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  have hright : squareTorusCoordinateEquiv n
      (QuotientAddGroup.mk ((xy.1.1 : ℤ), (xy.2.1 : ℤ))) =
      (((xy.1.1 : ℤ) : ZMod (n + 3)), ((xy.2.1 : ℤ) : ZMod (n + 3))) := by
    rw [squareTorusCoordinateEquiv_mk]
  apply (squareTorusCoordinateEquiv n).injective
  rw [hleft, hright]
  apply Prod.ext
  · simpa only [Int.cast_natCast] using squareTorusFinEquiv_apply_val n xy.1
  · simpa only [Int.cast_natCast] using squareTorusFinEquiv_apply_val n xy.2

private theorem squareTorusGridCell_eq_translate (n L : ℕ) (hL : 0 < L)
    (i j : Fin ((n + 3) / L)) (x y : Fin L) :
    squareTorusFinGridEquiv n (squareTorusGridCell n L hL i j x y) =
      squareTorusCoordinateTranslateEquiv n
        (-squareTorusGridOffset n L i j)
        (QuotientAddGroup.mk ((x.1 : ℤ), (y.1 : ℤ))) := by
  rw [squareTorusFinGridEquiv_eq_mk]
  change QuotientAddGroup.mk
      (((i.1 * L + x.1 : ℕ) : ℤ), ((j.1 * L + y.1 : ℕ) : ℤ)) = _
  change QuotientAddGroup.mk
      (((i.1 * L + x.1 : ℕ) : ℤ), ((j.1 * L + y.1 : ℕ) : ℤ)) =
    QuotientAddGroup.mk ((x.1 : ℤ), (y.1 : ℤ)) -
      (-squareTorusGridOffset n L i j)
  rw [sub_neg_eq_add, squareTorusGridOffset, ← QuotientAddGroup.mk_add]
  congr 1 <;> ext <;> simp [Int.natCast_add, add_comm]

/-- Each tile is a translate of the origin `L × L` square, so its record entropy is the same.
The translation invariance is that of the finite torus law (EntropyTorusFinite, the proof of Lemma 5.3 [`lem:entropy-patch`]). -/
theorem squareTorusGridBlock_eq_translateRect (n L : ℕ) (hL : 0 < L)
    (i j : Fin ((n + 3) / L)) :
    squareTorusGridBlock n L hL i j =
      (squareTorusRectBlock n L).map
        (squareTorusCoordinateTranslateEquiv n
          (-squareTorusGridOffset n L i j)).toEmbedding := by
  classical
  ext z
  constructor
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨xy, _, rfl⟩
    apply Finset.mem_map.mpr
    refine ⟨QuotientAddGroup.mk ((xy.1.1 : ℤ), (xy.2.1 : ℤ)), ?_, ?_⟩
    · change QuotientAddGroup.mk ((xy.1.1 : ℤ), (xy.2.1 : ℤ)) ∈
        (squareBlockIntegerCoordinates L).image QuotientAddGroup.mk
      apply Finset.mem_image.mpr
      refine ⟨((xy.1.1 : ℤ), (xy.2.1 : ℤ)), ?_, rfl⟩
      change ((xy.1.1 : ℤ), (xy.2.1 : ℤ)) ∈
        (squareBlockCoordinates L).image fun p => ((p.1 : ℤ), (p.2 : ℤ))
      apply Finset.mem_image.mpr
      refine ⟨(xy.1.1, xy.2.1), ?_, rfl⟩
      simp [squareBlockCoordinates]
    · exact (squareTorusGridCell_eq_translate n L hL i j xy.1 xy.2).symm
  · intro hz
    rcases Finset.mem_map.mp hz with ⟨q, hq, hqz⟩
    rcases Finset.mem_image.mp hq with ⟨pInt, hpInt, hqeq⟩
    rcases Finset.mem_image.mp hpInt with ⟨pNat, hpNat, hpIntEq⟩
    change pNat ∈ squareBlockCoordinates L at hpNat
    have hp' : pNat.1 < L ∧ pNat.2 < L := by
      simpa [squareBlockCoordinates] using hpNat
    let x : Fin L := ⟨pNat.1, hp'.1⟩
    let y : Fin L := ⟨pNat.2, hp'.2⟩
    apply Finset.mem_image.mpr
    refine ⟨(x, y), Finset.mem_univ _, ?_⟩
    calc
      squareTorusFinGridEquiv n (squareTorusGridCell n L hL i j x y) =
          squareTorusCoordinateTranslateEquiv n
            (-squareTorusGridOffset n L i j)
            (QuotientAddGroup.mk ((pNat.1 : ℤ), (pNat.2 : ℤ))) := by
              simpa [x, y] using squareTorusGridCell_eq_translate n L hL i j x y
      _ = z := by simpa [hpIntEq, hqeq] using hqz

private theorem squareTorusGridUnion_eq_interior (n L : ℕ) (hL : 0 < L) :
    squareTorusGridBlockUnion n L hL = squareTorusGridInterior n L hL := by
  classical
  let q := (n + 3) / L
  let k := q * L
  have hk : q * L ≤ n + 3 := by
    dsimp [q]
    exact squareTorusGrid_side_mul_le n L hL
  ext z
  constructor
  · intro hz
    rcases Finset.mem_biUnion.mp hz with ⟨ij, _, hblock⟩
    rcases Finset.mem_image.mp hblock with ⟨xy, _, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨(⟨(ij.1.1 * L + xy.1.1), ?_⟩, ⟨(ij.2.1 * L + xy.2.1), ?_⟩),
      Finset.mem_univ _, ?_⟩
    · have hi : (ij.1.1 + 1) * L ≤ q * L :=
        Nat.mul_le_mul_right L (Nat.succ_le_of_lt ij.1.2)
      have hi' : ij.1.1 * L + L ≤ q * L := by simpa [Nat.succ_mul] using hi
      have hx := xy.1.2
      have hlt := Nat.add_lt_add_left hx (ij.1.1 * L)
      exact lt_of_lt_of_le hlt (by simpa [k, q] using hi')
    · have hj : (ij.2.1 + 1) * L ≤ q * L :=
        Nat.mul_le_mul_right L (Nat.succ_le_of_lt ij.2.2)
      have hj' : ij.2.1 * L + L ≤ q * L := by simpa [Nat.succ_mul] using hj
      have hy := xy.2.2
      have hlt := Nat.add_lt_add_left hy (ij.2.1 * L)
      exact lt_of_lt_of_le hlt (by simpa [k, q] using hj')
    · apply congrArg (squareTorusFinGridEquiv n)
      apply Prod.ext <;> apply Fin.ext <;> simp [squareTorusGridCell]
  · intro hz
    rcases Finset.mem_image.mp hz with ⟨xy, _, hxy⟩
    let a := xy.1.1
    let b := xy.2.1
    have ha : a < k := xy.1.2
    have hb : b < k := xy.2.2
    have hia : a / L < q := by
      apply (Nat.div_lt_iff_lt_mul hL).2
      simpa [k, q] using ha
    have hib : b / L < q := by
      apply (Nat.div_lt_iff_lt_mul hL).2
      simpa [k, q] using hb
    let i : Fin q := ⟨a / L, hia⟩
    let j : Fin q := ⟨b / L, hib⟩
    let x : Fin L := ⟨a % L, Nat.mod_lt _ hL⟩
    let y : Fin L := ⟨b % L, Nat.mod_lt _ hL⟩
    have hdecompA : i.1 * L + x.1 = a := by
      dsimp [i, x, a]
      simpa [Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div xy.1.1 L
    have hdecompB : j.1 * L + y.1 = b := by
      dsimp [j, y, b]
      simpa [Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div xy.2.1 L
    have htarget : squareTorusFinGridEquiv n
        (squareTorusGridCell n L hL i j x y) =
          squareTorusFinGridEquiv n (Fin.castLE hk xy.1, Fin.castLE hk xy.2) := by
      apply congrArg (squareTorusFinGridEquiv n)
      apply Prod.ext <;> apply Fin.ext <;>
        simp [squareTorusGridCell, hdecompA, hdecompB, a, b]
    rw [← hxy, ← htarget]
    apply Finset.mem_biUnion.mpr
    refine ⟨(i, j), Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩

/-- Full blocks and the remainder cover every black quotient vertex. -/
theorem squareTorusGrid_cover (n L : ℕ) (hL : 0 < L) :
    squareTorusGridBlockUnion n L hL ∪ squareTorusGridRemainder n L hL = Finset.univ := by
  simp [squareTorusGridRemainder]

/-- The omitted boundary strips contain at most `2 (n+3) L` black vertices. -/
theorem squareTorusGridRemainder_card_le (n L : ℕ) (hL : 0 < L) :
    (squareTorusGridRemainder n L hL).card ≤ 2 * (n + 3) * L := by
  classical
  let m := n + 3
  let k := m / L * L
  have hk : k ≤ m := by dsimp [k, m]; exact Nat.div_mul_le_self _ _
  have hcover := squareTorusGridUnion_eq_interior n L hL
  have hcardInterior : (squareTorusGridInterior n L hL).card = k ^ 2 := by
    simpa [k, m] using squareTorusGridInterior_card n L hL
  have hcardR : (squareTorusGridRemainder n L hL).card = m ^ 2 - k ^ 2 := by
    rw [squareTorusGridRemainder, hcover, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      hcardInterior]
    simp [m, squareTorusCoordinate_card, pow_two]
  have hmod : m - k < L := by
    have hm := Nat.mod_lt m hL
    have heq : m % L + k = m := by
      dsimp [k]
      simpa [Nat.mul_comm] using Nat.mod_add_div m L
    omega
  have hbound : (m : ℝ) ^ 2 - (k : ℝ) ^ 2 ≤ 2 * (m : ℝ) * L := by
    have hdiff : (m : ℝ) - k ≤ L := by exact_mod_cast hmod.le
    have hkR : (k : ℝ) ≤ m := by exact_mod_cast hk
    have hsum : (m : ℝ) + k ≤ 2 * m := by nlinarith
    have hdiff_nonneg : 0 ≤ (m : ℝ) - k := by
      rw [show (m : ℝ) - k = ((m - k : ℕ) : ℝ) by exact (Nat.cast_sub hk).symm]
      positivity
    have hsum_nonneg : 0 ≤ (m : ℝ) + k := by positivity
    have hprod₁ := mul_le_mul_of_nonneg_right hdiff hsum_nonneg
    have hprod₂ := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (L : ℝ) by positivity)
    have hfactor : (m : ℝ) ^ 2 - (k : ℝ) ^ 2 = ((m : ℝ) - k) * ((m : ℝ) + k) := by ring
    nlinarith [hfactor]
  have hkpow : k ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hk 2
  have hboundNatReal : ((m ^ 2 - k ^ 2 : ℕ) : ℝ) ≤ ((2 * m * L : ℕ) : ℝ) := by
    calc
      ((m ^ 2 - k ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 - (k : ℝ) ^ 2 := by
        rw [Nat.cast_sub hkpow]
        simp
      _ ≤ 2 * (m : ℝ) * L := hbound
      _ = ((2 * m * L : ℕ) : ℝ) := by simp [Nat.cast_mul, mul_assoc]
  have hnat : m ^ 2 - k ^ 2 ≤ 2 * m * L := by exact_mod_cast hboundNatReal
  rw [hcardR]
  simpa [m] using hnat

end TiltedIsing.Impl.Dimers

end
