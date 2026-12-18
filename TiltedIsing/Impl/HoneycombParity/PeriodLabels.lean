-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.Impl.HoneycombParity.Drops
public import TiltedIsing.Impl.HoneycombParity.LatticeBasis

/-!
# Period labels and the degenerate case (honeycomb-parity input)

The label `(s, H)` of a period vector `t = j u + m (k, k)` is `(j d, j H(u) - m r)` with
`r = diagDrop M k`. If `r = 0` there is no moved coordinate and the height vanishes.
-/

@[expose] public section

namespace TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Lozenge

/-- The height is additive on the period lattice. -/
def heightHom {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L) : L →+ ℤ where
  toFun t := matchingHeight M t.1
  map_zero' := matchingHeight_zero M
  map_add' t t' := by
    have h := matchingHeight_translate M t'.1 t'.2 t.1
    simpa using h

/-- The label `(s(t), H(t))` of the period vector `t = j u + m (k, k)`. -/
theorem period_label_eq {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L) {k d : ℕ}
    {u : HexCoord} (hu : u ∈ L) (hkL : (((k : ℤ), (k : ℤ)) : HexCoord) ∈ L)
    (hud : skew u = d) {t : HexCoord} (ht : t ∈ L) {j m : ℤ}
    (hjm : t = j • u + m • (((k : ℤ), (k : ℤ)) : HexCoord)) :
    skew t = j * d ∧ matchingHeight M t = j * matchingHeight M u - m * diagDrop M k := by
  constructor
  · rw [hjm, map_add, map_zsmul, map_zsmul, hud]
    simp [skew_apply]
  · have h : (⟨t, ht⟩ : L) = j • (⟨u, hu⟩ : L) + m • (⟨_, hkL⟩ : L) :=
      Subtype.ext (by simpa using hjm)
    have h2 := congrArg (heightHom M) h
    rw [map_add, map_zsmul, map_zsmul] at h2
    change matchingHeight M t = j • matchingHeight M u + m • matchingHeight M _ at h2
    rw [h2, diagDrop]
    simp only [smul_eq_mul]; ring

/-- Heights decrease along the line `s = c`. -/
theorem antitone_height_linePt {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L)
    (c : ℤ) : Antitone fun j : ℤ => matchingHeight M (linePt c j) := by
  refine antitone_int_of_succ_le fun j => ?_
  rw [linePt_succ, matchingHeight_diag_step]
  split_ifs <;> omega

/-- The period `(k, k)` never raises the height. -/
theorem diagDrop_nonneg {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L) (k : ℕ) :
    0 ≤ diagDrop M k := by
  have h := antitone_height_linePt M 0 (Int.natCast_nonneg k)
  have h0 : matchingHeight M (linePt 0 0) = 0 := by
    have : linePt 0 0 = 0 := by ext <;> simp [linePt]
    rw [this, matchingHeight_zero]
  have hk : linePt 0 (k : ℤ) = ((k : ℤ), (k : ℤ)) := by ext <;> simp [linePt]
  simp only [hk, h0] at h
  unfold diagDrop
  omega

/-- If the period `(k, k)` does not lower the height, no coordinate is moved. -/
theorem not_isMoved_of_diagDrop_eq_zero {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) {k : ℕ} (hk : 0 < k)
    (hkL : (((k : ℤ), (k : ℤ)) : HexCoord) ∈ L) (h0 : diagDrop M k = 0) (p : HexCoord) :
    ¬ IsMoved M p := by
  intro hp
  have hpt : linePt (skew p) p.2 = p := by ext <;> simp [linePt]
  have hper := matchingHeight_linePt_add M hkL (skew p) p.2
  have hstep := matchingHeight_diag_step M (linePt (skew p) p.2)
  rw [← linePt_succ, hpt] at hstep
  simp only [hp, ↓reduceIte] at hstep
  have hanti : matchingHeight M (linePt (skew p) (p.2 + k)) ≤
      matchingHeight M (linePt (skew p) (p.2 + 1)) :=
    antitone_height_linePt M (skew p) (by omega)
  rw [hper, h0, hpt] at hanti
  omega

/-- If no coordinate is moved, the height vanishes identically. -/
theorem matchingHeight_eq_zero_of_not_isMoved {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (h : ∀ p, ¬ IsMoved M p) (p : HexCoord) :
    matchingHeight M p = 0 := by
  have hb : ∀ p, M.val (blackVertex p) = 2 := fun p => by
    have := h p; unfold IsMoved blackType at this; simpa using this
  have hw : ∀ p, M.val (whiteVertex p) = 2 := fun p => by
    have h2 := (M.choice_neighbor_iff (blackVertex p) 2).mpr (hb p)
    simpa [lozengeNeighbor, honeycombNeighborCoord, blackVertex, whiteVertex] using h2
  have := matchingHeight_unique M (fun _ => 0)
    (fun q => by simp [matchingEastStep, hb q])
    (fun q => by simp [matchingNorthStep, hw q]) p
  simpa using this.symm

end TiltedIsing.Impl.HoneycombParity

end
