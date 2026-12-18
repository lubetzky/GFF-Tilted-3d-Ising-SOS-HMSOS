-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.IntegerIntegral
public import TiltedIsing.External.Defs.MatchingEastStep
public import TiltedIsing.External.Defs.MatchingHeight
public import TiltedIsing.External.Defs.MatchingNorthStep

public import TiltedIsing.Impl.Lozenge.TorusMatching

/-!
# The closed height cochain of a periodic matching

The local cochain at §3.3.5 [`sec:interface-perturbations`], is integrated on
the integer plane. Translation invariance gives the matching period
homomorphism; `TorusSurface` identifies it with the actual stepped surface.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

/-- Either endpoint selects orientation `i` exactly when the other endpoint does. -/
theorem PeriodicHoneycombMatching.choice_neighbor_iff {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (v : HexVertex) (i : Fin 3) :
    M.val (lozengeNeighbor v i) = i ↔ M.val v = i := by
  constructor
  · intro h
    have h' := M.property.2 (lozengeNeighbor v i)
    rw [h] at h'
    have hi := lozengeNeighbor_involutive i v
    change lozengeNeighbor (lozengeNeighbor v i) i = v at hi
    rw [hi] at h'
    exact h'
  · intro h
    have h' := M.property.2 v
    simpa [h] using h'

/-- The matching height cochain has zero curl around each coordinate square.
This is proved from the perfect matching condition, without a surface hypothesis. -/
theorem matchingHeight_curl {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L)
    (p : HexCoord) :
    matchingEastStep M p + matchingNorthStep M (p+(1,0)) =
      matchingNorthStep M p + matchingEastStep M (p+(0,1)) := by
  have hN : M.val (whiteVertex (p+(1,0))) = 1 ↔ M.val (blackVertex p) = 1 := by
    simpa [lozengeNeighbor, honeycombNeighborCoord, blackVertex, whiteVertex] using
      M.choice_neighbor_iff (blackVertex p) 1
  have hE : M.val (blackVertex (p+(0,1))) = 0 ↔ M.val (whiteVertex p) = 0 := by
    simpa [lozengeNeighbor, honeycombWhiteNeighborCoord, blackVertex, whiteVertex] using
      M.choice_neighbor_iff (whiteVertex p) 0
  have h₂ : M.val (whiteVertex p) = 2 ↔ M.val (blackVertex p) = 2 := by
    simpa [lozengeNeighbor, honeycombNeighborCoord, blackVertex, whiteVertex] using
      M.choice_neighbor_iff (blackVertex p) 2
  simp only [matchingEastStep, matchingNorthStep, hN, hE]
  split_ifs <;> omega

/-- The plane matching orientation is invariant under every period translation. -/
theorem PeriodicHoneycombMatching.choice_translate {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (t : HexCoord) (ht : t ∈ L) (v : HexVertex) :
    M.val (translateHex t v) = M.val v := by
  apply M.property.1
  apply (quotientHex_eq_iff L _ _).mpr
  exact ⟨by simpa [translateHex] using ht, rfl⟩

/-- Plane neighbor maps commute with translation on the carrier. -/
theorem lozengeNeighbor_translate (t : HexCoord) (v : HexVertex) (i : Fin 3) :
    lozengeNeighbor (translateHex t v) i = translateHex t (lozengeNeighbor v i) := by
  rcases v with ⟨⟨x,y⟩, b⟩
  rcases t with ⟨a,c⟩
  cases b <;> fin_cases i <;>
    ext <;> simp [lozengeNeighbor, translateHex, honeycombNeighborCoord,
      honeycombWhiteNeighborCoord, blackVertex, whiteVertex] <;> ring

/-- The actual plane mate map is ΥΓ-periodic, rather than only its edge labels. -/
theorem PeriodicHoneycombMatching.mate_translate {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (t : HexCoord) (ht : t ∈ L) (v : HexVertex) :
    M.mate (translateHex t v) = translateHex t (M.mate v) := by
  change lozengeNeighbor (translateHex t v) (M.val (translateHex t v)) =
    translateHex t (lozengeNeighbor v (M.val v))
  rw [M.choice_translate t ht v, lozengeNeighbor_translate]

@[simp] theorem integerIntegral_zero (f : ℤ → ℤ) : integerIntegral f 0 = 0 :=
  Int.inductionOn'_self

/-- The discrete fundamental theorem, including negative endpoints. -/
theorem integerIntegral_step (f : ℤ → ℤ) (z : ℤ) :
    integerIntegral f (z+1) = integerIntegral f z + f z := by
  by_cases hz : 0 ≤ z
  · exact Int.inductionOn'_add_one hz
  · have h := Int.inductionOn'_sub_one (zero := (0 : ℤ))
      (succ := fun k _ v => v + f k) (pred := fun k _ v => v - f (k-1))
      (show z+1 ≤ 0 by omega)
    change integerIntegral f (z+1-1) = integerIntegral f (z+1) - f (z+1-1) at h
    simp only [add_sub_cancel_right] at h
    omega

/-- A function on the integer line with zero increments is constant. -/
theorem int_eq_zero_of_step (f : ℤ → ℤ) (h0 : f 0 = 0)
    (hs : ∀ z, f (z+1) = f z) (z : ℤ) : f z = 0 := by
  induction z using Int.induction_on with
  | zero => exact h0
  | succ k ih => simpa only [hs] using ih
  | pred k ih => have h := hs (-(k : ℤ)-1); simp only [sub_add_cancel] at h; omega

@[simp] theorem matchingHeight_zero {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) : matchingHeight M 0 = 0 := by
  simp [matchingHeight]

/-- Horizontal height increments are the matching cochain. -/
theorem matchingHeight_east {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L)
    (p : HexCoord) :
    matchingHeight M (p+(1,0)) = matchingHeight M p + matchingEastStep M p := by
  rcases p with ⟨x,y⟩
  simp only [matchingHeight, Prod.fst_add, Prod.snd_add, add_zero, integerIntegral_step]
  omega

/-- Vertical height increments are the matching cochain. -/
theorem matchingHeight_north {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L)
    (p : HexCoord) :
    matchingHeight M (p+(0,1)) = matchingHeight M p + matchingNorthStep M p := by
  rcases p with ⟨a,b⟩
  let p : HexCoord := (a,b)
  let f : ℤ → ℤ := fun x => matchingHeight M (x,p.2+1) - matchingHeight M (x,p.2) -
    matchingNorthStep M (x,p.2)
  have h0 : f 0 = 0 := by
    simp [f, matchingHeight, integerIntegral_step]
  have hs : ∀ x, f (x+1) = f x := by
    intro x
    have h₁ := matchingHeight_east M (x,p.2+1)
    have h₂ := matchingHeight_east M (x,p.2)
    have hc := matchingHeight_curl M (x,p.2)
    simp only [Prod.mk_add_mk, add_zero, zero_add] at h₁ h₂ hc
    dsimp [f]
    omega
  have h := int_eq_zero_of_step f h0 hs p.1
  change matchingHeight M (p.1,p.2+1) - matchingHeight M (p.1,p.2) -
    matchingNorthStep M (p.1,p.2) = 0 at h
  simpa only [p, Prod.mk_add_mk, add_zero] using (show
    matchingHeight M (p.1,p.2+1) = matchingHeight M (p.1,p.2) +
      matchingNorthStep M (p.1,p.2) by omega)

/-- Height functions with the same two increments differ by a constant. -/
theorem matchingHeight_unique {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L)
    (f : HexCoord → ℤ)
    (he : ∀ p, f (p+(1,0)) = f p + matchingEastStep M p)
    (hn : ∀ p, f (p+(0,1)) = f p + matchingNorthStep M p) (p : HexCoord) :
    f p = matchingHeight M p + f 0 := by
  let d := fun p => f p - matchingHeight M p - f 0
  have de : ∀ p, d (p+(1,0)) = d p := by
    intro p; dsimp [d]; rw [he, matchingHeight_east]; ring
  have dn : ∀ p, d (p+(0,1)) = d p := by
    intro p; dsimp [d]; rw [hn, matchingHeight_north]; ring
  have haxis : ∀ y, d (0,y) = 0 := by
    apply int_eq_zero_of_step
    · change f 0 - matchingHeight M 0 - f 0 = 0
      simp
    · intro y; exact dn (0,y)
  have hall : d p = 0 := by
    apply int_eq_zero_of_step (fun x => d (x,p.2)) (haxis p.2)
    intro x; simpa using de (x,p.2)
  dsimp [d] at hall
  omega

/-- Periodic increments integrate to constant period offsets. -/
theorem matchingHeight_translate {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L)
    (t : HexCoord) (ht : t ∈ L) (p : HexCoord) :
    matchingHeight M (p+t) = matchingHeight M p + matchingHeight M t := by
  have he : ∀ p, matchingEastStep M (p+t) = matchingEastStep M p := by
    intro p
    have h := M.choice_translate t ht (blackVertex p)
    have h' : M.val (blackVertex (p+t)) = M.val (blackVertex p) := by
      simpa [translateHex, blackVertex] using h
    simp only [matchingEastStep, h']
  have hn : ∀ p, matchingNorthStep M (p+t) = matchingNorthStep M p := by
    intro p
    have h := M.choice_translate t ht (whiteVertex p)
    have h' : M.val (whiteVertex (p+t)) = M.val (whiteVertex p) := by
      simpa [translateHex, whiteVertex] using h
    simp only [matchingNorthStep, h']
  simpa only [zero_add] using matchingHeight_unique M (fun p => matchingHeight M (p+t))
    (fun p => by rw [add_right_comm p (1,0) t, matchingHeight_east, he])
    (fun p => by rw [add_right_comm p (0,1) t, matchingHeight_north, hn]) p

/-- The matching-dependent period homomorphism of §3.3.5 [`sec:interface-perturbations`].
The third coordinate is the integrated diagonal height offset. -/
def matchingPeriodHom {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L) :
    L →+ (ℤ × ℤ × ℤ) where
  toFun t := (t.val.1 + matchingHeight M t, t.val.2 + matchingHeight M t, matchingHeight M t)
  map_zero' := by simp
  map_add' t u := by
    have h := matchingHeight_translate M u u.property t
    change matchingHeight M (t.val+u.val) = _ at h
    ext <;> dsimp <;> rw [h] <;> ring

/-- The period homomorphism is a right inverse of the diagonal projection. -/
theorem matchingPeriodHom_projection {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (t : L) :
    diagonalProjection (matchingPeriodHom M t) = t.val := by
  change (t.val.1 + matchingHeight M t - matchingHeight M t,
    t.val.2 + matchingHeight M t - matchingHeight M t) = t.val
  simp

/-- The lattice `Γ_M = g_M(Λ)` from §3.3.7 [`sec:interface-perturbed-positive-completion`]. -/
def matchingPeriodLattice {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L) :
    AddSubgroup (ℤ × ℤ × ℤ) := (matchingPeriodHom M).range

end TiltedIsing.Impl.Lozenge

end
