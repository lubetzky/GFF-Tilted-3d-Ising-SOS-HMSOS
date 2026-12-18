-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusSectors

/-!
# Periodic height offsets and finite-quotient flux

The affine correction makes the integrated height descend to the finite
quotient, allowing flux to be summed without choosing a cut surface.
Source: the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open TiltedIsing.Impl.Tetris

/-- The height component of the matching period map, parameterized by the
two physical diagonal generators. -/
def matchingPeriodHeight (n Θ₁ Θ₂ : ℕ+)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂)) : HexCoord →+ ℤ where
  toFun p := matchingHeight M (diagonalPeriods n Θ₁ Θ₂ p)
  map_zero' := by simp
  map_add' p q := by
    rw [map_add]
    exact matchingHeight_translate M _ ⟨q,rfl⟩ _

/-- Offsets at the basis periods determine every other offset. -/
theorem matchingPeriodHeight_apply (n Θ₁ Θ₂ : ℕ+)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂)) (p : HexCoord) :
    matchingPeriodHeight n Θ₁ Θ₂ M p =
      p.1*matchingPeriodHeight n Θ₁ Θ₂ M (1,0)+
        p.2*matchingPeriodHeight n Θ₁ Θ₂ M (0,1) := by
  have hp : p = p.1 • (1,0) + p.2 • (0,1) := by ext <;> simp
  conv_lhs => rw [hp]
  simp only [map_add,map_zsmul,smul_eq_mul]

/-- Numerator of the affine east slope of the integrated matching height.
Its negative is the oriented normal-1 period minor. -/
def matchingEastFlux (n Θ₁ Θ₂ : ℕ+)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂)) : ℤ :=
  ((n : ℕ)+(Θ₂ : ℕ))*matchingPeriodHeight n Θ₁ Θ₂ M (1,0)-
    (Θ₁ : ℕ)*matchingPeriodHeight n Θ₁ Θ₂ M (0,1)

/-- Numerator of the affine north slope; its negative is the normal-2 minor. -/
def matchingNorthFlux (n Θ₁ Θ₂ : ℕ+)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂)) : ℤ :=
  ((n : ℕ)+(Θ₁ : ℕ))*matchingPeriodHeight n Θ₁ Θ₂ M (0,1)-
    (Θ₂ : ℕ)*matchingPeriodHeight n Θ₁ Θ₂ M (1,0)

/-- An integer affine correction of the matching height, periodic on the
whole plane. Multiplication by `N₀` avoids rational-valued heights. -/
def correctedMatchingHeight (n Θ₁ Θ₂ : ℕ+)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂)) (p : HexCoord) : ℤ :=
  (torusArea n Θ₁ Θ₂ : ℤ)*matchingHeight M p-
    matchingEastFlux n Θ₁ Θ₂ M*p.1-matchingNorthFlux n Θ₁ Θ₂ M*p.2

/-- The affine correction has no monodromy. -/
theorem correctedMatchingHeight_periodic (n Θ₁ Θ₂ : ℕ+)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (t : diagonalLattice n Θ₁ Θ₂) (p : HexCoord) :
    correctedMatchingHeight n Θ₁ Θ₂ M (p+t.val) = correctedMatchingHeight n Θ₁ Θ₂ M p := by
  obtain ⟨q,hq⟩ := t.property
  have hh := matchingHeight_translate M t.val t.property p
  have hperiod := matchingPeriodHeight_apply n Θ₁ Θ₂ M q
  change matchingHeight M (diagonalPeriods n Θ₁ Θ₂ q) = _ at hperiod
  unfold correctedMatchingHeight
  rw [hh,← hq,hperiod]
  simp only [matchingEastFlux,matchingNorthFlux,diagonalPeriods_apply,torusArea,
    Nat.cast_mul,Nat.cast_add,Prod.fst_add,Prod.snd_add]
  ring

/-- A representative of a diagonal coordinate class, used only to implement
descent of the already periodic affine correction. -/
noncomputable def torusCoordinateRepresentative {n Θ₁ Θ₂ : ℕ+}
    (q : DiagonalTorus n Θ₁ Θ₂) : HexCoord := (QuotientAddGroup.mk_surjective q).choose

theorem torusCoordinateRepresentative_spec {n Θ₁ Θ₂ : ℕ+}
    (q : DiagonalTorus n Θ₁ Θ₂) :
    (QuotientAddGroup.mk (torusCoordinateRepresentative q) : DiagonalTorus n Θ₁ Θ₂) = q :=
  (QuotientAddGroup.mk_surjective q).choose_spec

/-- The corrected matching height as an integer function on the actual finite
diagonal quotient. -/
noncomputable def torusCorrectedHeight (n Θ₁ Θ₂ : ℕ+)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (q : DiagonalTorus n Θ₁ Θ₂) : ℤ :=
  correctedMatchingHeight n Θ₁ Θ₂ M (torusCoordinateRepresentative q)

theorem torusCorrectedHeight_mk (n Θ₁ Θ₂ : ℕ+)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂)) (p : HexCoord) :
    torusCorrectedHeight n Θ₁ Θ₂ M (QuotientAddGroup.mk p) =
      correctedMatchingHeight n Θ₁ Θ₂ M p := by
  let q : DiagonalTorus n Θ₁ Θ₂ := QuotientAddGroup.mk p
  have hmem : torusCoordinateRepresentative q-p ∈ diagonalLattice n Θ₁ Θ₂ :=
    QuotientAddGroup.eq_iff_sub_mem.mp (torusCoordinateRepresentative_spec q)
  have h := correctedMatchingHeight_periodic n Θ₁ Θ₂ M ⟨_,hmem⟩ p
  change correctedMatchingHeight n Θ₁ Θ₂ M (torusCoordinateRepresentative q) = _
  simpa only [add_sub_cancel] using h

/-- Discrete east increment of the corrected height. -/
theorem correctedMatchingHeight_east (n Θ₁ Θ₂ : ℕ+)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂)) (p : HexCoord) :
    correctedMatchingHeight n Θ₁ Θ₂ M (p+(1,0)) - correctedMatchingHeight n Θ₁ Θ₂ M p =
      (torusArea n Θ₁ Θ₂ : ℤ)*matchingEastStep M p-matchingEastFlux n Θ₁ Θ₂ M := by
  simp only [correctedMatchingHeight,matchingHeight_east,Prod.fst_add,Prod.snd_add]
  ring

/-- Discrete north increment, indexed at the same black triangle as the east
increment so that the normal-2 faces are counted without a second carrier. -/
theorem correctedMatchingHeight_north (n Θ₁ Θ₂ : ℕ+)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂)) (p : HexCoord) :
    correctedMatchingHeight n Θ₁ Θ₂ M (p+(1,0)+(0,1)) -
        correctedMatchingHeight n Θ₁ Θ₂ M (p+(1,0)) =
      (torusArea n Θ₁ Θ₂ : ℤ)*(if M.val (blackVertex p) = 1 then -1 else 0)-
        matchingNorthFlux n Θ₁ Θ₂ M := by
  have hn : M.val (whiteVertex (p+(1,0))) = 1 ↔ M.val (blackVertex p) = 1 := by
    simpa [lozengeNeighbor,honeycombNeighborCoord,blackVertex,whiteVertex] using
      M.choice_neighbor_iff (blackVertex p) 1
  simp only [correctedMatchingHeight,matchingHeight_north,matchingNorthStep,hn,
    Prod.fst_add,Prod.snd_add]
  ring

private theorem count_from_periodic_difference {Q : Type*} [AddCommGroup Q] [Finite Q]
    (F : Q → ℤ) (label : Q → Fin 3) (i : Fin 3) (c d : Q) (N a : ℤ)
    (hlocal : ∀ q, F (q+c)-F (q+d) = N*(if label q = i then -1 else 0)-a) :
    N*(Nat.card {q // label q = i} : ℤ) = -(Nat.card Q : ℤ)*a := by
  classical
  letI := Fintype.ofFinite Q
  have hs (t : Q) : (∑ q : Q, F (q+t)) = ∑ q : Q, F q :=
    Equiv.sum_comp (Equiv.addRight t) F
  have hind : (∑ q : Q, if label q = i then (-1 : ℤ) else 0) =
      -(Nat.card {q // label q = i} : ℤ) := by
    simp [Finset.sum_ite,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hsum := congrArg (fun f : Q → ℤ => ∑ q : Q, f q) (funext hlocal)
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hsum
  rw [hs c,hs d,sub_self,hind] at hsum
  simp only [Finset.card_univ,← Nat.card_eq_fintype_card] at hsum
  linear_combination hsum

/-- The normal-1 count is the negative east height flux, obtained by summing
the periodic corrected height rather than cutting the surface open. -/
theorem lozengeCount_eq_neg_eastFlux (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    (lozengeCount n Θ₁ Θ₂ M 0 : ℤ) =
      -matchingEastFlux n Θ₁ Θ₂
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) := by
  let m := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  have hlocal (q : DiagonalTorus n Θ₁ Θ₂) :
      torusCorrectedHeight n Θ₁ Θ₂ m (q+QuotientAddGroup.mk (1,0))-
        torusCorrectedHeight n Θ₁ Θ₂ m (q+0) =
      (torusArea n Θ₁ Θ₂ : ℤ)*(if M.orientation (q,true) = 0 then -1 else 0)-
        matchingEastFlux n Θ₁ Θ₂ m := by
    obtain ⟨p,rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [add_zero,← QuotientAddGroup.mk_add,torusCorrectedHeight_mk,torusCorrectedHeight_mk]
    exact correctedMatchingHeight_east n Θ₁ Θ₂ m p
  have h := count_from_periodic_difference (torusCorrectedHeight n Θ₁ Θ₂ m)
    (fun q => M.orientation (q,true)) 0 (QuotientAddGroup.mk (1,0)) 0 _ _ hlocal
  change (torusArea n Θ₁ Θ₂ : ℤ)*(lozengeCount n Θ₁ Θ₂ M 0 : ℤ) = _ at h
  rw [diagonalTorus_card] at h
  apply mul_left_cancel₀ (show (torusArea n Θ₁ Θ₂ : ℤ) ≠ 0 from by
    have hnp := n.pos
    unfold torusArea
    positivity)
  calc
    _ = -(torusArea n Θ₁ Θ₂ : ℤ)*matchingEastFlux n Θ₁ Θ₂ m := h
    _ = _ := by ring

/-- The normal-2 count is the negative north height flux. -/
theorem lozengeCount_eq_neg_northFlux (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    (lozengeCount n Θ₁ Θ₂ M 1 : ℤ) =
      -matchingNorthFlux n Θ₁ Θ₂
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) := by
  let m := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  have hlocal (q : DiagonalTorus n Θ₁ Θ₂) :
      torusCorrectedHeight n Θ₁ Θ₂ m
          (q+(QuotientAddGroup.mk (1,0)+QuotientAddGroup.mk (0,1)))-
        torusCorrectedHeight n Θ₁ Θ₂ m (q+QuotientAddGroup.mk (1,0)) =
      (torusArea n Θ₁ Θ₂ : ℤ)*(if M.orientation (q,true) = 1 then -1 else 0)-
        matchingNorthFlux n Θ₁ Θ₂ m := by
    obtain ⟨p,rfl⟩ := QuotientAddGroup.mk_surjective q
    simp only [← add_assoc,← QuotientAddGroup.mk_add,torusCorrectedHeight_mk]
    exact correctedMatchingHeight_north n Θ₁ Θ₂ m p
  have h := count_from_periodic_difference (torusCorrectedHeight n Θ₁ Θ₂ m)
    (fun q => M.orientation (q,true)) 1
    (QuotientAddGroup.mk (1,0)+QuotientAddGroup.mk (0,1)) (QuotientAddGroup.mk (1,0)) _ _ hlocal
  change (torusArea n Θ₁ Θ₂ : ℤ)*(lozengeCount n Θ₁ Θ₂ M 1 : ℤ) = _ at h
  rw [diagonalTorus_card] at h
  apply mul_left_cancel₀ (show (torusArea n Θ₁ Θ₂ : ℤ) ≠ 0 from by
    have hnp := n.pos
    unfold torusArea
    positivity)
  calc
    _ = -(torusArea n Θ₁ Θ₂ : ℤ)*matchingNorthFlux n Θ₁ Θ₂ m := h
    _ = _ := by ring

/-- The two projected matching periods, parameterized by the same oriented
basis as the physical diagonal lattice. -/
def matchingSectorPeriods (n Θ₁ Θ₂ : ℕ+)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂)) (i : Fin 3) :
    HexCoord →+ HexCoord :=
  (sectorProjection i).comp ((matchingPeriodHom M).comp (diagonalPeriods n Θ₁ Θ₂).rangeRestrict)

/-- The `i`th oriented minor of the two lifted periods, equivalently the
`i`th component of their cross product (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
def matchingPeriodMinor (n Θ₁ Θ₂ : ℕ+)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂)) (i : Fin 3) : ℤ :=
  (matchingSectorPeriods n Θ₁ Θ₂ M i (1,0)).1*
      (matchingSectorPeriods n Θ₁ Θ₂ M i (0,1)).2-
    (matchingSectorPeriods n Θ₁ Θ₂ M i (1,0)).2*
      (matchingSectorPeriods n Θ₁ Θ₂ M i (0,1)).1

private theorem matchingPeriodMinor_zero (n Θ₁ Θ₂ : ℕ+)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂)) :
    matchingPeriodMinor n Θ₁ Θ₂ M 0 = -matchingEastFlux n Θ₁ Θ₂ M := by
  simp [matchingPeriodMinor,matchingSectorPeriods,sectorProjection,matchingPeriodHom,
    matchingEastFlux,matchingPeriodHeight,diagonalPeriods_apply]
  ring

private theorem matchingPeriodMinor_one (n Θ₁ Θ₂ : ℕ+)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂)) :
    matchingPeriodMinor n Θ₁ Θ₂ M 1 = -matchingNorthFlux n Θ₁ Θ₂ M := by
  simp [matchingPeriodMinor,matchingSectorPeriods,sectorProjection,matchingPeriodHom,
    matchingNorthFlux,matchingPeriodHeight,diagonalPeriods_apply]
  ring

private theorem matchingPeriodMinor_two (n Θ₁ Θ₂ : ℕ+)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂)) :
    matchingPeriodMinor n Θ₁ Θ₂ M 2 =
      (torusArea n Θ₁ Θ₂ : ℤ)+matchingEastFlux n Θ₁ Θ₂ M+matchingNorthFlux n Θ₁ Θ₂ M := by
  simp [matchingPeriodMinor,matchingSectorPeriods,sectorProjection,matchingPeriodHom,
    matchingEastFlux,matchingNorthFlux,matchingPeriodHeight,diagonalPeriods_apply,torusArea]
  ring

/-- The oriented area cross product is the vector of actual quotient face
counts, proved by finite-quotient summation of the integrated height. -/
theorem matchingPeriodMinor_eq_lozengeCount (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (i : Fin 3) :
    matchingPeriodMinor n Θ₁ Θ₂
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) i =
      (lozengeCount n Θ₁ Θ₂ M i : ℤ) := by
  let m := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  change matchingPeriodMinor n Θ₁ Θ₂ m i = _
  fin_cases i
  · change matchingPeriodMinor n Θ₁ Θ₂ m 0 = (lozengeCount n Θ₁ Θ₂ M 0 : ℤ)
    rw [matchingPeriodMinor_zero,lozengeCount_eq_neg_eastFlux]
  · change matchingPeriodMinor n Θ₁ Θ₂ m 1 = (lozengeCount n Θ₁ Θ₂ M 1 : ℤ)
    rw [matchingPeriodMinor_one,lozengeCount_eq_neg_northFlux]
  · change matchingPeriodMinor n Θ₁ Θ₂ m 2 = (lozengeCount n Θ₁ Θ₂ M 2 : ℤ)
    rw [matchingPeriodMinor_two]
    have hcount := lozengeCount_sum n Θ₁ Θ₂ M
    simp only [Fin.sum_univ_succ,Fin.isValue,Fin.val_zero,Fin.val_succ,
      Fin.mk_one,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,Fin.sum_univ_zero,add_zero] at hcount
    have hz : (lozengeCount n Θ₁ Θ₂ M 0 : ℤ)+(lozengeCount n Θ₁ Θ₂ M 1 : ℤ)+
        (lozengeCount n Θ₁ Θ₂ M 2 : ℤ) = (torusArea n Θ₁ Θ₂ : ℤ) := by
      exact_mod_cast (show lozengeCount n Θ₁ Θ₂ M 0+lozengeCount n Θ₁ Θ₂ M 1+
        lozengeCount n Θ₁ Θ₂ M 2 = torusArea n Θ₁ Θ₂ from by omega)
    rw [lozengeCount_eq_neg_eastFlux,lozengeCount_eq_neg_northFlux] at hz
    simp only [m]
    omega

/-- The third face count expressed in the same height flux coordinates. -/
theorem lozengeCount_two_eq_flux (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    (lozengeCount n Θ₁ Θ₂ M 2 : ℤ) =
      (torusArea n Θ₁ Θ₂ : ℤ)+
        matchingEastFlux n Θ₁ Θ₂ (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))+
        matchingNorthFlux n Θ₁ Θ₂ (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) := by
  rw [← matchingPeriodMinor_eq_lozengeCount n Θ₁ Θ₂ M 2,matchingPeriodMinor_two]

end TiltedIsing.Impl.Lozenge

end
