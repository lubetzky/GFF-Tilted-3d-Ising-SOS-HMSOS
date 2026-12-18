-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import TiltedIsing.Impl.Lozenge.TorusFlux
public import TiltedIsing.Impl.Dimers.ExternalAdaptersParity

/-!
# Conditional parity algebra on the honeycomb torus

The finite-quotient height telescoping is unconditional. The Kasteleyn
parity-sign rule remains an explicit hypothesis in the following algebra,
as required by proof. Source clauses: the proof of Proposition 4.11 [`prop:exact-sector`]; the proof of Theorem 5.39 [`thm:canonical-local-limit`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open scoped BigOperators
open TiltedIsing.Impl.Dimers

/-- The signed east cochain total on the diagonal quotient. -/
noncomputable def torusEastCochainTotal (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) : ℤ := by
  classical
  letI := Fintype.ofFinite (DiagonalTorus n Θ₁ Θ₂)
  exact ∑ q : DiagonalTorus n Θ₁ Θ₂,
    if M.orientation (q, true) = 0 then -1 else 0

/-- The signed north cochain total on the diagonal quotient. -/
noncomputable def torusNorthCochainTotal (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) : ℤ := by
  classical
  letI := Fintype.ofFinite (DiagonalTorus n Θ₁ Θ₂)
  exact ∑ q : DiagonalTorus n Θ₁ Θ₂,
    if M.orientation (q, true) = 1 then -1 else 0

theorem torusEastCochainTotal_eq_count (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    torusEastCochainTotal n Θ₁ Θ₂ M = -(lozengeCount n Θ₁ Θ₂ M 0 : ℤ) := by
  classical
  letI := Fintype.ofFinite (DiagonalTorus n Θ₁ Θ₂)
  simp [torusEastCochainTotal, lozengeCount, Finset.sum_ite,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem torusNorthCochainTotal_eq_count (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    torusNorthCochainTotal n Θ₁ Θ₂ M = -(lozengeCount n Θ₁ Θ₂ M 1 : ℤ) := by
  classical
  letI := Fintype.ofFinite (DiagonalTorus n Θ₁ Θ₂)
  simp [torusNorthCochainTotal, lozengeCount, Finset.sum_ite,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The black-to-matched-white coordinate map is a bijection on the torus
sites. -/
def torusBlackToWhiteEquiv (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    DiagonalTorus n Θ₁ Θ₂ ≃ DiagonalTorus n Θ₁ Θ₂ where
  toFun q := (M.mate (q, true)).1
  invFun q := (M.mate (q, false)).1
  left_inv q := by
    have hcolor : (M.mate (q, true)).2 = false := by
      rw [M.orientation_spec]
      simp [quotientNeighbor]
    have hmate : M.mate (q, true) = ((M.mate (q, true)).1, false) :=
      Prod.ext rfl hcolor
    have hinv := M.involutive (q, true)
    rw [hmate] at hinv
    exact congrArg Prod.fst hinv
  right_inv q := by
    have hcolor : (M.mate (q, false)).2 = true := by
      rw [M.orientation_spec]
      simp [quotientNeighbor]
    have hmate : M.mate (q, false) = ((M.mate (q, false)).1, true) :=
      Prod.ext rfl hcolor
    have hinv := M.involutive (q, false)
    rw [hmate] at hinv
    exact congrArg Prod.fst hinv

theorem torusBlackToWhiteEquiv_orientation (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (q : DiagonalTorus n Θ₁ Θ₂) :
    M.orientation (q, true) =
      M.orientation (torusBlackToWhiteEquiv n Θ₁ Θ₂ M q, false) := by
  have hcolor : (M.mate (q, true)).2 = false := by
    rw [M.orientation_spec]
    simp [quotientNeighbor]
  have hmate : M.mate (q, true) = (torusBlackToWhiteEquiv n Θ₁ Θ₂ M q, false) := by
    exact Prod.ext rfl hcolor
  rw [← hmate]
  exact (M.orientation_mate_of_injective
    (quotientNeighbor_injective_positive n Θ₁ Θ₂) (q, true)).symm

/-- Quotient sum of the actual east height increments of the lifted matching. -/
noncomputable def torusEastHeightStepTotal (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) : ℤ := by
  classical
  letI := Fintype.ofFinite (DiagonalTorus n Θ₁ Θ₂)
  exact ∑ q : DiagonalTorus n Θ₁ Θ₂,
    matchingEastStep
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
      (torusCoordinateRepresentative q)

/-- Quotient sum of the actual north height increments of the lifted matching. -/
noncomputable def torusNorthHeightStepTotal (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) : ℤ := by
  classical
  letI := Fintype.ofFinite (DiagonalTorus n Θ₁ Θ₂)
  exact ∑ q : DiagonalTorus n Θ₁ Θ₂,
    matchingNorthStep
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
      (torusCoordinateRepresentative q)

theorem torusEastHeightStepTotal_eq_cochainTotal (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    torusEastHeightStepTotal n Θ₁ Θ₂ M = torusEastCochainTotal n Θ₁ Θ₂ M := by
  classical
  letI := Fintype.ofFinite (DiagonalTorus n Θ₁ Θ₂)
  unfold torusEastHeightStepTotal torusEastCochainTotal
  apply Finset.sum_congr rfl
  intro q hq
  have hval :
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)).val
          (blackVertex (torusCoordinateRepresentative q)) = M.orientation (q, true) := by
    change M.orientation
        (quotientHex (diagonalLattice n Θ₁ Θ₂)
          (blackVertex (torusCoordinateRepresentative q))) = _
    apply congrArg M.orientation
    simp [quotientHex, blackVertex, torusCoordinateRepresentative_spec]
  change matchingEastStep
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
      (torusCoordinateRepresentative q) = _
  simp only [matchingEastStep, hval]

theorem torusNorthHeightStepTotal_eq_cochainTotal (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    torusNorthHeightStepTotal n Θ₁ Θ₂ M = torusNorthCochainTotal n Θ₁ Θ₂ M := by
  classical
  letI := Fintype.ofFinite (DiagonalTorus n Θ₁ Θ₂)
  unfold torusNorthHeightStepTotal torusNorthCochainTotal
  calc
    _ = ∑ q : DiagonalTorus n Θ₁ Θ₂,
        if M.orientation (q, false) = 1 then -1 else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      have hval :
          (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)).val
              (whiteVertex (torusCoordinateRepresentative q)) = M.orientation (q, false) := by
        change M.orientation
            (quotientHex (diagonalLattice n Θ₁ Θ₂)
              (whiteVertex (torusCoordinateRepresentative q))) = _
        apply congrArg M.orientation
        simp [quotientHex, whiteVertex, torusCoordinateRepresentative_spec]
      change matchingNorthStep
          (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
          (torusCoordinateRepresentative q) = _
      simp only [matchingNorthStep, hval]
    _ = ∑ q : DiagonalTorus n Θ₁ Θ₂,
        if M.orientation (torusBlackToWhiteEquiv n Θ₁ Θ₂ M q, false) = 1
          then -1 else 0 := by
      exact (Equiv.sum_comp (torusBlackToWhiteEquiv n Θ₁ Θ₂ M) _).symm
    _ = ∑ q : DiagonalTorus n Θ₁ Θ₂,
        if M.orientation (q, true) = 1 then -1 else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [← torusBlackToWhiteEquiv_orientation]

/-- Finite-quotient telescoping for one matching. The two totals are the
quotient sums of its east and north height cochains. -/
theorem matchingHeight_period_telescope (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (t : diagonalLattice n Θ₁ Θ₂) :
    (Nat.card (DiagonalTorus n Θ₁ Θ₂) : ℤ) *
        matchingHeight (M.lift_of_injective
          (quotientNeighbor_injective_positive n Θ₁ Θ₂)) t.val =
      t.val.1 * torusEastCochainTotal n Θ₁ Θ₂ M +
        t.val.2 * torusNorthCochainTotal n Θ₁ Θ₂ M := by
  let m := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  obtain ⟨p, hp⟩ := t.property
  have he := lozengeCount_eq_neg_eastFlux n Θ₁ Θ₂ M
  have hn := lozengeCount_eq_neg_northFlux n Θ₁ Θ₂ M
  have hE : torusEastCochainTotal n Θ₁ Θ₂ M =
      matchingEastFlux n Θ₁ Θ₂ m := by
    rw [torusEastCochainTotal_eq_count, he]
    simp [m]
  have hN : torusNorthCochainTotal n Θ₁ Θ₂ M =
      matchingNorthFlux n Θ₁ Θ₂ m := by
    rw [torusNorthCochainTotal_eq_count, hn]
    simp [m]
  rw [hE, hN, diagonalTorus_card]
  have htval : t.val = diagonalPeriods n Θ₁ Θ₂ p := hp.symm
  rw [htval]
  change (torusArea n Θ₁ Θ₂ : ℤ) * matchingHeight m
      (diagonalPeriods n Θ₁ Θ₂ p) = _
  have hper := matchingPeriodHeight_apply n Θ₁ Θ₂ m p
  change matchingHeight m (diagonalPeriods n Θ₁ Θ₂ p) = _ at hper
  have hU : matchingPeriodHeight n Θ₁ Θ₂ m (1,0) =
      matchingHeight m (((n : ℕ) + Θ₁, Θ₁) : HexCoord) := by
    simp [matchingPeriodHeight, diagonalPeriods_apply]
  have hV : matchingPeriodHeight n Θ₁ Θ₂ m (0,1) =
      matchingHeight m ((Θ₂, (n : ℕ) + Θ₂) : HexCoord) := by
    simp [matchingPeriodHeight, diagonalPeriods_apply]
  rw [hper]
  simp only [diagonalPeriods_apply, matchingEastFlux, matchingNorthFlux,
    torusArea, Nat.cast_mul, Nat.cast_add]
  rw [hU, hV]
  ring_nf

/-- Equal orientation counts force equal height periods. The displayed
identity is the finite quotient telescope
`|Q| · ΔH(t) = t₁ ∑ ΔE + t₂ ∑ ΔN`. -/
theorem matchingHeight_periodDifference_telescope (n Θ₁ Θ₂ : ℕ+)
    (M N : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (t : diagonalLattice n Θ₁ Θ₂) :
    (Nat.card (DiagonalTorus n Θ₁ Θ₂) : ℤ) *
        (matchingHeight (M.lift_of_injective
            (quotientNeighbor_injective_positive n Θ₁ Θ₂)) t.val -
          matchingHeight (N.lift_of_injective
            (quotientNeighbor_injective_positive n Θ₁ Θ₂)) t.val) =
      t.val.1 * (torusEastCochainTotal n Θ₁ Θ₂ M -
        torusEastCochainTotal n Θ₁ Θ₂ N) +
      t.val.2 * (torusNorthCochainTotal n Θ₁ Θ₂ M -
        torusNorthCochainTotal n Θ₁ Θ₂ N) := by
  have hm := matchingHeight_period_telescope n Θ₁ Θ₂ M t
  have hn := matchingHeight_period_telescope n Θ₁ Θ₂ N t
  linear_combination hm - hn

/-- The finite quotient telescope written directly with the east and
north height increments. -/
theorem matchingHeight_periodDifference_localTelescope (n Θ₁ Θ₂ : ℕ+)
    (M N : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (t : diagonalLattice n Θ₁ Θ₂) :
    (Nat.card (DiagonalTorus n Θ₁ Θ₂) : ℤ) *
        (matchingHeight (M.lift_of_injective
            (quotientNeighbor_injective_positive n Θ₁ Θ₂)) t.val -
          matchingHeight (N.lift_of_injective
            (quotientNeighbor_injective_positive n Θ₁ Θ₂)) t.val) =
      t.val.1 * (torusEastHeightStepTotal n Θ₁ Θ₂ M -
        torusEastHeightStepTotal n Θ₁ Θ₂ N) +
      t.val.2 * (torusNorthHeightStepTotal n Θ₁ Θ₂ M -
        torusNorthHeightStepTotal n Θ₁ Θ₂ N) := by
  rw [torusEastHeightStepTotal_eq_cochainTotal,
    torusEastHeightStepTotal_eq_cochainTotal,
    torusNorthHeightStepTotal_eq_cochainTotal,
    torusNorthHeightStepTotal_eq_cochainTotal]
  exact matchingHeight_periodDifference_telescope n Θ₁ Θ₂ M N t

/-- Unconditional part of the torus parity plan: the full period-height maps
agree whenever the three orientation counts agree. -/
theorem matchingPeriodHeight_eq_of_lozengeCount_eq (n Θ₁ Θ₂ : ℕ+)
    (M N : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hcounts : ∀ i : Fin 3, lozengeCount n Θ₁ Θ₂ M i =
      lozengeCount n Θ₁ Θ₂ N i) :
    matchingPeriodHeight n Θ₁ Θ₂
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) =
      matchingPeriodHeight n Θ₁ Θ₂
        (N.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) := by
  apply AddMonoidHom.ext
  intro p
  let t : diagonalLattice n Θ₁ Θ₂ := ⟨diagonalPeriods n Θ₁ Θ₂ p, ⟨p, rfl⟩⟩
  have ht := matchingHeight_periodDifference_localTelescope n Θ₁ Θ₂ M N t
  have he : torusEastHeightStepTotal n Θ₁ Θ₂ M = torusEastHeightStepTotal n Θ₁ Θ₂ N := by
    rw [torusEastHeightStepTotal_eq_cochainTotal, torusEastHeightStepTotal_eq_cochainTotal,
      torusEastCochainTotal_eq_count, torusEastCochainTotal_eq_count, hcounts 0]
  have hn : torusNorthHeightStepTotal n Θ₁ Θ₂ M =
      torusNorthHeightStepTotal n Θ₁ Θ₂ N := by
    rw [torusNorthHeightStepTotal_eq_cochainTotal, torusNorthHeightStepTotal_eq_cochainTotal,
      torusNorthCochainTotal_eq_count, torusNorthCochainTotal_eq_count, hcounts 1]
  have hpos : (Nat.card (DiagonalTorus n Θ₁ Θ₂) : ℤ) ≠ 0 := by
    rw [diagonalTorus_card]
    unfold torusArea
    have hnp := n.pos
    positivity
  have hheight : matchingHeight
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) t.val =
      matchingHeight
        (N.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) t.val := by
    have hzero : (Nat.card (DiagonalTorus n Θ₁ Θ₂) : ℤ) *
        (matchingHeight (M.lift_of_injective
            (quotientNeighbor_injective_positive n Θ₁ Θ₂)) t.val -
          matchingHeight (N.lift_of_injective
            (quotientNeighbor_injective_positive n Θ₁ Θ₂)) t.val) = 0 := by
      rw [ht, he, hn]
      ring
    have hdiff := (mul_eq_zero.mp hzero).resolve_left hpos
    exact sub_eq_zero.mp hdiff
  simpa [t, matchingPeriodHeight] using hheight

/-- The four mod-two height-period classes relative to a fixed matching.
This is the coordinate form of the mod-two homology class in the
toroidal parity-sign input. -/
abbrev TorusParityClass := Fin 2 × Fin 2

/-- The integer sign of the black-to-white torus permutation. -/
noncomputable def torusMatchingSign (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) : ℤ := by
  classical
  letI : Fintype (DiagonalTorus n Θ₁ Θ₂) := Fintype.ofFinite _
  exact (Equiv.Perm.sign (TiltedIsing.Impl.Dimers.torusMatchingPerm M) : ℤ)

/-- Reduction of an integer to its parity, represented in `Fin 2`. -/
def torusIntegerParity (z : ℤ) : Fin 2 := if Even z then 0 else 1

theorem torusIntegerParity_eq_iff (a b : ℤ) :
    torusIntegerParity a = torusIntegerParity b ↔ Even (a - b) := by
  constructor
  · intro h
    have hiff : Even a ↔ Even b := by
      by_cases ha : Even a
      · by_cases hb : Even b
        · exact ⟨fun _ => hb, fun _ => ha⟩
        · have hne : torusIntegerParity a ≠ torusIntegerParity b := by
            simp [torusIntegerParity, ha, hb]
          exact (hne h).elim
      · by_cases hb : Even b
        · have hne : torusIntegerParity a ≠ torusIntegerParity b := by
            simp [torusIntegerParity, ha, hb]
          exact (hne h).elim
        · exact ⟨fun h => (ha h).elim, fun h => (hb h).elim⟩
    exact Int.even_sub.mpr hiff
  · intro h
    have hiff : Even a ↔ Even b := Int.even_sub.mp h
    by_cases ha : Even a
    · have hb : Even b := hiff.mp ha
      simp [torusIntegerParity, ha, hb]
    · have hb : ¬Even b := fun hb => ha (hiff.mpr hb)
      simp [torusIntegerParity, ha, hb]

/-- The relative height-period parity class of a quotient matching. -/
noncomputable def torusHeightParityClass (n Θ₁ Θ₂ : ℕ+)
    (M₀ M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) : TorusParityClass :=
  (torusIntegerParity
      (matchingPeriodHeight n Θ₁ Θ₂
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) (1,0) -
       matchingPeriodHeight n Θ₁ Θ₂
        (M₀.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) (1,0)),
   torusIntegerParity
      (matchingPeriodHeight n Θ₁ Θ₂
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) (0,1) -
       matchingPeriodHeight n Θ₁ Θ₂
        (M₀.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) (0,1)))

/-- Internal class-factorization interface used by the finite algebra below.
Its proof from the external-sign interface is conditional. -/
def TorusParitySignRule {n Θ₁ Θ₂ : ℕ+}
    (M₀ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (sign : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℤ) : Prop :=
  ∀ M N, torusHeightParityClass n Θ₁ Θ₂ M₀ M =
      torusHeightParityClass n Θ₁ Θ₂ M₀ N → sign M = sign N

/-- The explicit parity-sign input implies that permutation signs factor
through the four relative height-period classes on the physical torus. -/
theorem torusParitySignRule_of_input (n Θ₁ Θ₂ : ℕ+)
    (M₀ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hInput : HoneycombTorusParitySignInput) :
    TorusParitySignRule M₀ (torusMatchingSign n Θ₁ Θ₂) := by
  classical
  letI : Fintype (DiagonalTorus n Θ₁ Θ₂) := Fintype.ofFinite _
  intro M N hclass
  let hL := quotientNeighbor_injective_positive n Θ₁ Θ₂
  have h1rel : Even
      ((matchingPeriodHeight n Θ₁ Θ₂
          (M.lift_of_injective hL) (1,0) -
        matchingPeriodHeight n Θ₁ Θ₂
          (M₀.lift_of_injective hL) (1,0)) -
       (matchingPeriodHeight n Θ₁ Θ₂
          (N.lift_of_injective hL) (1,0) -
        matchingPeriodHeight n Θ₁ Θ₂
          (M₀.lift_of_injective hL) (1,0))) := by
    exact (torusIntegerParity_eq_iff _ _).mp (congrArg Prod.fst hclass)
  have h2rel : Even
      ((matchingPeriodHeight n Θ₁ Θ₂
          (M.lift_of_injective hL) (0,1) -
        matchingPeriodHeight n Θ₁ Θ₂
          (M₀.lift_of_injective hL) (0,1)) -
       (matchingPeriodHeight n Θ₁ Θ₂
          (N.lift_of_injective hL) (0,1) -
        matchingPeriodHeight n Θ₁ Θ₂
          (M₀.lift_of_injective hL) (0,1))) := by
    exact (torusIntegerParity_eq_iff _ _).mp (congrArg Prod.snd hclass)
  have h1 : Even (matchingPeriodHeight n Θ₁ Θ₂
      (M.lift_of_injective hL) (1,0) - matchingPeriodHeight n Θ₁ Θ₂
      (N.lift_of_injective hL) (1,0)) := by
    convert h1rel using 1 <;> ring
  have h2 : Even (matchingPeriodHeight n Θ₁ Θ₂
      (M.lift_of_injective hL) (0,1) - matchingPeriodHeight n Θ₁ Θ₂
      (N.lift_of_injective hL) (0,1)) := by
    convert h2rel using 1 <;> ring
  have hall (t : diagonalLattice n Θ₁ Θ₂) : Even
      (matchingHeight (M.lift_of_injective hL) t.val -
       matchingHeight (N.lift_of_injective hL) t.val) := by
    obtain ⟨p, hp⟩ := t.property
    have hM : matchingHeight (M.lift_of_injective hL) t.val =
        matchingPeriodHeight n Θ₁ Θ₂ (M.lift_of_injective hL) p := by
      rw [hp.symm]
      rfl
    have hN : matchingHeight (N.lift_of_injective hL) t.val =
        matchingPeriodHeight n Θ₁ Θ₂ (N.lift_of_injective hL) p := by
      rw [hp.symm]
      rfl
    rw [hM, hN]
    rw [matchingPeriodHeight_apply n Θ₁ Θ₂ (M.lift_of_injective hL) p]
    rw [matchingPeriodHeight_apply n Θ₁ Θ₂ (N.lift_of_injective hL) p]
    have hform :
        p.1 * matchingPeriodHeight n Θ₁ Θ₂
            (M.lift_of_injective hL) (1,0) +
          p.2 * matchingPeriodHeight n Θ₁ Θ₂
            (M.lift_of_injective hL) (0,1) -
          (p.1 * matchingPeriodHeight n Θ₁ Θ₂
              (N.lift_of_injective hL) (1,0) +
            p.2 * matchingPeriodHeight n Θ₁ Θ₂
              (N.lift_of_injective hL) (0,1)) =
        p.1 * (matchingPeriodHeight n Θ₁ Θ₂
            (M.lift_of_injective hL) (1,0) - matchingPeriodHeight n Θ₁ Θ₂
            (N.lift_of_injective hL) (1,0)) +
          p.2 * (matchingPeriodHeight n Θ₁ Θ₂
            (M.lift_of_injective hL) (0,1) - matchingPeriodHeight n Θ₁ Θ₂
            (N.lift_of_injective hL) (0,1)) := by ring
    rw [hform]
    apply Int.even_add.mpr
    constructor
    · intro _
      exact Int.even_mul.mpr (Or.inr h2)
    · intro _
      exact Int.even_mul.mpr (Or.inr h1)
  have hsign := hInput (diagonalLattice n Θ₁ Θ₂) hL M N hall
  exact congrArg (fun u : ℤˣ => (u : ℤ)) hsign

/-- Equal orientation counts imply equal determinant signs, conditional on
the toroidal parity-sign input. -/
theorem torusSign_eq_of_lozengeCount_eq_of_torusParitySign
    (n Θ₁ Θ₂ : ℕ+)
    (M₀ M N : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (sign : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℤ)
    (hParity : TorusParitySignRule M₀ sign)
    (hCounts : ∀ i : Fin 3, lozengeCount n Θ₁ Θ₂ M i =
      lozengeCount n Θ₁ Θ₂ N i) : sign M = sign N := by
  apply hParity M N
  have hHeight := matchingPeriodHeight_eq_of_lozengeCount_eq n Θ₁ Θ₂ M N hCounts
  have h₁ := congrArg (fun f : HexCoord →+ ℤ => f (1,0)) hHeight
  have h₂ := congrArg (fun f : HexCoord →+ ℤ => f (0,1)) hHeight
  simp [torusHeightParityClass, h₁, h₂]

/-- A parity boundary character, equal to `(-1)^(τ·h)`. -/
def torusParityCharacter (τ h : TorusParityClass) : ℤ :=
  (-1 : ℤ) ^ (τ.1.val * h.1.val + τ.2.val * h.2.val)

theorem torusParityCharacter_unit (τ h : TorusParityClass) :
    torusParityCharacter τ h = 1 ∨ torusParityCharacter τ h = -1 := by
  rcases τ with ⟨τ₁, τ₂⟩
  rcases h with ⟨h₁, h₂⟩
  fin_cases τ₁ <;> fin_cases τ₂ <;> fin_cases h₁ <;> fin_cases h₂ <;>
    norm_num [torusParityCharacter]

/-- Seam characters multiply when homology classes are added. -/
theorem torusParityCharacter_add (τ h k : TorusParityClass) :
    torusParityCharacter τ (h + k) = torusParityCharacter τ h *
      torusParityCharacter τ k := by
  rcases τ with ⟨τ₁, τ₂⟩
  rcases h with ⟨h₁, h₂⟩
  rcases k with ⟨k₁, k₂⟩
  fin_cases τ₁ <;> fin_cases τ₂ <;> fin_cases h₁ <;> fin_cases h₂ <;>
    fin_cases k₁ <;> fin_cases k₂ <;>
    norm_num [torusParityCharacter]

/-- Orthogonality of the four seam characters on the four parity classes. -/
theorem torusParityCharacter_orthogonality (h k : TorusParityClass) :
    (∑ τ : TorusParityClass,
      (torusParityCharacter τ h : ℚ) * (torusParityCharacter τ k : ℚ)) =
      if h = k then 4 else 0 := by
  rcases h with ⟨h₁, h₂⟩
  rcases k with ⟨k₁, k₂⟩
  rw [Fintype.sum_prod_type]
  fin_cases h₁ <;> fin_cases h₂ <;> fin_cases k₁ <;> fin_cases k₂ <;>
    norm_num [torusParityCharacter]

/-- A chosen representative sign on each parity class; the value on an
empty class is an arbitrary sign, as in the source. -/
noncomputable def torusParitySectorSign {n Θ₁ Θ₂ : ℕ+}
    (M₀ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (sign : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℤ)
    (h : TorusParityClass) : ℤ := by
  classical
  exact if hh : ∃ M, torusHeightParityClass n Θ₁ Θ₂ M₀ M = h
    then sign (Classical.choose hh) else 1

theorem torusParitySectorSign_factor_of_torusParitySign
    (n Θ₁ Θ₂ : ℕ+)
    (M₀ M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (sign : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℤ)
    (hParity : TorusParitySignRule M₀ sign) :
    sign M = torusParitySectorSign M₀ sign
      (torusHeightParityClass n Θ₁ Θ₂ M₀ M) := by
  classical
  let h := torusHeightParityClass n Θ₁ Θ₂ M₀ M
  have hex : ∃ N, torusHeightParityClass n Θ₁ Θ₂ M₀ N = h := ⟨M, rfl⟩
  unfold torusParitySectorSign
  rw [dif_pos hex]
  exact (hParity (Classical.choose hex) M (Classical.choose_spec hex)).symm

/-- If the signs are `±1`, every class representative (including an empty
class) is also a unit sign. -/
theorem torusParitySectorSign_unit
    (n Θ₁ Θ₂ : ℕ+)
    (M₀ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (sign : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℤ)
    (hUnit : ∀ M, sign M = 1 ∨ sign M = -1)
    (h : TorusParityClass) :
    torusParitySectorSign M₀ sign h = 1 ∨
      torusParitySectorSign M₀ sign h = -1 := by
  classical
  unfold torusParitySectorSign
  split
  · rename_i hh
    exact hUnit (Classical.choose hh)
  · simp

/-- Fourier coefficient of the four class signs. -/
noncomputable def torusParityFourierCoeff (ε : TorusParityClass → ℤ)
    (τ : TorusParityClass) : ℚ :=
  (∑ h : TorusParityClass,
    (ε h : ℚ) * (torusParityCharacter τ h : ℚ)) / 4

/-- Four-character inversion on the parity classes. -/
theorem torusParityFourier_inversion (ε : TorusParityClass → ℤ)
    (h : TorusParityClass) :
    ∑ τ : TorusParityClass,
      torusParityFourierCoeff ε τ * (torusParityCharacter τ h : ℚ) =
        (ε h : ℚ) := by
  classical
  rcases h with ⟨h₁, h₂⟩
  fin_cases h₁ <;> fin_cases h₂ <;>
    norm_num [torusParityFourierCoeff, torusParityCharacter,
      Fintype.sum_prod_type] <;> ring

/-- Each normalized four-character coefficient has modulus at most one. -/
theorem torusParityFourierCoeff_abs_le_one (ε : TorusParityClass → ℤ)
    (hUnit : ∀ h, ε h = 1 ∨ ε h = -1) (τ : TorusParityClass) :
    |torusParityFourierCoeff ε τ| ≤ 1 := by
  classical
  have hterm (h : TorusParityClass) :
      |(ε h : ℚ) * (torusParityCharacter τ h : ℚ)| = 1 := by
    rw [abs_mul]
    have hs : |(ε h : ℚ)| = 1 := by
      rcases hUnit h with hh | hh <;> simp [hh]
    have hc : |(torusParityCharacter τ h : ℚ)| = 1 := by
      rcases torusParityCharacter_unit τ h with hh | hh <;> simp [hh]
    rw [hs, hc]
    norm_num
  unfold torusParityFourierCoeff
  have hsum : |∑ h : TorusParityClass,
      (ε h : ℚ) * (torusParityCharacter τ h : ℚ)| ≤ 4 := by
    calc
      |∑ h : TorusParityClass,
          (ε h : ℚ) * (torusParityCharacter τ h : ℚ)| ≤
        ∑ h : TorusParityClass,
          |(ε h : ℚ) * (torusParityCharacter τ h : ℚ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = 4 := by simp [hterm]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 4)]
  rw [show (1 : ℚ) = 4 / 4 by norm_num]
  exact div_le_div_of_nonneg_right hsum (by norm_num)

/-- The parity-sector signs form the explicit coefficients used in the
four-character inversion. -/
noncomputable def torusParitySectorFourierCoeff {n Θ₁ Θ₂ : ℕ+}
    (M₀ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (sign : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℤ)
    (τ : TorusParityClass) : ℚ :=
  torusParityFourierCoeff (torusParitySectorSign M₀ sign) τ

theorem torusParitySectorFourierCoeff_abs_le_one
    (n Θ₁ Θ₂ : ℕ+)
    (M₀ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (sign : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℤ)
    (hUnit : ∀ M, sign M = 1 ∨ sign M = -1)
    (τ : TorusParityClass) :
    |torusParitySectorFourierCoeff M₀ sign τ| ≤ 1 := by
  apply torusParityFourierCoeff_abs_le_one
  intro h
  exact torusParitySectorSign_unit n Θ₁ Θ₂ M₀ sign hUnit h

/-- The quotient matching type is finite because it injects into the finite
set of mate maps on the quotient vertices. -/
theorem honeycombTorusMatching_finite (n Θ₁ Θ₂ : ℕ+) :
    Finite (HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) := by
  classical
  letI : Fintype (DiagonalTorus n Θ₁ Θ₂) := Fintype.ofFinite _
  letI : Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := inferInstance
  apply Finite.of_injective
    (fun M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) => M.mate)
  intro M N h
  exact HoneycombTorusMatching.ext h

noncomputable instance honeycombTorusMatchingFintype (n Θ₁ Θ₂ : ℕ+) :
    Fintype (HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) := by
  letI : Finite (HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :=
    honeycombTorusMatching_finite n Θ₁ Θ₂
  exact Fintype.ofFinite (HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))

/-- Positive canonical matching sum on the quotient torus. -/
noncomputable def torusPositiveCanonicalSum {n Θ₁ Θ₂ : ℕ+} {R : Type*}
    [CommRing R] [Algebra ℚ R]
    (weight : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → R) : R := by
  classical
  letI := honeycombTorusMatchingFintype n Θ₁ Θ₂
  exact ∑ M, weight M

/-- Signed matching sum twisted by a parity boundary character. -/
noncomputable def torusSignedSeamSum {n Θ₁ Θ₂ : ℕ+} {R : Type*}
    [CommRing R] [Algebra ℚ R]
    (weight : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → R)
    (sign : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℤ)
    (M₀ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (τ : TorusParityClass) : R := by
  classical
  letI := honeycombTorusMatchingFintype n Θ₁ Θ₂
  exact ∑ M, weight M * (sign M : R) *
    (torusParityCharacter τ (torusHeightParityClass n Θ₁ Θ₂ M₀ M) : R)

/-- Four-character inversion reconstructs the positive canonical sum from
the signed seam sums, conditional on the toroidal parity-sign input. -/
theorem torusFourCharacterCanonicalSum_of_torusParitySign
    (n Θ₁ Θ₂ : ℕ+)
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (weight : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → R)
    (M₀ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (sign : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℤ)
    (hParity : TorusParitySignRule M₀ sign)
    (hUnit : ∀ M, sign M = 1 ∨ sign M = -1) :
    torusPositiveCanonicalSum weight =
      ∑ τ : TorusParityClass,
        (algebraMap ℚ R (torusParitySectorFourierCoeff M₀ sign τ)) *
          torusSignedSeamSum weight sign M₀ τ := by
  classical
  letI := honeycombTorusMatchingFintype n Θ₁ Θ₂
  let ε := torusParitySectorSign M₀ sign
  have hFactor (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
      sign M = ε (torusHeightParityClass n Θ₁ Θ₂ M₀ M) := by
    exact torusParitySectorSign_factor_of_torusParitySign n Θ₁ Θ₂
      M₀ M sign hParity
  calc
    torusPositiveCanonicalSum weight =
        ∑ M, weight M * (sign M : R) * ((ε
          (torusHeightParityClass n Θ₁ Θ₂ M₀ M) : ℤ) : R) := by
      unfold torusPositiveCanonicalSum
      apply Finset.sum_congr rfl
      intro M hM
      have hEpsUnit : ε (torusHeightParityClass n Θ₁ Θ₂ M₀ M) = 1 ∨
          ε (torusHeightParityClass n Θ₁ Θ₂ M₀ M) = -1 := by
        rw [← hFactor M]
        exact hUnit M
      rw [hFactor M]
      rcases hEpsUnit with hs | hs <;> simp [hs]
    _ = ∑ M, weight M * (sign M : R) *
        (∑ τ : TorusParityClass,
          (algebraMap ℚ R (torusParitySectorFourierCoeff M₀ sign τ)) *
            (torusParityCharacter τ
              (torusHeightParityClass n Θ₁ Θ₂ M₀ M) : R)) := by
      apply Finset.sum_congr rfl
      intro M hM
      have hinv := torusParityFourier_inversion ε
        (torusHeightParityClass n Θ₁ Θ₂ M₀ M)
      have hinvR : (ε (torusHeightParityClass n Θ₁ Θ₂ M₀ M) : R) =
          ∑ τ : TorusParityClass,
            (algebraMap ℚ R) (torusParitySectorFourierCoeff M₀ sign τ) *
              (torusParityCharacter τ
                (torusHeightParityClass n Θ₁ Θ₂ M₀ M) : R) := by
        simpa [torusParitySectorFourierCoeff, ε, map_mul, map_sum] using
          (congrArg (algebraMap ℚ R) hinv).symm
      rw [hinvR]
    _ = ∑ τ : TorusParityClass,
        (algebraMap ℚ R (torusParitySectorFourierCoeff M₀ sign τ)) *
          torusSignedSeamSum weight sign M₀ τ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro τ hτ
      simp only [torusSignedSeamSum]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro M hM
      ring

/-- A fixed-count sector of the torus matching set. This is the coefficient
fiber selected by the orientation-count monomial. -/
noncomputable def torusFixedCountSector {n Θ₁ Θ₂ : ℕ+}
    (counts : Fin 3 → ℕ) : Finset (HoneycombTorusMatching
      (diagonalLattice n Θ₁ Θ₂)) := by
  classical
  letI := honeycombTorusMatchingFintype n Θ₁ Θ₂
  exact Finset.univ.filter (fun M => ∀ i, lozengeCount n Θ₁ Θ₂ M i = counts i)

/-- The source monomial common to all matchings in a fixed-count sector. -/
def torusSectorMonomial {R : Type*} [CommSemiring R]
    (weight : Fin 3 → R) (counts : Fin 3 → ℕ) : R :=
  ∏ i : Fin 3, weight i ^ counts i

/-- Exponent vector for the three orientation counts. -/
noncomputable def torusCountExponent (counts : Fin 3 → ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm counts

theorem torusCountExponent_eq_iff (a b : Fin 3 → ℕ) :
    torusCountExponent a = torusCountExponent b ↔ a = b := by
  constructor
  · intro h
    exact congrArg Finsupp.equivFunOnFinite h
  · intro h
    exact congrArg torusCountExponent h

/-- Positive source-weight sum in a fixed-count sector. -/
noncomputable def torusPositiveFixedCountSum {n Θ₁ Θ₂ : ℕ+} {R : Type*}
    [CommRing R] [Algebra ℚ R]
    (counts : Fin 3 → ℕ)
    (weight : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → R) : R := by
  classical
  exact (torusFixedCountSector counts).sum weight

/-- Signed source-weight coefficient extracted by fixing all three
orientation counts. -/
noncomputable def torusSignedFixedCountCoefficient {n Θ₁ Θ₂ : ℕ+} {R : Type*}
    [CommRing R] [Algebra ℚ R]
    (counts : Fin 3 → ℕ)
    (weight : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → R)
    (sourceWeight : Fin 3 → R)
    (sign : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℤ) : R := by
  classical
  exact (torusFixedCountSector counts).sum (fun M =>
    weight M * (sign M : R) *
      (∏ i : Fin 3, sourceWeight i ^ lozengeCount n Θ₁ Θ₂ M i))

/-- The finite signed source polynomial whose monomial coefficients encode
orientation counts. -/
noncomputable def torusSignedSourcePolynomial {n Θ₁ Θ₂ : ℕ+} {R : Type*}
    [CommRing R] [Algebra ℚ R]
    (weight : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → R)
    (sourceWeight : Fin 3 → R)
    (sign : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℤ) :
    MvPolynomial (Fin 3) R := by
  classical
  letI := honeycombTorusMatchingFintype n Θ₁ Θ₂
  exact ∑ M, MvPolynomial.monomial
    (torusCountExponent (fun i => lozengeCount n Θ₁ Θ₂ M i))
    (weight M * (sign M : R) *
      torusSectorMonomial sourceWeight
        (fun i => lozengeCount n Θ₁ Θ₂ M i))

/-- The signed fixed-count sum is exactly the requested multivariate
coefficient of the source polynomial. -/
theorem torusSignedFixedCountCoefficient_eq_sourcePolynomial_coeff
    (n Θ₁ Θ₂ : ℕ+)
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (counts : Fin 3 → ℕ)
    (weight : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → R)
    (sourceWeight : Fin 3 → R)
    (sign : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℤ) :
    torusSignedFixedCountCoefficient counts weight sourceWeight sign =
      (torusSignedSourcePolynomial weight sourceWeight sign).coeff
        (torusCountExponent counts) := by
  classical
  letI := honeycombTorusMatchingFintype n Θ₁ Θ₂
  unfold torusSignedFixedCountCoefficient torusSignedSourcePolynomial
    torusFixedCountSector
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  simp [torusCountExponent_eq_iff, torusSectorMonomial, Finset.sum_filter,
    funext_iff]

/-- Extracting a fixed-count coefficient gives the common determinant sign
and source monomial times the positive sector sum. Conditional on the torus
parity-sign input, equal counts imply that common sign. -/
theorem torusFixedCountCoefficient_factor_of_torusParitySign
    (n Θ₁ Θ₂ : ℕ+)
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (counts : Fin 3 → ℕ)
    (weight : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → R)
    (sourceWeight : Fin 3 → R)
    (M₀ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (sign : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℤ)
    (hParity : TorusParitySignRule M₀ sign)
    (hCounts : ∀ i, lozengeCount n Θ₁ Θ₂ M₀ i = counts i) :
    torusSignedFixedCountCoefficient counts weight sourceWeight sign =
      ((sign M₀ : R) * torusSectorMonomial sourceWeight counts) *
        torusPositiveFixedCountSum counts weight := by
  classical
  letI := honeycombTorusMatchingFintype n Θ₁ Θ₂
  unfold torusSignedFixedCountCoefficient torusPositiveFixedCountSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro M hM
  have hMcounts : ∀ i, lozengeCount n Θ₁ Θ₂ M i = counts i := by
    change M ∈ Finset.univ.filter _ at hM
    exact (Finset.mem_filter.mp hM).2
  have hMN : ∀ i, lozengeCount n Θ₁ Θ₂ M i = lozengeCount n Θ₁ Θ₂ M₀ i := by
    intro i
    rw [hMcounts i, hCounts i]
  have hsign := torusSign_eq_of_lozengeCount_eq_of_torusParitySign
    n Θ₁ Θ₂ M₀ M₀ M sign hParity (fun i => (hMN i).symm)
  have hmono : (∏ i : Fin 3, sourceWeight i ^ lozengeCount n Θ₁ Θ₂ M i) =
      torusSectorMonomial sourceWeight counts := by
    simp [torusSectorMonomial, hMcounts]
  rw [← hsign, hmono]
  ring

/-- Cancellation of the fixed sign and source monomial in a sector ratio.
The nonzero denominator is stated explicitly, matching the source's use of
the ratio. -/
theorem torusFixedCountRatio_cancel_of_torusParitySign
    (n Θ₁ Θ₂ : ℕ+)
    {R : Type*} [Field R] [Algebra ℚ R]
    (counts : Fin 3 → ℕ)
    (numeratorWeight : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → R)
    (sourceWeight : Fin 3 → R)
    (M₀ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (sign : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℤ)
    (hParity : TorusParitySignRule M₀ sign)
    (hUnit : ∀ M, sign M = 1 ∨ sign M = -1)
    (hCounts : ∀ i, lozengeCount n Θ₁ Θ₂ M₀ i = counts i)
    (hMonomial : torusSectorMonomial sourceWeight counts ≠ 0)
    (hDenom : torusPositiveFixedCountSum (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
      counts (fun _ => 1 :
      HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → R) ≠ 0) :
    torusSignedFixedCountCoefficient counts numeratorWeight sourceWeight sign /
        torusSignedFixedCountCoefficient counts (fun _ => 1) sourceWeight sign =
      torusPositiveFixedCountSum (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) counts numeratorWeight /
        torusPositiveFixedCountSum (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) counts (fun _ => 1) := by
  have hsignUnit : (sign M₀ : R) ≠ 0 := by
    rcases hUnit M₀ with h | h
    · rw [h]
      norm_num
    · rw [h]
      norm_num
  have hprefactor : (sign M₀ : R) *
      torusSectorMonomial sourceWeight counts ≠ 0 := by
    exact mul_ne_zero hsignUnit hMonomial
  rw [torusFixedCountCoefficient_factor_of_torusParitySign n Θ₁ Θ₂
      counts numeratorWeight sourceWeight M₀ sign hParity hCounts,
    torusFixedCountCoefficient_factor_of_torusParitySign n Θ₁ Θ₂
      counts (fun _ => 1) sourceWeight M₀ sign hParity hCounts]
  field_simp [hprefactor, hDenom]

/-- The permutation sign is a unit sign. -/
theorem torusMatchingSign_unit (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    torusMatchingSign n Θ₁ Θ₂ M = 1 ∨
      torusMatchingSign n Θ₁ Θ₂ M = -1 := by
  classical
  letI : Fintype (DiagonalTorus n Θ₁ Θ₂) := Fintype.ofFinite _
  rcases Int.units_eq_one_or
      (Equiv.Perm.sign (TiltedIsing.Impl.Dimers.torusMatchingPerm M)) with h | h
  · left
    exact congrArg (fun u : ℤˣ => (u : ℤ)) h
  · right
    exact congrArg (fun u : ℤˣ => (u : ℤ)) h

/-- Equal orientation counts force equal torus permutation signs, conditional
on the explicit parity-sign input. -/
theorem torusMatchingSign_eq_of_lozengeCount_eq_of_paritySignInput
    (n Θ₁ Θ₂ : ℕ+)
    (M N : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hInput : HoneycombTorusParitySignInput)
    (hCounts : ∀ i : Fin 3, lozengeCount n Θ₁ Θ₂ M i =
      lozengeCount n Θ₁ Θ₂ N i) :
    torusMatchingSign n Θ₁ Θ₂ M = torusMatchingSign n Θ₁ Θ₂ N := by
  classical
  letI : Fintype (DiagonalTorus n Θ₁ Θ₂) := Fintype.ofFinite _
  let hL := quotientNeighbor_injective_positive n Θ₁ Θ₂
  have hPeriods := matchingPeriodHeight_eq_of_lozengeCount_eq
    n Θ₁ Θ₂ M N hCounts
  have heven (t : diagonalLattice n Θ₁ Θ₂) : Even
      (matchingHeight (M.lift_of_injective hL) t.val -
       matchingHeight (N.lift_of_injective hL) t.val) := by
    obtain ⟨p, hp⟩ := t.property
    have hheight : matchingHeight (M.lift_of_injective hL) t.val =
        matchingHeight (N.lift_of_injective hL) t.val := by
      rw [hp.symm]
      change matchingPeriodHeight n Θ₁ Θ₂ (M.lift_of_injective hL) p =
        matchingPeriodHeight n Θ₁ Θ₂ (N.lift_of_injective hL) p
      exact congrArg (fun f : HexCoord →+ ℤ => f p) hPeriods
    rw [hheight]
    simp
  have hsign := hInput (diagonalLattice n Θ₁ Θ₂) hL M N heven
  exact congrArg (fun u : ℤˣ => (u : ℤ)) hsign

/-- Permutation signs factor through the four relative height-period classes,
conditional on the explicit parity-sign input. -/
theorem torusMatchingSign_factor_of_paritySignInput
    (n Θ₁ Θ₂ : ℕ+)
    (M₀ M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hInput : HoneycombTorusParitySignInput) :
    torusMatchingSign n Θ₁ Θ₂ M =
      torusParitySectorSign M₀ (torusMatchingSign n Θ₁ Θ₂)
        (torusHeightParityClass n Θ₁ Θ₂ M₀ M) := by
  exact torusParitySectorSign_factor_of_torusParitySign n Θ₁ Θ₂ M₀ M
    (torusMatchingSign n Θ₁ Θ₂)
    (torusParitySignRule_of_input n Θ₁ Θ₂ M₀ hInput)

/-- Four-character reconstruction for the actual torus permutation sign,
conditional on the explicit parity-sign input. -/
theorem torusFourCharacterCanonicalSum_of_paritySignInput
    (n Θ₁ Θ₂ : ℕ+)
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (weight : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → R)
    (M₀ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hInput : HoneycombTorusParitySignInput) :
    torusPositiveCanonicalSum weight =
      ∑ τ : TorusParityClass,
        (algebraMap ℚ R
          (torusParitySectorFourierCoeff M₀ (torusMatchingSign n Θ₁ Θ₂) τ)) *
          torusSignedSeamSum weight (torusMatchingSign n Θ₁ Θ₂) M₀ τ := by
  exact torusFourCharacterCanonicalSum_of_torusParitySign n Θ₁ Θ₂
    weight M₀ (torusMatchingSign n Θ₁ Θ₂)
    (torusParitySignRule_of_input n Θ₁ Θ₂ M₀ hInput)
    (torusMatchingSign_unit n Θ₁ Θ₂)

/-- Fixed-count coefficient extraction for the actual torus permutation sign,
conditional on the explicit parity-sign input. -/
theorem torusFixedCountCoefficient_factor_of_paritySignInput
    (n Θ₁ Θ₂ : ℕ+)
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (counts : Fin 3 → ℕ)
    (weight : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → R)
    (sourceWeight : Fin 3 → R)
    (M₀ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hInput : HoneycombTorusParitySignInput)
    (hCounts : ∀ i, lozengeCount n Θ₁ Θ₂ M₀ i = counts i) :
    torusSignedFixedCountCoefficient counts weight sourceWeight
        (torusMatchingSign n Θ₁ Θ₂) =
      ((torusMatchingSign n Θ₁ Θ₂ M₀ : R) *
        torusSectorMonomial sourceWeight counts) *
          torusPositiveFixedCountSum counts weight := by
  exact torusFixedCountCoefficient_factor_of_torusParitySign n Θ₁ Θ₂
    counts weight sourceWeight M₀ (torusMatchingSign n Θ₁ Θ₂)
    (torusParitySignRule_of_input n Θ₁ Θ₂ M₀ hInput) hCounts

/-- Fixed-count ratio cancellation for the actual torus permutation sign,
conditional on the explicit parity-sign input. -/
theorem torusFixedCountRatio_cancel_of_paritySignInput
    (n Θ₁ Θ₂ : ℕ+)
    {R : Type*} [Field R] [Algebra ℚ R]
    (counts : Fin 3 → ℕ)
    (numeratorWeight : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → R)
    (sourceWeight : Fin 3 → R)
    (M₀ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hInput : HoneycombTorusParitySignInput)
    (hCounts : ∀ i, lozengeCount n Θ₁ Θ₂ M₀ i = counts i)
    (hMonomial : torusSectorMonomial sourceWeight counts ≠ 0)
    (hDenom : torusPositiveFixedCountSum (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
      counts (fun _ => 1 :
      HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → R) ≠ 0) :
    torusSignedFixedCountCoefficient counts numeratorWeight sourceWeight
        (torusMatchingSign n Θ₁ Θ₂) /
        torusSignedFixedCountCoefficient counts (fun _ => 1) sourceWeight
          (torusMatchingSign n Θ₁ Θ₂) =
      torusPositiveFixedCountSum (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
        counts numeratorWeight /
      torusPositiveFixedCountSum (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
        counts (fun _ => 1) := by
  exact torusFixedCountRatio_cancel_of_torusParitySign n Θ₁ Θ₂ counts
    numeratorWeight sourceWeight M₀ (torusMatchingSign n Θ₁ Θ₂)
    (torusParitySignRule_of_input n Θ₁ Θ₂ M₀ hInput)
    (torusMatchingSign_unit n Θ₁ Θ₂) hCounts hMonomial hDenom

end TiltedIsing.Impl.Lozenge

end
