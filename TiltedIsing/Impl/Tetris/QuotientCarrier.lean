-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.PolymerTorus
public import Mathlib.GroupTheory.Index

/-!
# Finite transverse quotients with height offsets

The quotient carrier used in Lemma 2.15 [`lem:quotient-one-step`], is represented by a
finite-index period subgroup of the transverse square lattice and its prescribed height-offset
homomorphism. The usual tilted torus is the rectangular-period instance described at Definition 1.1 [`def:3dIsing`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- A finite transverse quotient and its vertical displacement over every transverse period.
This is the carrier fixed for `lem:quotient-one-step`. -/
structure FiniteTransverseQuotient where
  periods : AddSubgroup Square
  finiteIndex : periods.FiniteIndex
  heightOffset : periods →+ ℤ

/-- The finite set of transverse square classes of a finite transverse quotient. -/
abbrev TransverseQuotientSites (Q : FiniteTransverseQuotient) :=
  Square ⧸ Q.periods

/-- A square `*`-step in the finite quotient, defined by its covering-lattice lifts. -/
def quotientSqStarAdj (Q : FiniteTransverseQuotient)
    (v w : TransverseQuotientSites Q) : Prop :=
  v = w ∨ ∃ x y : Square,
    QuotientAddGroup.mk x = v ∧ QuotientAddGroup.mk y = w ∧ SqStarAdj x y

/-- The positive unit direction represented by an axis label. The label remains part of the
edge orbit, even when a short period makes distinct directions have the same endpoints. -/
def quotientDirectionVector (axis : Fin 2) : Square :=
  if axis.val = 0 then (1, 0) else (0, 1)

/-- A directed geometric edge orbit. Its base vertex and direction are retained as data, so
parallel edge orbits are not identified. -/
abbrev QuotientEdgeOrbit (Q : FiniteTransverseQuotient) :=
  TransverseQuotientSites Q × Fin 2

/-- The tail vertex of a direction-labelled quotient edge orbit. -/
def quotientEdgeTail {Q : FiniteTransverseQuotient} (e : QuotientEdgeOrbit Q) := e.1

/-- The head vertex of a direction-labelled quotient edge orbit. -/
def quotientEdgeHead {Q : FiniteTransverseQuotient} (e : QuotientEdgeOrbit Q) :=
  e.1 + QuotientAddGroup.mk (quotientDirectionVector e.2)

/-- An endpoint incidence of a quotient edge orbit. The `Bool` records which endpoint, and thus
keeps both endpoint incidences of a loop. -/
abbrev QuotientEdgeIncidence (Q : FiniteTransverseQuotient) :=
  QuotientEdgeOrbit Q × Bool

/-- The vertex of an endpoint incidence. -/
def quotientIncidenceVertex {Q : FiniteTransverseQuotient}
    (i : QuotientEdgeIncidence Q) :=
  if i.2 then quotientEdgeHead i.1 else quotientEdgeTail i.1

/-- A transverse period lifted to physical three-dimensional coordinates. -/
def quotientPhysicalPeriod (Q : FiniteTransverseQuotient)
    (p : Q.periods) : Cube :=
  (p.1.1, p.1.2, Q.heightOffset p)

/-- Translation by a physical period on the covering cube lattice. -/
def quotientTranslateCube (Q : FiniteTransverseQuotient)
    (p : Q.periods) (c : Cube) : Cube :=
  (c.1 + p.1.1, c.2.1 + p.1.2, c.2.2 + Q.heightOffset p)

/-- The physical period lattice in the three-dimensional covering lattice. -/
def quotientPhysicalPeriodHom (Q : FiniteTransverseQuotient) : Q.periods →+ Cube where
  toFun := quotientPhysicalPeriod Q
  map_zero' := by simp [quotientPhysicalPeriod]
  map_add' := by
    intro p q
    simp [quotientPhysicalPeriod, map_add]

/-- The physical period lattice in the three-dimensional covering lattice. -/
def quotientPhysicalPeriods (Q : FiniteTransverseQuotient) : AddSubgroup Cube :=
  (quotientPhysicalPeriodHom Q).range

/-- The infinite cylinder carrier obtained by quotienting the cube lattice by all physical
periods. -/
abbrev PhysicalQuotientCarrier (Q : FiniteTransverseQuotient) :=
  Cube ⧸ quotientPhysicalPeriods Q

/-- There are finitely many transverse square classes. -/
theorem transverseQuotientSites_finite (Q : FiniteTransverseQuotient) :
    Finite (TransverseQuotientSites Q) := by
  letI : Q.periods.FiniteIndex := Q.finiteIndex
  exact AddSubgroup.finite_quotient_of_finiteIndex

/-- A period with zero transverse displacement has zero physical displacement: the prescribed
offset is a homomorphism, so no nonzero physical period is parallel to the sorting direction.
This is the no-parallel-period hypothesis stated at Lemma 2.15 [`lem:quotient-one-step`]. -/
theorem quotientPhysicalPeriod_eq_zero_of_transverse_eq_zero
    (Q : FiniteTransverseQuotient) (p : Q.periods)
    (hp₁ : p.1.1 = 0) (hp₂ : p.1.2 = 0) :
    quotientPhysicalPeriod Q p = 0 := by
  have hv : (p.1 : Square) = 0 := Prod.ext hp₁ hp₂
  have hp : p = 0 := Subtype.ext hv
  rw [hp]
  simp [quotientPhysicalPeriod]

/-- A height on the cover descends to the quotient with exactly the prescribed period offsets.
The sign convention agrees with physical periods `(p₁,p₂,o(p))`. -/
def QuotientPeriodicHeight (Q : FiniteTransverseQuotient) :=
  {h : Square → ℤ // ∀ x : Square, ∀ p : Q.periods,
    h (x + (p.1 : Square)) = h x + Q.heightOffset p}

/-- The graph configuration of a quotient-periodic height. -/
def quotientGraphSpin (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) : Cube → Bool :=
  fun c => decide (c.2.2 < h.1 (c.1, c.2.1))

/-- The graph configuration is invariant under the prescribed physical periods. -/
theorem quotientGraphSpin_periodic (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (p : Q.periods) (c : Cube) :
    quotientGraphSpin Q h (quotientTranslateCube Q p c) = quotientGraphSpin Q h c := by
  have hoff : h.1 (c.1 + p.1.1, c.2.1 + p.1.2) =
      h.1 (c.1, c.2.1) + Q.heightOffset p := by
    change h.1 (c.1 + p.1.1, c.2.1 + p.1.2) = _
    exact h.2 (c.1, c.2.1) p
  change decide (c.2.2 + Q.heightOffset p <
      h.1 (c.1 + p.1.1, c.2.1 + p.1.2)) =
    decide (c.2.2 < h.1 (c.1, c.2.1))
  rw [hoff]
  have hprop : c.2.2 + Q.heightOffset p <
      h.1 (c.1, c.2.1) + Q.heightOffset p ↔
      c.2.2 < h.1 (c.1, c.2.1) := by omega
  exact Bool.decide_congr hprop

/-- The standard transverse period map for the `n × n` torus. -/
def tiltedTorusPeriodMap (n : ℕ+) : (ℤ × ℤ) →+ Square where
  toFun p := (((n : ℕ) : ℤ) * p.1, ((n : ℕ) : ℤ) * p.2)
  map_zero' := by ext <;> simp
  map_add' := by
    intro p q
    ext <;> simp [mul_add]

theorem tiltedTorusPeriodMap_injective (n : ℕ+) :
    Function.Injective (tiltedTorusPeriodMap n) := by
  intro p q hpq
  have hn : ((n : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast n.ne_zero
  apply Prod.ext
  · exact (mul_left_cancel₀ hn (congrArg Prod.fst hpq))
  · exact (mul_left_cancel₀ hn (congrArg Prod.snd hpq))

/-- The transverse period subgroup of the `n × n` torus. -/
def tiltedTorusPeriodSubgroup (n : ℕ+) : AddSubgroup Square :=
  (tiltedTorusPeriodMap n).range

/-- The canonical additive equivalence between integer period coordinates and the torus period
subgroup. -/
noncomputable def tiltedTorusPeriodEquiv (n : ℕ+) :
    (ℤ × ℤ) ≃+ tiltedTorusPeriodSubgroup n :=
  AddMonoidHom.ofInjective (f := tiltedTorusPeriodMap n)
    (tiltedTorusPeriodMap_injective n)

/-- The offset homomorphism that assigns `-Θᵢ` to the two positive horizontal periods, as in
the source convention at Definition 1.1 [`def:3dIsing`]. -/
def tiltedTorusOffsetSource (Θ₁ Θ₂ : ℕ+) : (ℤ × ℤ) →+ ℤ where
  toFun p := -((Θ₁ : ℕ) : ℤ) * p.1 - ((Θ₂ : ℕ) : ℤ) * p.2
  map_zero' := by simp
  map_add' := by
    intro p q
    dsimp
    ring

/-- The torus height-offset homomorphism on its transverse period subgroup. -/
noncomputable def tiltedTorusHeightOffset (n Θ₁ Θ₂ : ℕ+) :
    tiltedTorusPeriodSubgroup n →+ ℤ :=
  (tiltedTorusOffsetSource Θ₁ Θ₂).comp
    (tiltedTorusPeriodEquiv n).symm.toAddMonoidHom

/-- The period subgroup element generated by an integer pair of torus periods. -/
def tiltedTorusPeriodClass (n : ℕ+) (p : ℤ × ℤ) : tiltedTorusPeriodSubgroup n :=
  ⟨tiltedTorusPeriodMap n p, ⟨p, rfl⟩⟩

/-- The height offset on a torus period is the linear combination of its two windings. -/
theorem tiltedTorusHeightOffset_apply (n Θ₁ Θ₂ : ℕ+) (p : ℤ × ℤ) :
    tiltedTorusHeightOffset n Θ₁ Θ₂ (tiltedTorusPeriodClass n p) =
      tiltedTorusOffsetSource Θ₁ Θ₂ p := by
  have hclass : tiltedTorusPeriodClass n p = tiltedTorusPeriodEquiv n p := by
    apply Subtype.ext
    rfl
  rw [hclass]
  simp [tiltedTorusHeightOffset]

/-- Reduction modulo `n` in each coordinate. -/
def tiltedTorusResidues (n : ℕ+) : Square →+ ZMod (n : ℕ) × ZMod (n : ℕ) where
  toFun p := ((p.1 : ZMod (n : ℕ)), (p.2 : ZMod (n : ℕ)))
  map_zero' := by ext <;> simp
  map_add' := by
    intro p q
    ext <;> simp

/-- The rectangular period subgroup has finite index. -/
theorem tiltedTorusPeriodSubgroup_finiteIndex (n : ℕ+) :
    (tiltedTorusPeriodSubgroup n).FiniteIndex := by
  let residues := tiltedTorusResidues n
  have hker : residues.ker ≤ tiltedTorusPeriodSubgroup n := by
    intro p hp
    have hp' : ((p.1 : ZMod (n : ℕ)), (p.2 : ZMod (n : ℕ))) = (0, 0) := by
      simpa [residues, tiltedTorusResidues] using hp
    have hp₁ : (p.1 : ZMod (n : ℕ)) = 0 := by
      exact congrArg Prod.fst hp'
    have hp₂ : (p.2 : ZMod (n : ℕ)) = 0 := by
      exact congrArg Prod.snd hp'
    have hd₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd p.1 n).mp hp₁
    have hd₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd p.2 n).mp hp₂
    rcases hd₁ with ⟨a, ha⟩
    rcases hd₂ with ⟨b, hb⟩
    change p ∈ Set.range (tiltedTorusPeriodMap n)
    refine ⟨(a, b), ?_⟩
    change tiltedTorusPeriodMap n (a, b) = p
    apply Prod.ext
    · dsimp [tiltedTorusPeriodMap]
      simpa [mul_comm] using ha.symm
    · dsimp [tiltedTorusPeriodMap]
      simpa [mul_comm] using hb.symm
  haveI : Finite residues.range := Subtype.finite
  have hfinite : residues.ker.FiniteIndex := AddSubgroup.finiteIndex_ker residues
  letI : residues.ker.FiniteIndex := hfinite
  exact AddSubgroup.finiteIndex_of_le hker

/-- The `n × n` rectangular tilted torus, with winding offsets `Θ₁, Θ₂`, is an instance of the
generic finite transverse quotient carrier. -/
noncomputable def tiltedTorusQuotientCarrier (n Θ₁ Θ₂ : ℕ+) : FiniteTransverseQuotient where
  periods := tiltedTorusPeriodSubgroup n
  finiteIndex := tiltedTorusPeriodSubgroup_finiteIndex n
  heightOffset := tiltedTorusHeightOffset n Θ₁ Θ₂

/-- The first standard period lifts to `(n,0,-Θ₁)`. -/
theorem tiltedTorusQuotientCarrier_firstPeriod (n Θ₁ Θ₂ : ℕ+) :
    quotientPhysicalPeriod (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      (tiltedTorusPeriodClass n (1, 0)) =
        (((n : ℕ) : ℤ), 0, -((Θ₁ : ℕ) : ℤ)) := by
  change quotientPhysicalPeriod
      ({ periods := tiltedTorusPeriodSubgroup n,
         finiteIndex := tiltedTorusPeriodSubgroup_finiteIndex n,
         heightOffset := tiltedTorusHeightOffset n Θ₁ Θ₂ } : FiniteTransverseQuotient)
      (tiltedTorusPeriodClass n (1, 0)) = _
  simp only [quotientPhysicalPeriod]
  rw [tiltedTorusHeightOffset_apply]
  simp [tiltedTorusOffsetSource, tiltedTorusPeriodClass, tiltedTorusPeriodMap]

/-- The second standard period lifts to `(0,n,-Θ₂)`. -/
theorem tiltedTorusQuotientCarrier_secondPeriod (n Θ₁ Θ₂ : ℕ+) :
    quotientPhysicalPeriod (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      (tiltedTorusPeriodClass n (0, 1)) =
        (0, ((n : ℕ) : ℤ), -((Θ₂ : ℕ) : ℤ)) := by
  change quotientPhysicalPeriod
      ({ periods := tiltedTorusPeriodSubgroup n,
         finiteIndex := tiltedTorusPeriodSubgroup_finiteIndex n,
         heightOffset := tiltedTorusHeightOffset n Θ₁ Θ₂ } : FiniteTransverseQuotient)
      (tiltedTorusPeriodClass n (0, 1)) = _
  simp only [quotientPhysicalPeriod]
  rw [tiltedTorusHeightOffset_apply]
  simp [tiltedTorusOffsetSource, tiltedTorusPeriodClass, tiltedTorusPeriodMap]

end TiltedIsing.Impl.Tetris

end
