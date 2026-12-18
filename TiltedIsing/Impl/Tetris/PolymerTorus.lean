-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.PolymerFactorization
public import TiltedIsing.Impl.Tetris.Reconstruction

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- A representative square for a vertex of the square torus
(Lemma 2.11 [`lem:polymer-factorization`]). -/
def torusSquareRepresentative (n : ℕ+) (p : Fin n × Fin n) : Square :=
  ((p.1.val : ℕ), (p.2.val : ℕ))

/-- The positively oriented horizontal or vertical edge represented at a torus vertex. At a
fundamental-domain seam the second endpoint is kept in the covering lattice
(Lemma 2.11 [`lem:polymer-factorization`]). -/
def torusPositiveEdge {n : ℕ+} (p : Fin n × Fin n) (axis : Fin 2) : Square × Square :=
  let x := torusSquareRepresentative n p
  if axis.val = 0 then (x, (x.1 + 1, x.2)) else (x, (x.1, x.2 + 1))

private theorem polymerTorus_sqStarAdj_symm {x y : Square} (hxy : SqStarAdj x y) :
    SqStarAdj y x := by
  rcases hxy with ⟨hne, hd⟩
  refine ⟨hne.symm, ?_⟩
  rw [show y.1 - x.1 = -(x.1 - y.1) by omega,
    show y.2 - x.2 = -(x.2 - y.2) by omega, Int.natAbs_neg, Int.natAbs_neg]
  exact hd

private theorem polymerTorus_sqAdj_to_sqStarAdj {x y : Square} (hxy : SqAdj x y) :
    SqStarAdj x y := by
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  have hdist : Int.natAbs (x₁ - y₁) + Int.natAbs (x₂ - y₂) = 1 := hxy
  have hne : (x₁, x₂) ≠ (y₁, y₂) := by
    intro heq
    injection heq with hx hy
    subst y₁
    subst y₂
    norm_num at hdist
  refine ⟨hne, ?_⟩
  change max (Int.natAbs (x₁ - y₁)) (Int.natAbs (x₂ - y₂)) = 1
  omega

private theorem polymerTorus_combine_eq_on_support {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Set Square) (I : Fin k → Cube → Bool)
    (hsep : TorusPairwiseSeparatedSupports D) {i : Fin k} {c : Cube}
    (hc : D i (squareOfCube c)) : combineTorusPatches h D I c = I i c := by
  classical
  unfold combineTorusPatches
  by_cases he : ∃ j, D j (squareOfCube c)
  · simp only [dif_pos he]
    have hj : D (Classical.choose he) (squareOfCube c) := Classical.choose_spec he
    have hi : Classical.choose he = i := by
      by_contra hne
      exact hsep (Classical.choose he) i hne (squareOfCube c) hj
        (squareOfCube c) hc (Or.inl rfl)
    rw [hi]
  · exact False.elim (he ⟨i, hc⟩)

private theorem polymerTorusModification_eq_reference {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {I : Cube → Bool} {h : Square → ℤ} {D : Set Square}
    (hI : IsTorusModification n Θ₁ Θ₂ M I h D) {c : Cube}
    (hc : squareOfCube c ∉ D) : I c = sosSpin h c := by
  have hnot : squareOfCube c ∉ PlaneDiffSupport I h := by
    rw [hI.2.2.2]
    exact hc
  exact eq_sosSpin_of_not_mem_diffSupport hnot

/-- The finite torus excess associated with a periodic defect support. It counts dot excess on
one representative of each square and twice the minimum arrow multiplicity on each incident
torus edge (§2.2 [`sec:enumeration`]). -/
noncomputable def torusPreimageExcessOn (n : ℕ+) (σ : Cube → Bool) (D : Set Square) : ℕ := by
  classical
  exact
    (∑ p : Fin n × Fin n,
      if torusSquareRepresentative n p ∈ D then
        dots σ (torusSquareRepresentative n p) - 1 else 0) +
    2 * (∑ p : Fin n × Fin n, ∑ axis : Fin 2,
      if (torusPositiveEdge p axis).1 ∈ D ∨ (torusPositiveEdge p axis).2 ∈ D then
        arrMin σ (torusPositiveEdge p axis) else 0)

/-- The dot-and-arrow energy per transverse torus cell. A vertical face contributes one dot;
each positive horizontal edge orbit contributes the reference height-gradient magnitude and
twice the common opposite-arrow multiplicity (§2.2 [`sec:enumeration`]). -/
noncomputable def torusOrbitEnergy (n : ℕ+) (h : Square → ℤ) (σ : Cube → Bool) : ℕ :=
  (∑ p : Fin n × Fin n, dots σ (torusSquareRepresentative n p)) +
    ∑ p : Fin n × Fin n, ∑ axis : Fin 2,
      ((h (torusPositiveEdge p axis).2 - h (torusPositiveEdge p axis).1).natAbs +
        2 * arrMin σ (torusPositiveEdge p axis))

private theorem torusConfig_hasVerticalEnds {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {σ : Cube → Bool} (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
    HasVerticalEnds σ := by
  intro x
  change HasEnds (fiber 2 σ (x.1, x.2, 0))
  exact hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ hσ 2 (x.1, x.2, 0)

private theorem torusConfig_dots_pos {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {σ : Cube → Bool} (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (x : Square) : 1 ≤ dots σ x := by
  have hxEnds := torusConfig_hasVerticalEnds hσ x
  obtain ⟨z, hz⟩ := exists_dotLevel_of_hasEnds σ x hxEnds
  have hncard : 0 < (dotLevels σ x).ncard :=
    (Set.ncard_pos (dotLevels_finite hxEnds)).2 ⟨z, hz⟩
  exact Nat.succ_le_of_lt hncard

private theorem arrMin_sosSpin_zero (h : Square → ℤ) (x y : Square) :
    arrMin (sosSpin h) (x, y) = 0 := by
  by_cases hxy : h x ≤ h y
  · have hempty : arrowLevels (sosSpin h) y x = ∅ := by
      ext z
      simp only [arrowLevels, Set.mem_setOf_eq, Set.mem_empty_iff_false]
      constructor
      · rintro ⟨hy, hx⟩
        have hy' : ¬ z < h y := by
          simpa [column, fiber, setCubeCoord, sosSpin] using hy
        have hx' : z < h x := by
          simpa [column, fiber, setCubeCoord, sosSpin] using hx
        omega
      · intro hfalse
        contradiction
    simp [arrMin, arrows, hempty]
  · have hyx : h y ≤ h x := le_of_lt (lt_of_not_ge hxy)
    have hempty : arrowLevels (sosSpin h) x y = ∅ := by
      ext z
      simp only [arrowLevels, Set.mem_setOf_eq, Set.mem_empty_iff_false]
      constructor
      · rintro ⟨hx, hy⟩
        have hx' : ¬ z < h x := by
          simpa [column, fiber, setCubeCoord, sosSpin] using hx
        have hy' : z < h y := by
          simpa [column, fiber, setCubeCoord, sosSpin] using hy
        omega
      · intro hfalse
        contradiction
    simp [arrMin, arrows, hempty]

private theorem column_eq_sosSpin_of_not_torusSupport {h : Square → ℤ}
    {σ : Cube → Bool} {D : Set Square}
    (hsupport : PlaneDiffSupport σ h = D) {x : Square} (hx : x ∉ D) :
    column σ x = column (sosSpin h) x := by
  have hnot : x ∉ PlaneDiffSupport σ h := by rw [hsupport]; exact hx
  have hneq : ¬ column σ x ≠ column (sosSpin h) x := by
    simpa [PlaneDiffSupport] using hnot
  exact not_ne_iff.mp hneq

/-- The finite excess on a torus is the difference of the per-orbit dot-and-arrow energies.
The statement uses the positive-addition form to avoid an implicit natural-subtraction
well-definedness premise. Its edge terms retain both directions and loops by their positive
orbit labels, as in §2.2 [`sec:enumeration`].

* `n`, `Θ₁`, `Θ₂`, and `M` specify the tilted-torus carrier.
* `h` is the reference height, `σ` is its admissible torus modification, and `D` is exactly its
  changed-column support.
* The conclusion states that the torus per-orbit energy of `σ` is the reference per-orbit energy
  plus `torusPreimageExcessOn n σ D`.
* `torusOrbitEnergy` counts the vertical dots and, on every positive horizontal edge orbit, the
  reference height-gradient magnitude plus twice the common arrow multiplicity.
-/
theorem torusPreimageExcessOn_eq_torusOrbitEnergy_add
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (h : Square → ℤ) (σ : Cube → Bool) (D : Set Square)
    (hσ : IsTorusModification n Θ₁ Θ₂ M σ h D) :
    torusOrbitEnergy n h σ = torusOrbitEnergy n h (sosSpin h) +
      torusPreimageExcessOn n σ D := by
  classical
  have hdot (p : Fin n × Fin n) :
      dots σ (torusSquareRepresentative n p) =
        dots (sosSpin h) (torusSquareRepresentative n p) +
          (if torusSquareRepresentative n p ∈ D then
            dots σ (torusSquareRepresentative n p) - 1 else 0) := by
    let x := torusSquareRepresentative n p
    by_cases hx : x ∈ D
    · have hpos := torusConfig_dots_pos hσ.1 x
      rw [dots_sosSpin]
      rw [if_pos hx]
      calc
        dots σ x = (dots σ x - 1) + 1 := (Nat.sub_add_cancel hpos).symm
        _ = 1 + (dots σ x - 1) := Nat.add_comm _ _
    · have hcol := column_eq_sosSpin_of_not_torusSupport hσ.2.2.2 hx
      have hsame : dots σ x = dots (sosSpin h) x := by
        unfold dots dotLevels
        rw [hcol]
      rw [hsame, dots_sosSpin]
      simp [hx]
  have hdotSum :
      (∑ p : Fin n × Fin n, dots σ (torusSquareRepresentative n p)) =
        (∑ p : Fin n × Fin n, dots (sosSpin h) (torusSquareRepresentative n p)) +
          ∑ p : Fin n × Fin n,
            (if torusSquareRepresentative n p ∈ D then
              dots σ (torusSquareRepresentative n p) - 1 else 0) := by
    calc
      _ = ∑ p : Fin n × Fin n,
          (dots (sosSpin h) (torusSquareRepresentative n p) +
            (if torusSquareRepresentative n p ∈ D then
              dots σ (torusSquareRepresentative n p) - 1 else 0)) := by
            apply Finset.sum_congr rfl
            intro p _
            exact hdot p
      _ = _ := Finset.sum_add_distrib
  have hedge (p : Fin n × Fin n) (axis : Fin 2) :
      (h (torusPositiveEdge p axis).2 - h (torusPositiveEdge p axis).1).natAbs +
          2 * arrMin σ (torusPositiveEdge p axis) =
        ((h (torusPositiveEdge p axis).2 - h (torusPositiveEdge p axis).1).natAbs +
          2 * arrMin (sosSpin h) (torusPositiveEdge p axis)) +
          2 * (if (torusPositiveEdge p axis).1 ∈ D ∨
              (torusPositiveEdge p axis).2 ∈ D then
            arrMin σ (torusPositiveEdge p axis) else 0) := by
    let e := torusPositiveEdge p axis
    have hbaseMin := arrMin_sosSpin_zero h e.1 e.2
    by_cases ht : e.1 ∈ D ∨ e.2 ∈ D
    · simp [e, ht, hbaseMin]
    · have hx : e.1 ∉ D := fun hx => ht (Or.inl hx)
      have hy : e.2 ∉ D := fun hy => ht (Or.inr hy)
      have hcolx := column_eq_sosSpin_of_not_torusSupport hσ.2.2.2 hx
      have hcoly := column_eq_sosSpin_of_not_torusSupport hσ.2.2.2 hy
      have harxy : arrows σ e.1 e.2 = arrows (sosSpin h) e.1 e.2 := by
        unfold arrows arrowLevels
        congr 1
        ext z
        rw [hcolx, hcoly]
      have haryx : arrows σ e.2 e.1 = arrows (sosSpin h) e.2 e.1 := by
        unfold arrows arrowLevels
        congr 1
        ext z
        rw [hcoly, hcolx]
      have hmin : arrMin σ e = arrMin (sosSpin h) e := by
        simp [arrMin, harxy, haryx]
      simp [e, ht, hbaseMin, hmin]
  have hedgeSum :
      (∑ p : Fin n × Fin n, ∑ axis : Fin 2,
        ((h (torusPositiveEdge p axis).2 - h (torusPositiveEdge p axis).1).natAbs +
          2 * arrMin σ (torusPositiveEdge p axis))) =
        (∑ p : Fin n × Fin n, ∑ axis : Fin 2,
          ((h (torusPositiveEdge p axis).2 - h (torusPositiveEdge p axis).1).natAbs +
            2 * arrMin (sosSpin h) (torusPositiveEdge p axis))) +
          2 * (∑ p : Fin n × Fin n, ∑ axis : Fin 2,
            if (torusPositiveEdge p axis).1 ∈ D ∨
                (torusPositiveEdge p axis).2 ∈ D then
              arrMin σ (torusPositiveEdge p axis) else 0) := by
    let A : (Fin n × Fin n) → Fin 2 → ℕ := fun p axis =>
      (h (torusPositiveEdge p axis).2 - h (torusPositiveEdge p axis).1).natAbs +
        2 * arrMin (sosSpin h) (torusPositiveEdge p axis)
    let F : (Fin n × Fin n) → Fin 2 → ℕ := fun p axis =>
      if (torusPositiveEdge p axis).1 ∈ D ∨ (torusPositiveEdge p axis).2 ∈ D then
        arrMin σ (torusPositiveEdge p axis) else 0
    have hterm (p : Fin n × Fin n) (axis : Fin 2) :
        (h (torusPositiveEdge p axis).2 - h (torusPositiveEdge p axis).1).natAbs +
            2 * arrMin σ (torusPositiveEdge p axis) = A p axis + 2 * F p axis := by
      simpa [A, F] using hedge p axis
    have hsplit :
        (∑ p : Fin n × Fin n, ∑ axis : Fin 2, (A p axis + 2 * F p axis)) =
          (∑ p : Fin n × Fin n, ∑ axis : Fin 2, A p axis) +
            ∑ p : Fin n × Fin n, ∑ axis : Fin 2, 2 * F p axis := by
      calc
        _ = ∑ p : Fin n × Fin n,
            ((∑ axis : Fin 2, A p axis) + (∑ axis : Fin 2, 2 * F p axis)) := by
              apply Finset.sum_congr rfl
              intro p _
              exact Finset.sum_add_distrib
        _ = _ := Finset.sum_add_distrib
    have hmul :
        (∑ p : Fin n × Fin n, ∑ axis : Fin 2, 2 * F p axis) =
          2 * (∑ p : Fin n × Fin n, ∑ axis : Fin 2, F p axis) := by
      calc
        _ = ∑ p : Fin n × Fin n, 2 * (∑ axis : Fin 2, F p axis) := by
              apply Finset.sum_congr rfl
              intro p _
              exact (Finset.mul_sum Finset.univ (fun axis : Fin 2 => F p axis) (2 : ℕ)).symm
        _ = _ := (Finset.mul_sum Finset.univ
          (fun p : Fin n × Fin n => ∑ axis : Fin 2, F p axis) (2 : ℕ)).symm
    calc
      _ = ∑ p : Fin n × Fin n, ∑ axis : Fin 2, (A p axis + 2 * F p axis) := by
            apply Finset.sum_congr rfl
            intro p _
            apply Finset.sum_congr rfl
            intro axis _
            exact hterm p axis
      _ = (∑ p : Fin n × Fin n, ∑ axis : Fin 2, A p axis) +
            ∑ p : Fin n × Fin n, ∑ axis : Fin 2, 2 * F p axis := hsplit
      _ = _ := congrArg
        (fun t : ℕ => (∑ p : Fin n × Fin n, ∑ axis : Fin 2, A p axis) + t) hmul
  unfold torusOrbitEnergy torusPreimageExcessOn
  rw [hdotSum, hedgeSum]
  ring

private theorem torusPositiveEdge_adj {n : ℕ+} (p : Fin n × Fin n) (axis : Fin 2) :
    SqAdj (torusPositiveEdge p axis).1 (torusPositiveEdge p axis).2 := by
  fin_cases axis <;> simp [torusPositiveEdge, torusSquareRepresentative, SqAdj]

private abbrev TorusEnergyCell (n : ℕ+) := Fin (n : ℕ) × Fin (n : ℕ)

private abbrev TorusEnergyIndex (n : ℕ+) := TorusEnergyCell n × Fin 3

private def torusEnergyCube {n : ℕ+} (p : TorusEnergyCell n) (z : ℤ) : Cube :=
  ((p.1.val : ℤ), (p.2.val : ℤ), z)

private def torusEnergyCellPositions {n : ℕ+} (σ : Cube → Bool)
    (p : TorusEnergyCell n) (axis : Fin 3) : Set ℤ :=
  {z | σ (torusEnergyCube p z) ≠
    σ (torusEnergyCube p z + TiltedIsing.unitVec axis)}

private def torusEnergyCellBonds {n : ℕ+} (σ : Cube → Bool)
    (p : TorusEnergyCell n) (axis : Fin 3) : Set Bond :=
  (fun z => (torusEnergyCube p z, axis)) '' torusEnergyCellPositions σ p axis

private def torusEnergyBondSet {n : ℕ+} (σ : Cube → Bool)
    (q : TorusEnergyIndex n) : Set Bond :=
  torusEnergyCellBonds σ q.1 q.2

private def torusEnergyBonds (n : ℕ+) (σ : Cube → Bool) : Set Bond :=
  {b | 0 ≤ b.1.1 ∧ b.1.1 < ((n : ℕ) : ℤ) ∧
    0 ≤ b.1.2.1 ∧ b.1.2.1 < ((n : ℕ) : ℤ) ∧ b ∈ disagreementBonds σ}

private theorem torusEnergyBonds_eq_iUnion (n : ℕ+) (σ : Cube → Bool) :
    torusEnergyBonds n σ = ⋃ q : TorusEnergyIndex n, torusEnergyBondSet σ q := by
  classical
  ext b
  constructor
  · intro hb
    rcases b with ⟨⟨x, y, z⟩, axis⟩
    rcases hb with ⟨hx0, hxn, hy0, hyn, hdis⟩
    have hn : (n : ℕ) ≠ 0 := Nat.ne_of_gt n.pos
    let a : Fin (n : ℕ) := ⟨x.toNat, by
      have hlt := (Int.toNat_lt_of_ne_zero hn).2 hxn
      simpa using hlt⟩
    let c : Fin (n : ℕ) := ⟨y.toNat, by
      have hlt := (Int.toNat_lt_of_ne_zero hn).2 hyn
      simpa using hlt⟩
    have hxa : (a.val : ℤ) = x := by simp [a, Int.toNat_of_nonneg hx0]
    have hyc : (c.val : ℤ) = y := by simp [c, Int.toNat_of_nonneg hy0]
    refine Set.mem_iUnion.mpr ⟨((a, c), axis), ?_⟩
    rw [torusEnergyBondSet, torusEnergyCellBonds, Set.mem_image]
    refine ⟨z, ?_, ?_⟩
    · change σ (torusEnergyCube (a, c) z) ≠
        σ (torusEnergyCube (a, c) z + TiltedIsing.unitVec axis)
      have hcoord : torusEnergyCube (a, c) z = (x, y, z) := by
        simp [torusEnergyCube, hxa, hyc]
      rw [hcoord]
      exact hdis
    · apply Prod.ext
      · apply Prod.ext
        · simp [torusEnergyCube, hxa]
        · apply Prod.ext <;> simp [torusEnergyCube, hyc]
      · rfl
  · intro hb
    rcases Set.mem_iUnion.mp hb with ⟨q, hb⟩
    rcases q with ⟨p, axis⟩
    rcases p with ⟨a, c⟩
    simp only [torusEnergyBondSet, torusEnergyCellBonds, Set.mem_image] at hb
    rcases hb with ⟨z, hz, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change 0 ≤ (a.val : ℤ)
      exact_mod_cast Nat.zero_le a.val
    · change ((a.val : ℕ) : ℤ) < ((n : ℕ) : ℤ)
      exact_mod_cast a.isLt
    · change 0 ≤ (c.val : ℤ)
      exact_mod_cast Nat.zero_le c.val
    · change ((c.val : ℕ) : ℤ) < ((n : ℕ) : ℤ)
      exact_mod_cast c.isLt
    · simpa [disagreementBonds, torusEnergyCellPositions, torusEnergyCube] using hz

private theorem torusEnergyBondSet_pairwiseDisjoint (n : ℕ+) (σ : Cube → Bool) :
    Pairwise (Function.onFun Disjoint (torusEnergyBondSet σ : TorusEnergyIndex n → Set Bond)) := by
  classical
  intro q q' hne
  refine Set.disjoint_left.mpr ?_
  intro b hb hb'
  rcases q with ⟨p, axis⟩
  rcases q' with ⟨p', axis'⟩
  simp only [torusEnergyBondSet, torusEnergyCellBonds, Set.mem_image] at hb hb'
  rcases hb with ⟨z, _, hleft⟩
  rcases hb' with ⟨z', _, hright⟩
  have heq : (torusEnergyCube p z, axis) = (torusEnergyCube p' z', axis') :=
    hleft.trans hright.symm
  have haxis : axis = axis' := congrArg Prod.snd heq
  have hcube : torusEnergyCube p z = torusEnergyCube p' z' :=
    congrArg Prod.fst heq
  have hp₁ : p.1 = p'.1 := by
    apply Fin.ext
    have hval : (p.1.val : ℤ) = (p'.1.val : ℤ) := by
      simpa [torusEnergyCube] using congrArg (fun c : Cube => c.1) hcube
    exact_mod_cast hval
  have hp₂ : p.2 = p'.2 := by
    apply Fin.ext
    have hval : (p.2.val : ℤ) = (p'.2.val : ℤ) := by
      simpa [torusEnergyCube] using congrArg (fun c : Cube => c.2.1) hcube
    exact_mod_cast hval
  apply hne
  exact Prod.ext (Prod.ext hp₁ hp₂) haxis

private theorem torusEnergyCellPositions_zero {n : ℕ+} (σ : Cube → Bool)
    (p : TorusEnergyCell n) :
    torusEnergyCellPositions σ p 0 =
      arrowLevels σ (torusSquareRepresentative n p)
          ((torusSquareRepresentative n p).1 + 1, (torusSquareRepresentative n p).2) ∪
        arrowLevels σ ((torusSquareRepresentative n p).1 + 1,
          (torusSquareRepresentative n p).2) (torusSquareRepresentative n p) := by
  let x := torusSquareRepresentative n p
  ext z
  change (σ (torusEnergyCube p z) ≠
    σ (torusEnergyCube p z + TiltedIsing.unitVec 0)) ↔
    z ∈ arrowLevels σ x (x.1 + 1, x.2) ∪ arrowLevels σ (x.1 + 1, x.2) x
  have hcolLeft : column σ x z = σ (torusEnergyCube p z) := by
    simp [column, fiber, setCubeCoord, torusEnergyCube, x, torusSquareRepresentative]
  have hcolRight : column σ (x.1 + 1, x.2) z =
      σ (torusEnergyCube p z + TiltedIsing.unitVec 0) := by
    simp [column, fiber, setCubeCoord, torusEnergyCube, x,
      torusSquareRepresentative, TiltedIsing.unitVec, Prod.add_def]
  simp only [Set.mem_union, arrowLevels, Set.mem_setOf_eq]
  rw [hcolLeft, hcolRight]
  cases hx : σ (torusEnergyCube p z) <;>
    cases hy : σ (torusEnergyCube p z + TiltedIsing.unitVec 0) <;> simp [hx, hy]

private theorem torusEnergyCellPositions_one {n : ℕ+} (σ : Cube → Bool)
    (p : TorusEnergyCell n) :
    torusEnergyCellPositions σ p 1 =
      arrowLevels σ (torusSquareRepresentative n p)
          ((torusSquareRepresentative n p).1, (torusSquareRepresentative n p).2 + 1) ∪
        arrowLevels σ ((torusSquareRepresentative n p).1,
          (torusSquareRepresentative n p).2 + 1) (torusSquareRepresentative n p) := by
  let x := torusSquareRepresentative n p
  ext z
  change (σ (torusEnergyCube p z) ≠
    σ (torusEnergyCube p z + TiltedIsing.unitVec 1)) ↔
    z ∈ arrowLevels σ x (x.1, x.2 + 1) ∪ arrowLevels σ (x.1, x.2 + 1) x
  have hcolLeft : column σ x z = σ (torusEnergyCube p z) := by
    simp [column, fiber, setCubeCoord, torusEnergyCube, x, torusSquareRepresentative]
  have hcolRight : column σ (x.1, x.2 + 1) z =
      σ (torusEnergyCube p z + TiltedIsing.unitVec 1) := by
    simp [column, fiber, setCubeCoord, torusEnergyCube, x,
      torusSquareRepresentative, TiltedIsing.unitVec, Prod.add_def]
  simp only [Set.mem_union, arrowLevels, Set.mem_setOf_eq]
  rw [hcolLeft, hcolRight]
  cases hx : σ (torusEnergyCube p z) <;>
    cases hy : σ (torusEnergyCube p z + TiltedIsing.unitVec 1) <;> simp [hx, hy]

private theorem torusEnergyCellPositions_two {n : ℕ+} (σ : Cube → Bool)
    (p : TorusEnergyCell n) :
    torusEnergyCellPositions σ p 2 = dotLevels σ (torusSquareRepresentative n p) := by
  let x := torusSquareRepresentative n p
  ext z
  change (σ (torusEnergyCube p z) ≠
    σ (torusEnergyCube p z + TiltedIsing.unitVec 2)) ↔ z ∈ dotLevels σ x
  simp [torusEnergyCube, torusSquareRepresentative, x, TiltedIsing.unitVec,
    Prod.add_def, dotLevels, column, fiber, setCubeCoord]

private theorem torusEnergyCellPositions_finite {n : ℕ+} {σ : Cube → Bool}
    (hends : HasVerticalEnds σ) (p : TorusEnergyCell n) (axis : Fin 3) :
    (torusEnergyCellPositions σ p axis).Finite := by
  let x := torusSquareRepresentative n p
  fin_cases axis
  · change (torusEnergyCellPositions σ p 0).Finite
    rw [torusEnergyCellPositions_zero]
    exact (arrowLevels_finite (hends x) (hends (x.1 + 1, x.2))).union
      (arrowLevels_finite (hends (x.1 + 1, x.2)) (hends x))
  · change (torusEnergyCellPositions σ p 1).Finite
    rw [torusEnergyCellPositions_one]
    exact (arrowLevels_finite (hends x) (hends (x.1, x.2 + 1))).union
      (arrowLevels_finite (hends (x.1, x.2 + 1)) (hends x))
  · change (torusEnergyCellPositions σ p 2).Finite
    rw [torusEnergyCellPositions_two]
    exact dotLevels_finite (hends x)

private theorem torusEnergyCellBonds_finite {n : ℕ+} {σ : Cube → Bool}
    (hends : HasVerticalEnds σ) (p : TorusEnergyCell n) (axis : Fin 3) :
    (torusEnergyCellBonds σ p axis).Finite := by
  exact (torusEnergyCellPositions_finite hends p axis).image
    (fun z => (torusEnergyCube p z, axis))

private theorem torusEnergyCellBonds_ncard {n : ℕ+} {σ : Cube → Bool}
    (hends : HasVerticalEnds σ) (p : TorusEnergyCell n) (axis : Fin 3) :
    (torusEnergyCellBonds σ p axis).ncard =
      if axis.val = 2 then dots σ (torusSquareRepresentative n p) else
        arrows σ (torusSquareRepresentative n p)
          (if axis.val = 0 then
            ((torusSquareRepresentative n p).1 + 1, (torusSquareRepresentative n p).2)
          else ((torusSquareRepresentative n p).1, (torusSquareRepresentative n p).2 + 1)) +
        arrows σ
          (if axis.val = 0 then
            ((torusSquareRepresentative n p).1 + 1, (torusSquareRepresentative n p).2)
          else ((torusSquareRepresentative n p).1, (torusSquareRepresentative n p).2 + 1))
          (torusSquareRepresentative n p) := by
  classical
  let x := torusSquareRepresentative n p
  have hidx (axis : Fin 3) :
      Function.Injective (fun z : ℤ => (torusEnergyCube p z, axis)) := by
    intro z z' heq
    exact congrArg (fun b : Bond => b.1.2.2) heq
  fin_cases axis
  · have hset := torusEnergyCellPositions_zero σ p
    have hdisj : Disjoint (arrowLevels σ x (x.1 + 1, x.2))
        (arrowLevels σ (x.1 + 1, x.2) x) := by
      apply Set.disjoint_left.mpr
      intro z hz hz'
      simp only [arrowLevels, Set.mem_setOf_eq] at hz hz'
      rcases hz with ⟨_, hright⟩
      rcases hz' with ⟨hleft, _⟩
      simp_all
    change (torusEnergyCellBonds σ p 0).ncard =
      arrows σ x (x.1 + 1, x.2) + arrows σ (x.1 + 1, x.2) x
    rw [torusEnergyCellBonds, Set.ncard_image_of_injective _ (hidx 0), hset,
      Set.ncard_union_eq hdisj (arrowLevels_finite (hends x) (hends (x.1 + 1, x.2)))
        (arrowLevels_finite (hends (x.1 + 1, x.2)) (hends x))]
    simp [arrows, x, torusSquareRepresentative]
  · have hset := torusEnergyCellPositions_one σ p
    have hdisj : Disjoint (arrowLevels σ x (x.1, x.2 + 1))
        (arrowLevels σ (x.1, x.2 + 1) x) := by
      apply Set.disjoint_left.mpr
      intro z hz hz'
      simp only [arrowLevels, Set.mem_setOf_eq] at hz hz'
      rcases hz with ⟨_, hright⟩
      rcases hz' with ⟨hleft, _⟩
      simp_all
    change (torusEnergyCellBonds σ p 1).ncard =
      arrows σ x (x.1, x.2 + 1) + arrows σ (x.1, x.2 + 1) x
    rw [torusEnergyCellBonds, Set.ncard_image_of_injective _ (hidx 1), hset,
      Set.ncard_union_eq hdisj (arrowLevels_finite (hends x) (hends (x.1, x.2 + 1)))
        (arrowLevels_finite (hends (x.1, x.2 + 1)) (hends x))]
    simp [arrows, x, torusSquareRepresentative]
  · have hset := torusEnergyCellPositions_two σ p
    change (torusEnergyCellBonds σ p 2).ncard = dots σ x
    rw [torusEnergyCellBonds, Set.ncard_image_of_injective _ (hidx 2), hset]
    rfl

private theorem torusEnergyBonds_ncard_eq_dotArrowSums {n : ℕ+} {σ : Cube → Bool}
    (hends : HasVerticalEnds σ) :
    (torusEnergyBonds n σ).ncard =
      (∑ p : TorusEnergyCell n, dots σ (torusSquareRepresentative n p)) +
        ∑ p : TorusEnergyCell n, ∑ axis : Fin 2,
          (arrows σ (torusPositiveEdge p axis).1 (torusPositiveEdge p axis).2 +
            arrows σ (torusPositiveEdge p axis).2 (torusPositiveEdge p axis).1) := by
  classical
  rw [torusEnergyBonds_eq_iUnion]
  calc
    (⋃ q : TorusEnergyIndex n, torusEnergyBondSet σ q).ncard =
        ∑ᶠ q : TorusEnergyIndex n, (torusEnergyBondSet σ q).ncard :=
      Set.ncard_iUnion_of_finite
        (fun q => torusEnergyCellBonds_finite hends q.1 q.2)
        (torusEnergyBondSet_pairwiseDisjoint n σ)
    _ = (∑ p : TorusEnergyCell n, dots σ (torusSquareRepresentative n p)) +
        ∑ p : TorusEnergyCell n, ∑ axis : Fin 2,
          (arrows σ (torusPositiveEdge p axis).1 (torusPositiveEdge p axis).2 +
            arrows σ (torusPositiveEdge p axis).2 (torusPositiveEdge p axis).1) := by
      simp only [finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
      simp only [torusEnergyBondSet]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y hy
      let p : TorusEnergyCell n := (x, y)
      rw [Fin.sum_univ_three]
      rw [torusEnergyCellBonds_ncard hends p 0,
        torusEnergyCellBonds_ncard hends p 1,
        torusEnergyCellBonds_ncard hends p 2, Fin.sum_univ_two]
      simp [torusPositiveEdge, torusSquareRepresentative, p]
      omega

private theorem isingEnergy_eq_torusDotArrowEnergy (n : ℕ+) (σ : Cube → Bool)
    (hends : HasVerticalEnds σ) :
    TiltedIsing.isingEnergy n σ =
      (∑ p : Fin n × Fin n, dots σ (torusSquareRepresentative n p)) +
        ∑ p : Fin n × Fin n, ∑ axis : Fin 2,
          (arrows σ (torusPositiveEdge p axis).1 (torusPositiveEdge p axis).2 +
            arrows σ (torusPositiveEdge p axis).2 (torusPositiveEdge p axis).1) := by
  have henergy : TiltedIsing.isingEnergy n σ = (torusEnergyBonds n σ).ncard := by
    unfold TiltedIsing.isingEnergy torusEnergyBonds disagreementBonds
    rfl
  rw [henergy]
  exact torusEnergyBonds_ncard_eq_dotArrowSums hends

private def torusPositiveTrueSites (ω : ℤ → Bool) : Set ℤ :=
  {z | 0 ≤ z ∧ ω z = true}

private def torusNegativeFalseSites (ω : ℤ → Bool) : Set ℤ :=
  {z | z < 0 ∧ ω z = false}

private theorem torusBool_le_ne_false_true {a b : Bool} (hle : a ≤ b) (hne : a ≠ b) :
    a = false ∧ b = true := by
  cases a with
  | false => cases b <;> simp_all
  | true => cases b with
    | false => exact False.elim ((by decide : ¬ (true : Bool) ≤ false) hle)
    | true => simp_all

private theorem torusOrderedChargeGap (ω ν : ℤ → Bool) (hω : HasEnds ω)
    (hν : HasEnds ν) (hord : ∀ z, ω z ≤ ν z) :
    charge ν - charge ω = {z | ω z ≠ ν z}.ncard := by
  classical
  let dp : Set ℤ := {z | 0 ≤ z ∧ ω z ≠ ν z}
  let dn : Set ℤ := {z | z < 0 ∧ ω z ≠ ν z}
  have hpSub : torusPositiveTrueSites ω ⊆ torusPositiveTrueSites ν := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hv := hord z
    rw [hz.2] at hv
    exact le_antisymm (Bool.le_true _) hv
  have hnSub : torusNegativeFalseSites ν ⊆ torusNegativeFalseSites ω := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hv := hord z
    rw [hz.2] at hv
    exact le_antisymm hv (Bool.false_le _)
  have hpFin : (torusPositiveTrueSites ν).Finite := by
    rcases hν with ⟨⟨L, hL⟩, ⟨R, hR⟩⟩
    apply (Set.finite_Icc 0 R).subset
    intro z hz
    change 0 ≤ z ∧ z ≤ R
    refine ⟨hz.1, ?_⟩
    have hzR : z < R := by
      by_contra hnot
      have hRz : R ≤ z := le_of_not_gt hnot
      have hfalse := hR z hRz
      rw [hz.2] at hfalse
      cases hfalse
    exact le_of_lt hzR
  have hnFin : (torusNegativeFalseSites ω).Finite := by
    rcases hω with ⟨⟨L, hL⟩, ⟨R, hR⟩⟩
    apply (Set.finite_Icc L 0).subset
    intro z hz
    change L ≤ z ∧ z ≤ 0
    refine ⟨?_, le_of_lt hz.1⟩
    by_contra hn
    have hzl : z < L := by omega
    have htrue := hL z hzl
    rw [hz.2] at htrue
    cases htrue
  have hpDiff : torusPositiveTrueSites ν \ torusPositiveTrueSites ω = dp := by
    ext z
    simp only [Set.mem_sdiff, torusPositiveTrueSites, dp, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨hz, hνz⟩, hωz⟩
      refine ⟨hz, ?_⟩
      intro heq
      exact hωz ⟨hz, heq.trans hνz⟩
    · rintro ⟨hz, hdis⟩
      refine ⟨⟨hz, ?_⟩, ?_⟩
      · exact (torusBool_le_ne_false_true (hord z) hdis).2
      · intro htrue
        exact hdis (htrue.2.trans (torusBool_le_ne_false_true (hord z) hdis).2.symm)
  have hnDiff : torusNegativeFalseSites ω \ torusNegativeFalseSites ν = dn := by
    ext z
    simp only [Set.mem_sdiff, torusNegativeFalseSites, dn, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨hz, hωz⟩, hνz⟩
      refine ⟨hz, ?_⟩
      intro heq
      exact hνz ⟨hz, heq.symm.trans hωz⟩
    · rintro ⟨hz, hdis⟩
      refine ⟨⟨hz, ?_⟩, ?_⟩
      · exact (torusBool_le_ne_false_true (hord z) hdis).1
      · intro hfalse
        exact hdis ((torusBool_le_ne_false_true (hord z) hdis).1.trans hfalse.2.symm)
  have hdpFin : dp.Finite := by
    rw [← hpDiff]
    exact hpFin.sdiff
  have hdnFin : dn.Finite := by
    rw [← hnDiff]
    exact hnFin.sdiff
  have hdecomp : {z | ω z ≠ ν z} = dp ∪ dn := by
    ext z
    by_cases hz : 0 ≤ z
    · simp [dp, dn, hz]
    · have hz' : z < 0 := by omega
      simp [dp, dn, hz, hz']
  have hdisj : Disjoint dp dn := by
    refine Set.disjoint_left.mpr ?_
    intro z hp hn
    exact (not_lt_of_ge hp.1) hn.1
  have hdp : (dp.ncard : ℤ) + (torusPositiveTrueSites ω).ncard =
      (torusPositiveTrueSites ν).ncard := by
    have h := Set.ncard_sdiff_add_ncard_of_subset hpSub hpFin
    rw [hpDiff] at h
    exact_mod_cast h
  have hdn : (dn.ncard : ℤ) + (torusNegativeFalseSites ν).ncard =
      (torusNegativeFalseSites ω).ncard := by
    have h := Set.ncard_sdiff_add_ncard_of_subset hnSub hnFin
    rw [hnDiff] at h
    exact_mod_cast h
  have hsum : (dp ∪ dn).ncard = dp.ncard + dn.ncard :=
    Set.ncard_union_eq hdisj hdpFin hdnFin
  rw [hdecomp, hsum]
  unfold charge
  simp only [torusPositiveTrueSites] at hdp
  simp only [torusNegativeFalseSites] at hdn
  omega

private theorem torusArrows_sub_arrows (σ : Cube → Bool) (h : Square → ℤ)
    (hends : HasVerticalEnds σ) (hcharge : ∀ x, charge (column σ x) = h x)
    (x y : Square) (_hxy : SqAdj x y) :
    (arrows σ x y : ℤ) - arrows σ y x = h y - h x := by
  classical
  let ωx := column σ x
  let ωy := column σ y
  let lo : ℤ → Bool := fun z => min (ωx z) (ωy z)
  have hxEnds : HasEnds ωx := by simpa [ωx] using hends x
  have hyEnds : HasEnds ωy := by simpa [ωy] using hends y
  have hlo : HasEnds lo := by
    rcases hxEnds with ⟨⟨Lx, hLx⟩, ⟨Rx, hRx⟩⟩
    rcases hyEnds with ⟨⟨Ly, hLy⟩, ⟨Ry, hRy⟩⟩
    refine ⟨⟨min Lx Ly, ?_⟩, ⟨max Rx Ry, ?_⟩⟩
    · intro z hz
      have hz₁ : z < Lx := lt_of_lt_of_le hz (min_le_left _ _)
      have hz₂ : z < Ly := lt_of_lt_of_le hz (min_le_right _ _)
      simp [lo, hLx z hz₁, hLy z hz₂]
    · intro z hz
      have hz₁ : Rx ≤ z := le_trans (le_max_left _ _) hz
      have hz₂ : Ry ≤ z := le_trans (le_max_right _ _) hz
      simp [lo, hRx z hz₁, hRy z hz₂]
  have hloX : ∀ z, lo z ≤ ωx z := by
    intro z
    cases hx : ωx z <;> cases hy : ωy z <;> simp [lo, hx, hy]
  have hloY : ∀ z, lo z ≤ ωy z := by
    intro z
    cases hx : ωx z <;> cases hy : ωy z <;> simp [lo, hx, hy]
  have hgapY := torusOrderedChargeGap lo ωy hlo hyEnds hloY
  have hgapX := torusOrderedChargeGap lo ωx hlo hxEnds hloX
  have hsetY : {z | lo z ≠ ωy z} = arrowLevels σ x y := by
    ext z
    change (min (column σ x z) (column σ y z) ≠ column σ y z) ↔
      (column σ x z = false ∧ column σ y z = true)
    cases hx : column σ x z <;> cases hy : column σ y z <;> simp [hx, hy]
  have hsetX : {z | lo z ≠ ωx z} = arrowLevels σ y x := by
    ext z
    change (min (column σ x z) (column σ y z) ≠ column σ x z) ↔
      (column σ y z = false ∧ column σ x z = true)
    cases hx : column σ x z <;> cases hy : column σ y z <;> simp [hx, hy]
  rw [hsetY] at hgapY
  rw [hsetX] at hgapX
  have hcharges : charge ωy - charge ωx =
      (arrowLevels σ x y).ncard - (arrowLevels σ y x).ncard := by
    calc
      charge ωy - charge ωx = (charge ωy - charge lo) - (charge ωx - charge lo) := by ring
      _ = (arrowLevels σ x y).ncard - (arrowLevels σ y x).ncard := by omega
  have hchargeX : charge ωx = h x := by simpa [ωx] using hcharge x
  have hchargeY : charge ωy = h y := by simpa [ωy] using hcharge y
  calc
    (arrows σ x y : ℤ) - arrows σ y x =
        (arrowLevels σ x y).ncard - (arrowLevels σ y x).ncard := rfl
    _ = charge ωy - charge ωx := hcharges.symm
    _ = h y - h x := by rw [hchargeY, hchargeX]

private theorem torusArrows_add_arrows (σ : Cube → Bool) (h : Square → ℤ)
    (hends : HasVerticalEnds σ) (hcharge : ∀ x, charge (column σ x) = h x)
    (x y : Square) (hxy : SqAdj x y) :
    arrows σ x y + arrows σ y x = |h y - h x| + 2 * arrMin σ (x, y) := by
  have hd := torusArrows_sub_arrows σ h hends hcharge x y hxy
  by_cases hab : arrows σ x y ≤ arrows σ y x
  · have hn : h y - h x ≤ 0 := by omega
    rw [abs_of_nonpos hn, arrMin, min_eq_left hab]
    omega
  · have hba : arrows σ y x ≤ arrows σ x y := le_of_lt (Nat.lt_of_not_ge hab)
    have hp : 0 ≤ h y - h x := by omega
    rw [abs_of_nonneg hp, arrMin, min_eq_right hba]
    omega

private theorem torusOrbitEnergy_eq_isingEnergy_of_charge (n : ℕ+)
    (h : Square → ℤ) (σ : Cube → Bool) (hends : HasVerticalEnds σ)
    (hcharge : ∀ x, charge (column σ x) = h x) :
    torusOrbitEnergy n h σ = TiltedIsing.isingEnergy n σ := by
  classical
  rw [torusOrbitEnergy, isingEnergy_eq_torusDotArrowEnergy n σ hends]
  have hedge (p : Fin n × Fin n) (axis : Fin 2) :
      (h (torusPositiveEdge p axis).2 - h (torusPositiveEdge p axis).1).natAbs +
        2 * arrMin σ (torusPositiveEdge p axis) =
      arrows σ (torusPositiveEdge p axis).1 (torusPositiveEdge p axis).2 +
        arrows σ (torusPositiveEdge p axis).2 (torusPositiveEdge p axis).1 := by
    have hInt := torusArrows_add_arrows σ h hends hcharge _ _
      (torusPositiveEdge_adj p axis)
    rw [← Int.natCast_natAbs] at hInt
    exact_mod_cast hInt.symm
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro axis haxis
  exact hedge p axis

/-- The torus excess is the difference of the frozen Ising energies per period cell
(the paper, eq. (2.4) [`eq:exact-excess`], §2.2 [`sec:enumeration`]). This identifies the dot-and-arrow
excess with `TiltedIsing.isingEnergy`, including the horizontal bonds crossing a fundamental
domain seam. -/
theorem torusPreimageExcessOn_eq_isingEnergy_sub
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (h : Square → ℤ) (σ : Cube → Bool) (D : Set Square)
    (hσ : IsTorusModification n Θ₁ Θ₂ M σ h D) :
    torusPreimageExcessOn n σ D =
      TiltedIsing.isingEnergy n σ - TiltedIsing.isingEnergy n (sosSpin h) := by
  have hendsσ := torusConfig_hasVerticalEnds hσ.1
  have hchargeσ : ∀ x, charge (column σ x) = h x := by
    intro x
    exact hσ.2.2.1 x
  have hchargeRef : ∀ x, charge (column (sosSpin h) x) = h x := by
    intro x
    change charge (fun z : ℤ => decide (z < h x)) = h x
    exact charge_graphColumn (h x)
  have henergyσ := torusOrbitEnergy_eq_isingEnergy_of_charge n h σ hendsσ hchargeσ
  have henergyRef := torusOrbitEnergy_eq_isingEnergy_of_charge n h (sosSpin h)
    (sosSpin_hasVerticalEnds h) hchargeRef
  have hexact := torusPreimageExcessOn_eq_torusOrbitEnergy_add n Θ₁ Θ₂ M h σ D hσ
  rw [henergyσ, henergyRef] at hexact
  omega

private theorem polymerFactorization_plane_restriction_decomposition {k : ℕ}
    (h : Square → ℤ) (D : Fin k → Finset Square) (σ : Cube → Bool)
    (hsep : PairwiseSeparatedSupports D) (hσ : IsAdmissiblePreimage σ h)
    (hsupport : PlaneDiffSupport σ h = ⋃ i, (D i : Set Square)) :
    ∃! I : Fin k → Cube → Bool,
      (∀ i, IsPlaneModification (I i) h (D i)) ∧
        combinePatches h D I = σ ∧
        ∀ i, I i = isolatePatch h (D i) σ := by
  rcases polymerFactorization_plane_unique_decomposition h D σ hsep hσ hsupport
    with ⟨I, hI, hunique⟩
  refine ⟨I, ⟨hI.1, hI.2, ?_⟩, ?_⟩
  · intro i
    have hr := isolatePatch_combinePatches h D I hsep hI.1 i
    rw [hI.2] at hr
    exact hr.symm
  · intro J hJ
    exact hunique J ⟨hJ.1, hJ.2.1⟩

private theorem polymerFactorization_plane_monotone_decomposition {k : ℕ}
    (h : Square → ℤ) (D : Fin k → Finset Square) (σ : Cube → Bool)
    (hsep : PairwiseSeparatedSupports D) (hσ : IsAdmissiblePreimage σ h)
    (hsupport : PlaneDiffSupport σ h = ⋃ i, (D i : Set Square))
    (j : Fin 3) (hbase : AntitoneIn j (sosSpin h)) (hmono : AntitoneIn j σ) :
    ∃! I : Fin k → Cube → Bool,
      (∀ i, IsPlaneModification (I i) h (D i) ∧ AntitoneIn j (I i)) ∧
        combinePatches h D I = σ ∧
        ∀ i, I i = isolatePatch h (D i) σ := by
  rcases polymerFactorization_plane_restriction_decomposition h D σ hsep hσ hsupport
    with ⟨I, hI, hunique⟩
  have hpatchMono : ∀ i, AntitoneIn j (I i) := by
    intro i
    rw [hI.2.2 i]
    exact polymerFactorization_plane_antitone_deletion h D σ hsep hsupport j
      hbase hmono i
  refine ⟨I, ⟨fun i => ⟨hI.1 i, hpatchMono i⟩, hI.2.1, hI.2.2⟩, ?_⟩
  intro J hJ
  exact hunique J ⟨fun i => (hJ.1 i).1, hJ.2.1, hJ.2.2⟩

private theorem polymerFactorization_torus_restriction_decomposition {k : ℕ}
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (h : Square → ℤ) (D : Fin k → Set Square)
    (σ : Cube → Bool) (hbase : sosSpin h ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hperiod : ∀ i, TorusPeriodicSupport n (D i))
    (hsep : TorusPairwiseSeparatedSupports D)
    (hσ : IsTorusModification n Θ₁ Θ₂ M σ h (⋃ i, D i)) :
    ∃! I : Fin k → Cube → Bool,
      (∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i)) ∧
        combineTorusPatches h D I = σ ∧
        ∀ i, I i = isolateTorusPatch h (D i) σ := by
  rcases polymerFactorization_torus_unique_decomposition n Θ₁ Θ₂ M h D σ
      hbase hperiod hsep hσ with ⟨I, hI, hunique⟩
  refine ⟨I, ⟨hI.1, hI.2, ?_⟩, ?_⟩
  · intro i
    have hr := isolateTorusPatch_combineTorusPatches n Θ₁ Θ₂ M h D I hsep hI.1 i
    rw [hI.2] at hr
    exact hr.symm
  · intro J hJ
    exact hunique J ⟨hJ.1, hJ.2.1⟩

private theorem combineTorusPatches_eq_reference_outside_support {k : ℕ}
    (h : Square → ℤ) (D : Fin k → Set Square) (I : Fin k → Cube → Bool)
    {c : Cube} (hc : ∀ i, ¬ D i (squareOfCube c)) :
    combineTorusPatches h D I c = sosSpin h c := by
  classical
  unfold combineTorusPatches
  have hn : ¬ ∃ i, D i (squareOfCube c) := by
    rintro ⟨i, hi⟩
    exact hc i hi
  simp [hn]

private theorem combineTorusPatches_eq_patch_column_on_incidentEdge {k : ℕ}
    {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (h : Square → ℤ) (D : Fin k → Set Square) (I : Fin k → Cube → Bool)
    (hsep : TorusPairwiseSeparatedSupports D)
    (hpatch : ∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i))
    {i : Fin k} {e : Square × Square}
    (hadj : SqAdj e.1 e.2) (htouch : D i e.1 ∨ D i e.2) :
    column (combineTorusPatches h D I) e.1 = column (I i) e.1 ∧
      column (combineTorusPatches h D I) e.2 = column (I i) e.2 := by
  classical
  have hstar : SqStarAdj e.1 e.2 := polymerTorus_sqAdj_to_sqStarAdj hadj
  have hneq : e.1 ≠ e.2 := hstar.1
  have hnoOther (x y : Square) (hxi : D i x) (hxy : x = y ∨ SqStarAdj x y)
      (hne : ¬ D i y) : ∀ j, ¬ D j y := by
    intro j hyj
    by_cases hji : i = j
    · subst j
      exact hne hyj
    · exact (hsep i j hji x hxi y hyj hxy).elim
  have hcol (x y : Square) (hxi : D i x) (hxy : x = y ∨ SqStarAdj x y)
      (hne : ¬ D i y) : column (combineTorusPatches h D I) y = column (I i) y := by
    have houtside : ∀ j, ¬ D j y := hnoOther x y hxi hxy hne
    have hcombined : column (combineTorusPatches h D I) y = column (sosSpin h) y := by
      funext z
      exact combineTorusPatches_eq_reference_outside_support h D I (c := (y.1, y.2, z))
        (by intro j hj; exact houtside j (by simpa [squareOfCube] using hj))
    have hpatchRef : column (I i) y = column (sosSpin h) y := by
      by_contra hn
      have hmem : y ∈ PlaneDiffSupport (I i) h := hn
      rw [(hpatch i).2.2.2] at hmem
      exact hne hmem
    exact hcombined.trans hpatchRef.symm
  have hfirst : column (combineTorusPatches h D I) e.1 = column (I i) e.1 := by
    by_cases h₁ : D i e.1
    · funext z
      exact polymerTorus_combine_eq_on_support h D I hsep
        (c := (e.1.1, e.1.2, z)) h₁
    · rcases htouch with hleft | hright
      · exact False.elim (h₁ hleft)
      · exact hcol e.2 e.1 hright (Or.inr (polymerTorus_sqStarAdj_symm hstar)) h₁
  have hsecond : column (combineTorusPatches h D I) e.2 = column (I i) e.2 := by
    by_cases h₂ : D i e.2
    · funext z
      exact polymerTorus_combine_eq_on_support h D I hsep
        (c := (e.2.1, e.2.2, z)) h₂
    · rcases htouch with hleft | hright
      · exact hcol e.1 e.2 hleft (Or.inr hstar) h₂
      · exact False.elim (h₂ hright)
  exact ⟨hfirst, hsecond⟩

/-- Excess energy on the finite torus is additive for pairwise separated modifications
(the proof of Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem polymerFactorization_torus_excess_add {k : ℕ} (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (h : Square → ℤ) (D : Fin k → Set Square) (I : Fin k → Cube → Bool)
    (hsep : TorusPairwiseSeparatedSupports D)
    (hpatch : ∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i)) :
    torusPreimageExcessOn n (combineTorusPatches h D I) (⋃ i, D i) =
      ∑ i, torusPreimageExcessOn n (I i) (D i) := by
  classical
  have hsquarePoint (p : Fin n × Fin n) :
      (if torusSquareRepresentative n p ∈ ⋃ i, D i then
        dots (combineTorusPatches h D I) (torusSquareRepresentative n p) - 1 else 0) =
      ∑ i, if torusSquareRepresentative n p ∈ D i then
        dots (I i) (torusSquareRepresentative n p) - 1 else 0 := by
    by_cases hmem : torusSquareRepresentative n p ∈ ⋃ i, D i
    · rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
      have huniq : ∀ j, j ≠ i → ¬ (torusSquareRepresentative n p ∈ D j) := by
        intro j hji hj
        exact hsep i j hji.symm _ hi _ hj (Or.inl rfl)
      have hcol : column (combineTorusPatches h D I) (torusSquareRepresentative n p) =
          column (I i) (torusSquareRepresentative n p) := by
        funext z
        exact polymerTorus_combine_eq_on_support h D I hsep
          (c := ((torusSquareRepresentative n p).1,
                (torusSquareRepresentative n p).2, z)) hi
      have hsum : ∑ j : Fin k, (if torusSquareRepresentative n p ∈ D j then
          dots (I j) (torusSquareRepresentative n p) - 1 else 0) =
          dots (I i) (torusSquareRepresentative n p) - 1 := by
        calc
          _ = (if torusSquareRepresentative n p ∈ D i then
              dots (I i) (torusSquareRepresentative n p) - 1 else 0) :=
            Fintype.sum_eq_single i (fun j hji => by simp [huniq j hji])
          _ = dots (I i) (torusSquareRepresentative n p) - 1 := by simp [hi]
      rw [if_pos hmem, hsum]
      simp [dots, dotLevels, hcol]
    · have hnone : ∀ i, ¬ (torusSquareRepresentative n p ∈ D i) := by
        intro i hi
        exact hmem (Set.mem_iUnion.mpr ⟨i, hi⟩)
      simp [hmem, hnone]
  have hsquare :
      (∑ p : Fin n × Fin n,
        if torusSquareRepresentative n p ∈ ⋃ i, D i then
          dots (combineTorusPatches h D I) (torusSquareRepresentative n p) - 1 else 0) =
      ∑ i, ∑ p : Fin n × Fin n,
        if torusSquareRepresentative n p ∈ D i then
          dots (I i) (torusSquareRepresentative n p) - 1 else 0 := by
    calc
      _ = ∑ p : Fin n × Fin n, ∑ i : Fin k,
          if torusSquareRepresentative n p ∈ D i then
            dots (I i) (torusSquareRepresentative n p) - 1 else 0 := by
              apply Finset.sum_congr rfl
              intro p _
              exact hsquarePoint p
      _ = ∑ i : Fin k, ∑ p : Fin n × Fin n,
          if torusSquareRepresentative n p ∈ D i then
            dots (I i) (torusSquareRepresentative n p) - 1 else 0 := Finset.sum_comm
  have hedgePoint (p : Fin n × Fin n) (axis : Fin 2) :
      (if ((torusPositiveEdge p axis).1 ∈ ⋃ i, D i) ∨
          ((torusPositiveEdge p axis).2 ∈ ⋃ i, D i) then
        arrMin (combineTorusPatches h D I) (torusPositiveEdge p axis) else 0) =
      ∑ i, if (torusPositiveEdge p axis).1 ∈ D i ∨ (torusPositiveEdge p axis).2 ∈ D i then
        arrMin (I i) (torusPositiveEdge p axis) else 0 := by
    let e := torusPositiveEdge p axis
    by_cases hU : (e.1 ∈ ⋃ j, D j) ∨ (e.2 ∈ ⋃ j, D j)
    · have hex : ∃ i, e.1 ∈ D i ∨ e.2 ∈ D i := by
        rcases hU with hleft | hright
        · rcases Set.mem_iUnion.mp hleft with ⟨i, hi⟩
          exact ⟨i, Or.inl hi⟩
        · rcases Set.mem_iUnion.mp hright with ⟨i, hi⟩
          exact ⟨i, Or.inr hi⟩
      obtain ⟨i, ht⟩ := hex
      have huniq : ∀ j, j ≠ i → ¬ (e.1 ∈ D j ∨ e.2 ∈ D j) := by
        intro j hji hj
        rcases ht with hleft | hright <;> rcases hj with hleft' | hright'
        · exact hsep i j hji.symm e.1 hleft e.1 hleft' (Or.inl rfl)
        · exact hsep i j hji.symm e.1 hleft e.2 hright'
            (Or.inr (polymerTorus_sqAdj_to_sqStarAdj (torusPositiveEdge_adj p axis)))
        · exact hsep i j hji.symm e.2 hright e.1 hleft'
            (Or.inr (polymerTorus_sqStarAdj_symm
              (polymerTorus_sqAdj_to_sqStarAdj (torusPositiveEdge_adj p axis))))
        · exact hsep i j hji.symm e.2 hright e.2 hright' (Or.inl rfl)
      have hcol := combineTorusPatches_eq_patch_column_on_incidentEdge h D I hsep hpatch
        (torusPositiveEdge_adj p axis) ht
      have hsum : ∑ j : Fin k, (if (e.1 ∈ D j ∨ e.2 ∈ D j) then arrMin (I j) e else 0) = arrMin (I i) e := by
        calc
          _ = (if (e.1 ∈ D i ∨ e.2 ∈ D i) then arrMin (I i) e else 0) :=
            Fintype.sum_eq_single i (fun j hji => by simp [huniq j hji])
          _ = arrMin (I i) e := by simp [ht]
      change (if e.1 ∈ ⋃ j, D j ∨ e.2 ∈ ⋃ j, D j then
        arrMin (combineTorusPatches h D I) e else 0) = _
      rw [if_pos hU, hsum]
      simp [e, arrMin, arrows, arrowLevels, hcol.1, hcol.2]
    · have hnone : ∀ j, ¬ (e.1 ∈ D j ∨ e.2 ∈ D j) := by
        intro j hj
        rcases hj with hleft | hright
        · exact hU (Or.inl (Set.mem_iUnion.mpr ⟨j, hleft⟩))
        · exact hU (Or.inr (Set.mem_iUnion.mpr ⟨j, hright⟩))
      have hnoExists : ¬ ((∃ j, e.1 ∈ D j) ∨ (∃ j, e.2 ∈ D j)) := by
        intro hex
        rcases hex with hleft | hright
        · rcases hleft with ⟨j, hj⟩
          exact hU (Or.inl (Set.mem_iUnion.mpr ⟨j, hj⟩))
        · rcases hright with ⟨j, hj⟩
          exact hU (Or.inr (Set.mem_iUnion.mpr ⟨j, hj⟩))
      change (if e.1 ∈ ⋃ j, D j ∨ e.2 ∈ ⋃ j, D j then
        arrMin (combineTorusPatches h D I) e else 0) = _
      rw [if_neg hU]
      have hsumZero :
          ∑ i : Fin k, (if e.1 ∈ D i ∨ e.2 ∈ D i then arrMin (I i) e else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp [hnone i]
      rw [hsumZero]
  have hedge :
      (∑ p : Fin n × Fin n, ∑ axis : Fin 2,
        if ((torusPositiveEdge p axis).1 ∈ ⋃ i, D i) ∨
            ((torusPositiveEdge p axis).2 ∈ ⋃ i, D i) then
          arrMin (combineTorusPatches h D I) (torusPositiveEdge p axis) else 0) =
      ∑ i, ∑ p : Fin n × Fin n, ∑ axis : Fin 2,
        if (torusPositiveEdge p axis).1 ∈ D i ∨ (torusPositiveEdge p axis).2 ∈ D i then
          arrMin (I i) (torusPositiveEdge p axis) else 0 := by
    calc
      _ = ∑ p : Fin n × Fin n, ∑ axis : Fin 2, ∑ i : Fin k,
          if ((torusPositiveEdge p axis).1 ∈ D i ∨ (torusPositiveEdge p axis).2 ∈ D i) then
            arrMin (I i) (torusPositiveEdge p axis) else 0 := by
              apply Finset.sum_congr rfl
              intro p _
              apply Finset.sum_congr rfl
              intro axis _
              exact hedgePoint p axis
      _ = ∑ p : Fin n × Fin n, ∑ i : Fin k, ∑ axis : Fin 2,
          if ((torusPositiveEdge p axis).1 ∈ D i ∨ (torusPositiveEdge p axis).2 ∈ D i) then
            arrMin (I i) (torusPositiveEdge p axis) else 0 := by
              apply Finset.sum_congr rfl
              intro p _
              exact Finset.sum_comm
      _ = ∑ i : Fin k, ∑ p : Fin n × Fin n, ∑ axis : Fin 2,
          if ((torusPositiveEdge p axis).1 ∈ D i ∨ (torusPositiveEdge p axis).2 ∈ D i) then
            arrMin (I i) (torusPositiveEdge p axis) else 0 := Finset.sum_comm
  unfold torusPreimageExcessOn
  rw [hsquare, hedge]
  simp_rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- Torus patching preserves any specified coordinate antitonicity checked on each patch and the
SOS reference (the proof of Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem polymerFactorization_torus_preserves_antitone {k : ℕ}
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (h : Square → ℤ)
    (D : Fin k → Set Square) (I : Fin k → Cube → Bool) (j : Fin 3)
    (hbase : AntitoneIn j (sosSpin h)) (hpatchMono : ∀ i, AntitoneIn j (I i))
    (hsep : TorusPairwiseSeparatedSupports D)
    (hpatch : ∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i)) :
    AntitoneIn j (combineTorusPatches h D I) := by
  intro c
  let c' := stepCube c j
  let x := squareOfCube c
  let y := squareOfCube c'
  change combineTorusPatches h D I c' ≤ combineTorusPatches h D I c
  by_cases hx : ∃ i, D i x
  · obtain ⟨i, hi⟩ := hx
    have hcur := polymerTorus_combine_eq_on_support h D I hsep (c := c) hi
    have hnext : combineTorusPatches h D I c' = I i c' := by
      by_cases hy : D i y
      · exact polymerTorus_combine_eq_on_support h D I hsep (c := c') hy
      · have hrel : x = y ∨ SqStarAdj x y := by
          dsimp [x, y, c']
          fin_cases j <;> simp [stepCube, setCubeCoord, cubeCoord, squareOfCube,
            SqStarAdj, Prod.ext_iff]
        have hnone : ∀ l, ¬ D l y := by
          intro l hl
          by_cases hil : i = l
          · subst l
            exact hy hl
          · exact hsep i l hil x hi y hl hrel
        have hcomb := combineTorusPatches_eq_reference_outside_support h D I (c := c')
          (by simpa [y] using hnone)
        have hy' : squareOfCube c' ∉ D i := by
          change squareOfCube c' ∉ D i at hy
          exact hy
        have hpatchRef := polymerTorusModification_eq_reference (hpatch i) hy'
        exact hcomb.trans hpatchRef.symm
    rw [hnext, hcur]
    exact hpatchMono i c
  · by_cases hy : ∃ i, D i y
    · obtain ⟨i, hi⟩ := hy
      have hnext := polymerTorus_combine_eq_on_support h D I hsep (c := c') hi
      have hcur : combineTorusPatches h D I c = sosSpin h c := by
        apply combineTorusPatches_eq_reference_outside_support h D I (c := c)
        intro l hl
        exact hx ⟨l, by simpa [x] using hl⟩
      have hpatchRef := polymerTorusModification_eq_reference (hpatch i) (by
        intro hm
        change D i x at hm
        exact hx ⟨i, hm⟩)
      rw [hnext, hcur, ← hpatchRef]
      exact hpatchMono i c
    · have hcur : combineTorusPatches h D I c = sosSpin h c := by
        apply combineTorusPatches_eq_reference_outside_support h D I (c := c)
        intro l hl
        exact hx ⟨l, by simpa [x] using hl⟩
      have hnext : combineTorusPatches h D I c' = sosSpin h c' := by
        apply combineTorusPatches_eq_reference_outside_support h D I (c := c')
        intro l hl
        exact hy ⟨l, by simpa [y] using hl⟩
      rw [hnext, hcur]
      exact hbase c

/-- Deleting the other separated torus patches preserves a coordinate antitonicity of the
input (the proof of Lemma 2.11 [`lem:polymer-factorization`]). -/
theorem polymerFactorization_torus_antitone_deletion {k : ℕ}
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (h : Square → ℤ)
    (D : Fin k → Set Square) (σ : Cube → Bool)
    (hsep : TorusPairwiseSeparatedSupports D)
    (hsupport : PlaneDiffSupport σ h = ⋃ i, D i)
    (j : Fin 3) (hbase : AntitoneIn j (sosSpin h)) (hmono : AntitoneIn j σ)
    (i : Fin k) : AntitoneIn j (isolateTorusPatch h (D i) σ) := by
  intro c
  have hxy : squareOfCube c = squareOfCube (stepCube c j) ∨
      SqStarAdj (squareOfCube c) (squareOfCube (stepCube c j)) := by
    fin_cases j <;> simp [stepCube, setCubeCoord, cubeCoord, squareOfCube, SqStarAdj,
      Prod.ext_iff]
  have hout {a b : Square} (hab : a = b ∨ SqStarAdj a b)
      (ha : a ∈ D i) (hb : b ∉ D i) : b ∉ PlaneDiffSupport σ h := by
    rw [hsupport]
    intro hm
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hm
    by_cases hil : i = l
    · subst l
      exact hb hl
    · exact hsep i l hil a ha b hl hab
  by_cases hc : squareOfCube c ∈ D i <;>
    by_cases hd : squareOfCube (stepCube c j) ∈ D i
  · simpa [isolateTorusPatch, hc, hd] using hmono c
  · have hdref := eq_sosSpin_of_not_mem_diffSupport (c := stepCube c j) (hout hxy hc hd)
    simpa [isolateTorusPatch, hc, hd, ← hdref] using hmono c
  · have hrev := hxy.elim (fun h => Or.inl h.symm)
      (fun h => Or.inr (polymerTorus_sqStarAdj_symm h))
    have hcref := eq_sosSpin_of_not_mem_diffSupport (c := c) (hout hrev hd hc)
    simpa [isolateTorusPatch, hc, hd, ← hcref] using hmono c
  · simpa [isolateTorusPatch, hc, hd] using hbase c

private theorem polymerFactorization_torus_monotone_decomposition {k : ℕ}
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (h : Square → ℤ) (D : Fin k → Set Square)
    (σ : Cube → Bool) (hbase : sosSpin h ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hperiod : ∀ i, TorusPeriodicSupport n (D i))
    (hsep : TorusPairwiseSeparatedSupports D)
    (hσ : IsTorusModification n Θ₁ Θ₂ M σ h (⋃ i, D i))
    (j : Fin 3) (hbaseMono : AntitoneIn j (sosSpin h)) (hmono : AntitoneIn j σ) :
    ∃! I : Fin k → Cube → Bool,
      (∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i) ∧ AntitoneIn j (I i)) ∧
        combineTorusPatches h D I = σ ∧
        ∀ i, I i = isolateTorusPatch h (D i) σ := by
  rcases polymerFactorization_torus_restriction_decomposition n Θ₁ Θ₂ M h D σ
      hbase hperiod hsep hσ with ⟨I, hI, hunique⟩
  have hpatchMono : ∀ i, AntitoneIn j (I i) := by
    intro i
    rw [hI.2.2 i]
    exact polymerFactorization_torus_antitone_deletion n Θ₁ Θ₂ M h D σ hsep
      hσ.2.2.2 j hbaseMono hmono i
  refine ⟨I, ⟨fun i => ⟨hI.1 i, hpatchMono i⟩, hI.2.1, hI.2.2⟩, ?_⟩
  intro J hJ
  exact hunique J ⟨fun i => (hJ.1 i).1, hJ.2.1, hJ.2.2⟩

/-- Independent insertion, additive excess, unique deletion, and preservation of coordinate
monotonicity for the plane and torus cases of `lem:polymer-factorization`
(the proof of Lemma 2.11 [`lem:polymer-factorization`]).

```lean
theorem polymerFactorization :
    (∀ (k : ℕ) (h : Square → ℤ) (D : Fin k → Finset Square),
      (hconnected : ∀ i, SqStarConnected (D i : Set Square)) →
      (hsep : PairwiseSeparatedSupports D) →
      ((∀ (I : Fin k → Cube → Bool)
          (hpatch : ∀ i, IsPlaneModification (I i) h (D i)),
          (IsAdmissiblePreimage (combinePatches h D I) h ∧
            PlaneDiffSupport (combinePatches h D I) h = ⋃ i, (D i : Set Square)) ∧
          ∀ (S : Set Square) (hS : S.Finite),
            (interfaceEnergyOn (combinePatches h D I) S hS
              (polymerFactorization_plane_insertion h D I hconnected hsep hpatch).1.1.1 : ℤ) -
                interfaceEnergyOn (sosSpin h) S hS (sosSpin_hasVerticalEnds h) =
              ∑ i, ((interfaceEnergyOn (I i) S hS (hpatch i).1.1.1 : ℤ) -
                interfaceEnergyOn (sosSpin h) S hS (sosSpin_hasVerticalEnds h))) ∧
        ∀ (σ : Cube → Bool), IsAdmissiblePreimage σ h →
          PlaneDiffSupport σ h = ⋃ i, (D i : Set Square) →
      (∃! I : Fin k → Cube → Bool,
        (∀ i, IsPlaneModification (I i) h (D i)) ∧ combinePatches h D I = σ ∧
          ∀ i, I i = isolatePatch h (D i) σ) ∧
      ∀ (j : Fin 3) (hbase : AntitoneIn j (sosSpin h)) (hmono : AntitoneIn j σ),
        (∃! I : Fin k → Cube → Bool,
          (∀ i, IsPlaneModification (I i) h (D i) ∧ AntitoneIn j (I i)) ∧
            combinePatches h D I = σ ∧ ∀ i, I i = isolatePatch h (D i) σ) ∧
        ∀ i, AntitoneIn j (isolatePatch h (D i) σ))) ∧
    (∀ (k : ℕ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (h : Square → ℤ)
        (hbase : sosSpin h ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
        (D : Fin k → Set Square),
      (∀ i, TorusPeriodicSupport n (D i)) →
      (∀ i, TorusConnectedSupport n (D i)) → TorusPairwiseSeparatedSupports D →
      ((∀ (I : Fin k → Cube → Bool),
          (∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i)) →
          IsTorusModification n Θ₁ Θ₂ M (combineTorusPatches h D I) h (⋃ i, D i) ∧
            PlaneDiffSupport (combineTorusPatches h D I) h = ⋃ i, D i ∧
            torusPreimageExcessOn n (combineTorusPatches h D I) (⋃ i, D i) =
              ∑ i, torusPreimageExcessOn n (I i) (D i) ∧
            (∀ i, torusPreimageExcessOn n (I i) (D i) =
              TiltedIsing.isingEnergy n (I i) - TiltedIsing.isingEnergy n (sosSpin h)) ∧
            torusPreimageExcessOn n (combineTorusPatches h D I) (⋃ i, D i) =
              TiltedIsing.isingEnergy n (combineTorusPatches h D I) -
                TiltedIsing.isingEnergy n (sosSpin h)) ∧
        ∀ (σ : Cube → Bool), IsTorusModification n Θ₁ Θ₂ M σ h (⋃ i, D i) →
          (∃! I : Fin k → Cube → Bool,
            (∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i)) ∧
              combineTorusPatches h D I = σ ∧
              ∀ i, I i = isolateTorusPatch h (D i) σ) ∧
          ∀ (j : Fin 3) (hbase : AntitoneIn j (sosSpin h)) (hmono : AntitoneIn j σ),
            (∃! I : Fin k → Cube → Bool,
              (∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i) ∧ AntitoneIn j (I i)) ∧
                combineTorusPatches h D I = σ ∧
                ∀ i, I i = isolateTorusPatch h (D i) σ) ∧
            ∀ i, AntitoneIn j (isolateTorusPatch h (D i) σ))) ∧
    (∀ (k : ℕ) (h : Square → ℤ) (D : Fin k → Finset Square)
        (I : Fin k → Cube → Bool) (j : Fin 3),
      PairwiseSeparatedSupports D →
      (∀ i, IsPlaneModification (I i) h (D i)) →
      AntitoneIn j (sosSpin h) → (∀ i, AntitoneIn j (I i)) →
      AntitoneIn j (combinePatches h D I)) ∧
    (∀ (k : ℕ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (h : Square → ℤ)
        (D : Fin k → Set Square) (I : Fin k → Cube → Bool) (j : Fin 3),
      TorusPairwiseSeparatedSupports D →
      (∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i)) →
      AntitoneIn j (sosSpin h) → (∀ i, AntitoneIn j (I i)) →
      AntitoneIn j (combineTorusPatches h D I))
```
* Plane reference height `h`, finite supports `D`, their star-connectivity, and pairwise
  non-star-adjacency occur in the first universal clause.
* Plane insertion quantifies over the isolated modifications `I`; its conclusions are
  admissibility, exact union support, and additive finite-region excess.
* Plane deletion quantifies over every admissible preimage `σ` with that exact union support;
  `∃! I` is its unique family of completed restrictions, with each `I i` explicitly equal to
  `isolatePatch h (D i) σ`. The monotone clause gives the unique decomposition in the class where
  every restriction retains the supplied coordinate antitonicity.
* Torus carrier data `n Θ₁ Θ₂ M`, reference membership `hbase`, periodic and quotient-connected
  supports `D`, and pairwise non-star-adjacency occur in the second universal clause.
* Torus insertion quantifies over isolated modifications `I`; its conclusions are admissibility,
  exact union support, additive finite-torus excess, and the exact identity of each isolated and
  combined excess with the frozen `TiltedIsing.isingEnergy` difference. The identity is proved by
  `torusPreimageExcessOn_eq_isingEnergy_sub`.
* Torus deletion quantifies over every admissible preimage on that union; `∃! I` is its unique
  family of completed restrictions, with each restriction stated explicitly. The monotone clause
  gives uniqueness within the class preserving the supplied coordinate antitonicity, and the
  following clause records antitonicity of the completed restrictions.
* The final two clauses quantify over a coordinate `j` and preserve supplied antitonicity under
  plane or torus insertion, for the later SOS/HMSOS inputs.
-/
theorem polymerFactorization :
    (∀ (k : ℕ) (h : Square → ℤ) (D : Fin k → Finset Square),
      (hconnected : ∀ i, SqStarConnected (D i : Set Square)) →
      (hsep : PairwiseSeparatedSupports D) →
      ((∀ (I : Fin k → Cube → Bool)
          (hpatch : ∀ i, IsPlaneModification (I i) h (D i)),
          (IsAdmissiblePreimage (combinePatches h D I) h ∧
            PlaneDiffSupport (combinePatches h D I) h = ⋃ i, (D i : Set Square)) ∧
          ∀ (S : Set Square) (hS : S.Finite),
            (interfaceEnergyOn (combinePatches h D I) S hS
              (polymerFactorization_plane_insertion h D I hconnected hsep hpatch).1.1.1 : ℤ) -
                interfaceEnergyOn (sosSpin h) S hS (sosSpin_hasVerticalEnds h) =
              ∑ i, ((interfaceEnergyOn (I i) S hS (hpatch i).1.1.1 : ℤ) -
                interfaceEnergyOn (sosSpin h) S hS (sosSpin_hasVerticalEnds h))) ∧
        ∀ (σ : Cube → Bool), IsAdmissiblePreimage σ h →
          PlaneDiffSupport σ h = ⋃ i, (D i : Set Square) →
      (∃! I : Fin k → Cube → Bool,
        (∀ i, IsPlaneModification (I i) h (D i)) ∧ combinePatches h D I = σ ∧
          ∀ i, I i = isolatePatch h (D i) σ) ∧
      ∀ (j : Fin 3) (hbase : AntitoneIn j (sosSpin h)) (hmono : AntitoneIn j σ),
        (∃! I : Fin k → Cube → Bool,
          (∀ i, IsPlaneModification (I i) h (D i) ∧ AntitoneIn j (I i)) ∧
            combinePatches h D I = σ ∧ ∀ i, I i = isolatePatch h (D i) σ) ∧
        ∀ i, AntitoneIn j (isolatePatch h (D i) σ))) ∧
    (∀ (k : ℕ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (h : Square → ℤ)
        (hbase : sosSpin h ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
        (D : Fin k → Set Square),
      (∀ i, TorusPeriodicSupport n (D i)) →
      (∀ i, TorusConnectedSupport n (D i)) → TorusPairwiseSeparatedSupports D →
      ((∀ (I : Fin k → Cube → Bool),
          (∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i)) →
          IsTorusModification n Θ₁ Θ₂ M (combineTorusPatches h D I) h (⋃ i, D i) ∧
            PlaneDiffSupport (combineTorusPatches h D I) h = ⋃ i, D i ∧
            torusPreimageExcessOn n (combineTorusPatches h D I) (⋃ i, D i) =
              ∑ i, torusPreimageExcessOn n (I i) (D i) ∧
            (∀ i, torusPreimageExcessOn n (I i) (D i) =
              TiltedIsing.isingEnergy n (I i) - TiltedIsing.isingEnergy n (sosSpin h)) ∧
            torusPreimageExcessOn n (combineTorusPatches h D I) (⋃ i, D i) =
              TiltedIsing.isingEnergy n (combineTorusPatches h D I) -
                TiltedIsing.isingEnergy n (sosSpin h)) ∧
        ∀ (σ : Cube → Bool), IsTorusModification n Θ₁ Θ₂ M σ h (⋃ i, D i) →
          (∃! I : Fin k → Cube → Bool,
            (∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i)) ∧
              combineTorusPatches h D I = σ ∧
              ∀ i, I i = isolateTorusPatch h (D i) σ) ∧
          ∀ (j : Fin 3) (hbase : AntitoneIn j (sosSpin h)) (hmono : AntitoneIn j σ),
            (∃! I : Fin k → Cube → Bool,
              (∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i) ∧ AntitoneIn j (I i)) ∧
                combineTorusPatches h D I = σ ∧
                ∀ i, I i = isolateTorusPatch h (D i) σ) ∧
            ∀ i, AntitoneIn j (isolateTorusPatch h (D i) σ))) ∧
    (∀ (k : ℕ) (h : Square → ℤ) (D : Fin k → Finset Square)
        (I : Fin k → Cube → Bool) (j : Fin 3),
      PairwiseSeparatedSupports D →
      (∀ i, IsPlaneModification (I i) h (D i)) →
      AntitoneIn j (sosSpin h) → (∀ i, AntitoneIn j (I i)) →
      AntitoneIn j (combinePatches h D I)) ∧
    (∀ (k : ℕ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (h : Square → ℤ)
        (D : Fin k → Set Square) (I : Fin k → Cube → Bool) (j : Fin 3),
      TorusPairwiseSeparatedSupports D →
      (∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i)) →
      AntitoneIn j (sosSpin h) → (∀ i, AntitoneIn j (I i)) →
      AntitoneIn j (combineTorusPatches h D I)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k h D hconnected hsep
    have hplane := polymerFactorization_plane h D hconnected hsep
    constructor
    · intro I hpatch
      exact hplane.1 I hpatch
    · intro σ hσ hs
      exact ⟨polymerFactorization_plane_restriction_decomposition h D σ hsep hσ hs,
        fun j hbase hmono =>
          ⟨polymerFactorization_plane_monotone_decomposition h D σ hsep hσ hs j
              hbase hmono,
            fun i => polymerFactorization_plane_antitone_deletion h D σ hsep hs j
              hbase hmono i⟩⟩
  · intro k n Θ₁ Θ₂ M h hbase D hperiod hconnected hsep
    constructor
    · intro I hpatch
      have hinsertion := polymerFactorization_torus_insertion n Θ₁ Θ₂ M h hbase D I
        hperiod hconnected hsep hpatch
      have hsupport := polymerFactorization_torus_support n Θ₁ Θ₂ M h D I hsep hpatch
      have hexcess := polymerFactorization_torus_excess_add n Θ₁ Θ₂ M h D I hsep hpatch
      have henergyPatches : ∀ i, torusPreimageExcessOn n (I i) (D i) =
          TiltedIsing.isingEnergy n (I i) - TiltedIsing.isingEnergy n (sosSpin h) := by
        intro i
        exact torusPreimageExcessOn_eq_isingEnergy_sub n Θ₁ Θ₂ M h (I i) (D i)
          (hpatch i)
      have henergyCombined := torusPreimageExcessOn_eq_isingEnergy_sub n Θ₁ Θ₂ M h
        (combineTorusPatches h D I) (⋃ i, D i) hinsertion
      exact ⟨hinsertion, hsupport, hexcess, henergyPatches, henergyCombined⟩
    · intro σ hσ
      exact ⟨polymerFactorization_torus_restriction_decomposition n Θ₁ Θ₂ M h D σ
          hbase hperiod hsep hσ,
        fun j hbaseMono hmono =>
          ⟨polymerFactorization_torus_monotone_decomposition n Θ₁ Θ₂ M h D σ
              hbase hperiod hsep hσ j hbaseMono hmono,
            fun i => polymerFactorization_torus_antitone_deletion n Θ₁ Θ₂ M h D σ hsep
              hσ.2.2.2 j hbaseMono hmono i⟩⟩
  · intro k h D I j hsep hpatch hbase hpatchMono
    exact polymerFactorization_plane_antitone_insertion h D I hsep hpatch j hbase hpatchMono
  · intro k n Θ₁ Θ₂ M h D I j hsep hpatch hbase hpatchMono
    exact polymerFactorization_torus_preserves_antitone n Θ₁ Θ₂ M h D I j
      hbase hpatchMono hsep hpatch


end TiltedIsing.Impl.Tetris

end
