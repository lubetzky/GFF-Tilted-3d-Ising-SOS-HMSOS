-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.Basic
public import TiltedIsing.Impl.Tetris.Charge
public import TiltedIsing.Frozen.Defs.PlaquetteAdj
public import TiltedIsing.Frozen.Defs.IsingEnergy
public import TiltedIsing.Frozen.Defs.SosHeights

/-!
# Dot-and-arrow representation of plane interfaces

This file formalizes §2.2 [`sec:enumeration`], and §2.2 [`sec:enumeration`].
Square coordinates use the integer indexing established in `Basic`; a cube column over `x` is
the `2`-fiber through `(x₁,x₂,0)`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

abbrev Cube := ℤ × ℤ × ℤ
abbrev Square := ℤ × ℤ
abbrev Bond := Cube × Fin 3

/-- The vertical column of cubes indexed by `x`. -/
def column (σ : Cube → Bool) (x : Square) : ℤ → Bool :=
  fiber 2 σ (x.1, x.2, 0)

/-- Cubes in a spin configuration that disagree across a positive coordinate bond. -/
def disagreementBonds (σ : Cube → Bool) : Set Bond :=
  {b | σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)}

/-- Every vertical column has the occupied lower end and vacant upper end used in the plane
one-step setting (§2.2 [`sec:enumeration`]). -/
def HasVerticalEnds (σ : Cube → Bool) : Prop :=
  ∀ x : Square, HasEnds (column σ x)

/-- A finite `∗`-path of occupied cubes. -/
def OccupiedPath (σ : Cube → Bool) (a b : Cube) : Prop :=
  Relation.ReflTransGen (fun x y => σ x = true ∧ σ y = true ∧ TiltedIsing.StarAdj x y) a b

/-- A finite `∗`-path of vacant cubes. -/
def VacantPath (σ : Cube → Bool) (a b : Cube) : Prop :=
  Relation.ReflTransGen (fun x y => σ x = false ∧ σ y = false ∧ TiltedIsing.StarAdj x y) a b

/-- An endpoint in the occupied lower tail of a column. -/
def InOccupiedLowerTail (σ : Cube → Bool) (c : Cube) : Prop :=
  ∃ x : Square, ∃ L : ℤ, c.1 = x.1 ∧ c.2.1 = x.2 ∧ c.2.2 < L ∧
    ∀ z < L, σ (x.1, x.2, z) = true

/-- An endpoint in the vacant upper tail of a column. -/
def InVacantUpperTail (σ : Cube → Bool) (c : Cube) : Prop :=
  ∃ x : Square, ∃ R : ℤ, c.1 = x.1 ∧ c.2.1 = x.2 ∧ R ≤ c.2.2 ∧
    ∀ z ≥ R, σ (x.1, x.2, z) = false

/-- The disagreement surface is connected by shared edges of its dual plaquettes. -/
def DisagreementSurfaceConnected (σ : Cube → Bool) : Prop :=
  ∀ ⦃b b' : Bond⦄, b ∈ disagreementBonds σ → b' ∈ disagreementBonds σ →
    Relation.ReflTransGen
      (fun a a' => a ∈ disagreementBonds σ ∧ a' ∈ disagreementBonds σ ∧
        TiltedIsing.PlaquetteAdj a a') b b'

/-- Admissibility for the plane one-step setting: vertical ends, spin connectivity to the
corresponding tails, and an edge-connected full disagreement surface. -/
def AdmissibleOneStep (σ : Cube → Bool) : Prop :=
  HasVerticalEnds σ ∧
    (∀ c, σ c = true → ∃ d, OccupiedPath σ c d ∧ InOccupiedLowerTail σ d) ∧
    (∀ c, σ c = false → ∃ d, VacantPath σ c d ∧ InVacantUpperTail σ d) ∧
    DisagreementSurfaceConnected σ

/-- The set of vertical disagreement levels in a column. -/
def dotLevels (σ : Cube → Bool) (x : Square) : Set ℤ :=
  {z | column σ x z ≠ column σ x (z + 1)}

/-- The number of dots in column `x`, namely the number of vertical disagreements above it
(eq. (2.2) [`eq:dot-arrow`]). -/
noncomputable def dots (σ : Cube → Bool) (x : Square) : ℕ :=
  (dotLevels σ x).ncard

/-- The set of levels carrying an arrow directed from `x` to `y`. -/
def arrowLevels (σ : Cube → Bool) (x y : Square) : Set ℤ :=
  {z | column σ x z = false ∧ column σ y z = true}

/-- The number of arrows directed from `x` to `y`: levels with spin `−1` above `x` and `+1`
above `y` (eq. (2.2) [`eq:dot-arrow`]). -/
noncomputable def arrows (σ : Cube → Bool) (x y : Square) : ℕ :=
  (arrowLevels σ x y).ncard

/-- Dot levels are finite when the column has the prescribed vertical ends. -/
theorem dotLevels_finite {σ : Cube → Bool} {x : Square}
    (h : HasEnds (column σ x)) : (dotLevels σ x).Finite := by
  rcases h with ⟨⟨L, hL⟩, ⟨R, hR⟩⟩
  apply (Set.finite_Icc (L - 1) R).subset
  intro z hz
  simp only [Set.mem_Icc]
  constructor
  · by_contra hlt
    have hz0 : z < L := by omega
    have hz1 : z + 1 < L := by omega
    exact hz (by rw [hL z hz0, hL (z + 1) hz1])
  · by_contra hgt
    have hz0 : R ≤ z := by omega
    exact hz (by rw [hR z hz0, hR (z + 1) (by omega)])

/-- Arrow levels between two columns with prescribed vertical ends are finite. -/
theorem arrowLevels_finite {σ : Cube → Bool} {x y : Square}
    (hx : HasEnds (column σ x)) (hy : HasEnds (column σ y)) :
    (arrowLevels σ x y).Finite := by
  rcases hx with ⟨⟨Lx, hLx⟩, ⟨Rx, hRx⟩⟩
  rcases hy with ⟨⟨Ly, hLy⟩, ⟨Ry, hRy⟩⟩
  apply (Set.finite_Icc (min Lx Ly) (max Rx Ry)).subset
  intro z hz
  simp only [Set.mem_Icc]
  constructor
  · by_contra hlt
    have hzm : z < min Lx Ly := lt_of_not_ge hlt
    have hzLx : z < Lx := lt_of_lt_of_le hzm (min_le_left _ _)
    have hzLy : z < Ly := lt_of_lt_of_le hzm (min_le_right _ _)
    have := hz.1
    rw [hLx z hzLx] at this
    cases this
  · by_contra hgt
    have hMz : max Rx Ry < z := lt_of_not_ge hgt
    have hzRx : Rx ≤ z := le_trans (le_max_left _ _) (le_of_lt hMz)
    have hzRy : Ry ≤ z := le_trans (le_max_right _ _) (le_of_lt hMz)
    have := hz.2
    rw [hRy z hzRy] at this
    cases this

/-- Finiteness of the dot count under vertical ends. -/
theorem dots_finite {σ : Cube → Bool} {x : Square}
    (h : HasEnds (column σ x)) : (dotLevels σ x).Finite := dotLevels_finite h

/-- Finiteness of the arrow count under vertical ends. -/
theorem arrows_finite {σ : Cube → Bool} {x y : Square}
    (h : HasVerticalEnds σ) : (arrowLevels σ x y).Finite :=
  arrowLevels_finite (h x) (h y)

/-- The parity of the number of transitions along a finite integer interval is determined by its
endpoint spins. -/
private theorem transitionParity (ω : ℤ → Bool) (L z : ℤ) (hLz : L ≤ z) :
    Nat.bodd ((Finset.Ico L z).filter (fun k => ω k ≠ ω (k + 1))).card =
      decide (ω L ≠ ω z) := by
  exact Int.leInduction (m := L)
    (motive := fun z _ =>
      Nat.bodd ((Finset.Ico L z).filter (fun k => ω k ≠ ω (k + 1))).card =
        decide (ω L ≠ ω z))
    (by simp)
    (by
      intro z hLz ih
      have hIco : Finset.Ico L (z + 1) = insert z (Finset.Ico L z) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      cases h0 : ω L <;> cases h1 : ω z <;> cases h2 : ω (z + 1) <;>
        simp [hIco, Finset.filter_insert, Nat.bodd_add, ih, h0, h1, h2]) z hLz

/-- Under vertical ends, the dot-level set agrees with the finite transition interval bounded by
the two tails. -/
private theorem dotLevels_eq_filtered_Ico {ω : ℤ → Bool} {L R : ℤ}
    (hL : ∀ z < L, ω z = true) (hR : ∀ z ≥ R, ω z = false) (hLR : L ≤ R) :
    {z | ω z ≠ ω (z + 1)} =
      ((Finset.Ico (L - 1) R).filter (fun z => ω z ≠ ω (z + 1)) : Finset ℤ) := by
  ext z
  simp only [Finset.mem_filter, Finset.mem_Ico, Set.mem_setOf_eq, Finset.mem_coe]
  constructor
  · intro hz
    constructor
    · constructor
      · by_contra hlt
        have hz₀ : z < L - 1 := by omega
        have hz₁ : z + 1 < L := by omega
        exact hz (by rw [hL z (by omega), hL (z + 1) hz₁])
      · by_contra hgt
        have hz₀ : R ≤ z := by omega
        exact hz (by rw [hR z hz₀, hR (z + 1) (by omega)])
    · exact hz
  · rintro ⟨⟨_, _⟩, hz⟩
    exact hz

/-- Every admissible vertical column has an odd number of dots
(§2.2 [`sec:enumeration`]). -/
theorem dots_odd (σ : Cube → Bool) (hσ : AdmissibleOneStep σ) (x : Square) :
    Odd (dots σ x) := by
  classical
  rcases hσ.1 x with ⟨⟨L, hL⟩, ⟨R, hR⟩⟩
  have hLR : L ≤ R := by
    by_contra hnot
    have hRL : R < L := by omega
    have htrue := hL R hRL
    have hfalse := hR R le_rfl
    rw [htrue] at hfalse
    cases hfalse
  have hset := dotLevels_eq_filtered_Ico hL hR hLR
  have hstart : column σ x (L - 1) = true := hL (L - 1) (by omega)
  have hend : column σ x R = false := hR R le_rfl
  have hparity : Nat.bodd (dots σ x) = true := by
    rw [dots, dotLevels, hset, Set.ncard_coe_finset]
    rw [transitionParity (column σ x) (L - 1) R (by omega), hstart, hend]
    rfl
  refine ⟨(dots σ x).div2, ?_⟩
  have hdiv := Nat.bodd_add_div2 (dots σ x)
  rw [hparity] at hdiv
  simp at hdiv
  omega

/-- A vertical fiber with exactly one transition is the graph fiber whose height is the upper
cube coordinate immediately above that transition. -/
private theorem graphColumn_of_one_transition (ω : ℤ → Bool) (hω : HasEnds ω)
    (hcount : ({z | ω z ≠ ω (z + 1)} : Set ℤ).ncard = 1) :
    ∃ k, ω = fun z => decide (z < k) := by
  classical
  obtain ⟨t, ht⟩ := Set.ncard_eq_one.mp hcount
  have htransition : ω t ≠ ω (t + 1) := by
    have : t ∈ ({z | ω z ≠ ω (z + 1)} : Set ℤ) := by rw [ht]; simp
    exact this
  rcases hω with ⟨⟨L, hL⟩, ⟨R, hR⟩⟩
  have hLbound : L - 1 ≤ t := by
    by_contra hnot
    have htt : t < L - 1 := by omega
    have h0 := hL t (by omega)
    have h1 := hL (t + 1) (by omega)
    exact htransition (h0.trans h1.symm)
  have hRbound : t < R := by
    by_contra hnot
    have htr : R ≤ t := by omega
    have h0 := hR t htr
    have h1 := hR (t + 1) (by omega)
    exact htransition (h0.trans h1.symm)
  have hbefore : ∀ z, z ≤ t → ω z = true := by
    intro z hzt
    by_cases hzL : z < L
    · exact hL z hzL
    · have hLz : L - 1 ≤ z := by omega
      exact Int.leInduction (m := L - 1)
        (motive := fun n _ => n ≤ z → ω n = true)
        (by
          intro _
          exact hL (L - 1) (by omega))
        (by
          intro n hLn ih hnz
          have hne : n ≠ t := by omega
          have hnot : n ∉ ({q | ω q ≠ ω (q + 1)} : Set ℤ) := by
            rw [ht]
            simp [hne]
          have hstep : ω n = ω (n + 1) := by
            by_contra hneq
            exact hnot hneq
          calc
            ω (n + 1) = ω n := hstep.symm
            _ = true := ih (by omega)) z hLz le_rfl
  have hAtNext : ω (t + 1) = false := by
    have htval := hbefore t le_rfl
    cases hnext : ω (t + 1)
    · rfl
    · simp [htval, hnext] at htransition
  have hafter : ∀ z, t + 1 ≤ z → ω z = false := by
    intro z htz
    exact Int.leInduction (m := t + 1)
      (motive := fun n _ => n ≤ z → ω n = false)
      (by intro _; exact hAtNext)
      (by
        intro n htn ih hnz
        have hne : n ≠ t := by omega
        have hnot : n ∉ ({q | ω q ≠ ω (q + 1)} : Set ℤ) := by
          rw [ht]
          simp [hne]
        have hstep : ω n = ω (n + 1) := by
          by_contra hneq
          exact hnot hneq
        calc
          ω (n + 1) = ω n := hstep.symm
          _ = false := ih (by omega)) z htz le_rfl
  refine ⟨t + 1, funext fun z => ?_⟩
  by_cases hzt : z ≤ t
  · have hz := hbefore z hzt
    simp [hz, show z < t + 1 by omega]
  · have htz : t + 1 ≤ z := by omega
    have hz := hafter z htz
    simp [hz, show ¬ z < t + 1 by omega]

/-- `T₃(σ)=h` in the plane setting, expressed using the fiberwise Tetris map and the SOS
graph configuration. -/
def T3EqHeight (σ : Cube → Bool) (h : Square → ℤ) : Prop :=
  ∀ x z, tetris 2 σ (x.1, x.2, z) = decide (z < h x)

/-- The four face-neighbors of a square. -/
def squareNeighbors (x : Square) : Finset Square :=
  {(x.1 + 1, x.2), (x.1 - 1, x.2), (x.1, x.2 + 1), (x.1, x.2 - 1)}

/-- Both directed orientations of the four edges incident to a square. -/
def directedEdgesAt (x : Square) : Finset (Square × Square) :=
  (squareNeighbors x).image (fun y => (x, y)) ∪
    (squareNeighbors x).image (fun y => (y, x))

/-- Directed edges incident to a finite set of squares. -/
noncomputable def incidentDirectedEdges (S : Set Square) (hS : S.Finite) : Finset (Square × Square) :=
  hS.toFinset.biUnion directedEdgesAt

/-- The sum of arrow multiplicities over all directed edges incident to `S`
(§2.2 [`sec:enumeration`]), interpreted as an `ℕ` sum when `S` is finite. -/
noncomputable def arrowsOn (σ : Cube → Bool) (S : Set Square) (hS : S.Finite) : ℕ :=
  ∑ e ∈ incidentDirectedEdges S hS, arrows σ e.1 e.2

/-- The sum of dot multiplicities over a finite set of squares. -/
noncomputable def dotsOn (σ : Cube → Bool) (S : Set Square) (hS : S.Finite) : ℕ :=
  ∑ x ∈ hS.toFinset, dots σ x

/-- The SOS spin configuration associated with a plane height function; a cube is occupied
exactly below the graph (§2.2 [`sec:enumeration`]). -/
def sosSpin (h : Square → ℤ) : Cube → Bool :=
  fun c => decide (c.2.2 < h (c.1, c.2.1))

/-- The dot reference value for an SOS graph. -/
theorem dots_sosSpin (h : Square → ℤ) (x : Square) : dots (sosSpin h) x = 1 := by
  classical
  change ({z : ℤ | decide (z < h x) ≠ decide (z + 1 < h x)}).ncard = 1
  have hset : {z : ℤ | decide (z < h x) ≠ decide (z + 1 < h x)} = {h x - 1} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro hz
      by_cases hp : z < h x <;> by_cases hq : z + 1 < h x <;>
        simp [hp, hq] at hz <;> omega
    · intro hz
      subst z
      have hlt : h x - 1 < h x := by omega
      simp [hlt]
  rw [hset]
  simp

/-- A graph column has the prescribed vertical ends. -/
theorem sosSpin_hasVerticalEnds (h : Square → ℤ) : HasVerticalEnds (sosSpin h) := by
  intro x
  refine ⟨⟨h x, ?_⟩, ⟨h x, ?_⟩⟩
  · intro z hz
    simp [column, fiber, setCubeCoord, sosSpin, hz]
  · intro z hz
    simp [column, fiber, setCubeCoord, sosSpin, not_lt.mpr hz]

/-- The dot sum in the SOS reference counts one dot for every square. -/
theorem dotsOn_sosSpin (h : Square → ℤ) (S : Set Square) (hS : S.Finite) :
    dotsOn (sosSpin h) S hS = hS.toFinset.card := by
  classical
  simp [dotsOn, dots_sosSpin]

/-- The arrow reference value for an SOS graph (§2.2 [`sec:enumeration`]). -/
theorem arrows_sosSpin (h : Square → ℤ) (x y : Square) :
    arrows (sosSpin h) x y = Int.toNat (max (h y - h x) 0) := by
  classical
  change ({z : ℤ | decide (z < h x) = false ∧ decide (z < h y) = true}).ncard = _
  have hset : {z : ℤ | decide (z < h x) = false ∧ decide (z < h y) = true} =
      Set.Ico (h x) (h y) := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_Ico]
    constructor
    · intro hz
      by_cases hxz : z < h x <;> by_cases hyz : z < h y <;>
        simp [hxz, hyz] at hz ⊢ <;> omega
    · intro hz
      rcases hz with ⟨hzx, hzy⟩
      simp [not_lt.mpr hzx, hzy]
  rw [hset]
  simp only [Set.ncard_Ico, Int.card_Ico]
  omega

/-- The unoriented edge arrow count in the SOS reference. -/
theorem arrowsOn_sosSpin (h : Square → ℤ) (S : Set Square) (hS : S.Finite) :
    arrowsOn (sosSpin h) S hS =
      ∑ e ∈ incidentDirectedEdges S hS,
        Int.toNat (max (h e.2 - h e.1) 0) := by
  classical
  simp [arrowsOn, arrows_sosSpin]

/-- A one-dot column is the graph column at its charge. -/
theorem dots_eq_one_iff_graphColumn (σ : Cube → Bool) (hσ : AdmissibleOneStep σ)
    (x : Square) :
    dots σ x = 1 ↔ column σ x = fun z => decide (z < charge (column σ x)) := by
  constructor
  · intro hdots
    obtain ⟨k, hk⟩ := graphColumn_of_one_transition (column σ x) (hσ.1 x) hdots
    have hcharge : charge (column σ x) = k := by
      rw [hk]
      exact charge_graphColumn k
    rw [← hcharge] at hk
    exact hk
  · intro hcolumn
    let h : Square → ℤ := fun y => if y = x then charge (column σ x) else 0
    have hcol : column σ x = column (sosSpin h) x := by
      funext z
      change column σ x z = decide (z < h x)
      rw [hcolumn]
      simp [h]
    have hlevels : dotLevels σ x = dotLevels (sosSpin h) x := by
      ext z
      simp [dotLevels, hcol]
    calc
      dots σ x = dots (sosSpin h) x := by
        unfold dots
        rw [hlevels]
      _ = 1 := dots_sosSpin h x

/-- With prescribed Tetris height `h`, a one-dot column is the SOS graph column at `h(x)`
(§2.2 [`sec:enumeration`]). -/
theorem dots_eq_one_iff_sosGraph_of_T3 (σ : Cube → Bool) (hσ : AdmissibleOneStep σ)
    (h : Square → ℤ) (hT : T3EqHeight σ h) (x : Square) :
    dots σ x = 1 ↔ column σ x = fun z => decide (z < h x) := by
  constructor
  · intro hdots
    have hgraph := graphColumn_of_one_transition (column σ x) (hσ.1 x) hdots
    rcases hgraph with ⟨k, hk⟩
    have hFib : HasFiberEnds 2 σ := by
      intro c
      change HasEnds (column σ (c.1, c.2.1))
      exact hσ.1 (c.1, c.2.1)
    have hcut : ∀ z, decide (z < charge (column σ x)) = decide (z < h x) := by
      intro z
      have ht := (tetris_apply 2 σ hFib (x.1, x.2, z)).symm.trans (hT x z)
      have hf : fiber 2 σ (x.1, x.2, z) = column σ x := by
        funext w
        rfl
      rw [hf] at ht
      change decide (z < charge (column σ x)) = decide (z < h x)
      exact ht
    have hcharge : charge (column σ x) = h x := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hz := hcut (charge (column σ x))
        simp [hlt] at hz
      · have hz := hcut (h x)
        simp [hgt] at hz
    have hkcharge : k = charge (column σ x) := by
      calc
        k = charge (fun z : ℤ => decide (z < k)) :=
          (charge_graphColumn k).symm
        _ = charge (column σ x) := by rw [← hk]
    have hkh : k = h x := hkcharge.trans hcharge
    rw [hkh] at hk
    exact hk
  · intro hcolumn
    have hcol : column σ x = column (sosSpin h) x := by
      funext z
      rw [hcolumn]
      rfl
    have hlevels : dotLevels σ x = dotLevels (sosSpin h) x := by
      ext z
      simp [dotLevels, hcol]
    calc
      dots σ x = dots (sosSpin h) x := by
        unfold dots
        rw [hlevels]
      _ = 1 := dots_sosSpin h x

/-- The minimum of the two opposite arrow multiplicities on an edge
(eq. (2.3) [`eq:arrm`]). -/
noncomputable def arrMin (σ : Cube → Bool) (e : Square × Square) : ℕ :=
  min (arrows σ e.1 e.2) (arrows σ e.2 e.1)

/-- Vertical disagreement occurrences in a finite column region. -/
noncomputable def VerticalEnergyOccurrences (σ : Cube → Bool) (S : Set Square)
    (hS : S.Finite) (hσ : HasVerticalEnds σ) : Finset (Σ x : Square, ℤ) := by
  classical
  exact hS.toFinset.sigma (fun x => (dotLevels_finite (hσ x)).toFinset)

/-- Horizontal disagreement occurrences on edges incident to a finite column region. -/
noncomputable def HorizontalEnergyOccurrences (σ : Cube → Bool) (S : Set Square)
    (hS : S.Finite) (hσ : HasVerticalEnds σ) : Finset (Σ e : Square × Square, ℤ) := by
  classical
  exact (incidentDirectedEdges S hS).sigma (fun e =>
    (arrowLevels_finite (hσ e.1) (hσ e.2)).toFinset)

/-- The set of disagreement plaquette occurrences in the finite plane region described above. -/
noncomputable def EnergyOccurrences (σ : Cube → Bool) (S : Set Square) (hS : S.Finite)
    (hσ : HasVerticalEnds σ) :
    Finset ((Σ x : Square, ℤ) ⊕ (Σ e : Square × Square, ℤ)) := by
  classical
  exact (VerticalEnergyOccurrences σ S hS hσ).disjSum
    (HorizontalEnergyOccurrences σ S hS hσ)

/-- The energy of a finite set of columns: vertical disagreement faces above those columns and
horizontal disagreement faces across edges incident to them. This is a finite-region plane
version; frozen `TiltedIsing.isingEnergy` counts one tilted-torus period cell. -/
noncomputable def interfaceEnergyOn (σ : Cube → Bool) (S : Set Square) (hS : S.Finite)
    (hσ : HasVerticalEnds σ) : ℕ := by
  classical
  exact (EnergyOccurrences σ S hS hσ).card

/-- In a finite column region, the interface energy is the total dot count plus the total
directed-arrow count. The convention counts each horizontal disagreement bond once: its unique
direction is from the vacant cube to the occupied cube. -/
theorem energy_eq_dots_add_arrows (σ : Cube → Bool) (S : Set Square) (hS : S.Finite)
    (hσ : HasVerticalEnds σ) :
    interfaceEnergyOn σ S hS hσ = dotsOn σ S hS + arrowsOn σ S hS := by
  classical
  rw [interfaceEnergyOn, EnergyOccurrences, Finset.card_disjSum,
    VerticalEnergyOccurrences, HorizontalEnergyOccurrences,
    Finset.card_sigma, Finset.card_sigma]
  rw [dotsOn, arrowsOn]
  apply congrArg₂ Nat.add
  · apply Finset.sum_congr rfl
    intro x hx
    rw [dots]
    exact (Set.ncard_eq_toFinset_card _ (dotLevels_finite (hσ x))).symm
  · apply Finset.sum_congr rfl
    intro e he
    rw [arrows]
    exact (Set.ncard_eq_toFinset_card _ (arrowLevels_finite (hσ e.1) (hσ e.2))).symm

/-- A dot or arrow occurrence visible at a fixed grid corner. `square` indexes one of the four
incident squares; `edge` indexes one of the four incident square edges; `backward` reverses the
chosen orientation of that edge. -/
inductive CornerToken where
  | dot (square : Fin 4) (height : ℤ)
  | arrow (edge : Fin 4) (backward : Bool) (height : ℤ)
  deriving DecidableEq

/-- The four squares incident to a corner. -/
def cornerSquare (v : Square) : Fin 4 → Square := fun i =>
  ![v, (v.1 - 1, v.2), (v.1, v.2 - 1), (v.1 - 1, v.2 - 1)] i

/-- The four square edges incident to a corner, with a chosen orientation. -/
def cornerEdge (v : Square) : Fin 4 → Square × Square := fun i =>
  ![(v, (v.1 - 1, v.2)), (v, (v.1, v.2 - 1)),
    ((v.1 - 1, v.2), (v.1 - 1, v.2 - 1)),
    ((v.1, v.2 - 1), (v.1 - 1, v.2 - 1))] i

/-- A token is an actual dot or directed arrow occurrence in the diagram at corner `v`. -/
def CornerToken.Valid (σ : Cube → Bool) (v : Square) : CornerToken → Prop
  | .dot i z => column σ (cornerSquare v i) z ≠ column σ (cornerSquare v i) (z + 1)
  | .arrow i backward z =>
      let e := cornerEdge v i
      if backward then
        column σ e.2 z = false ∧ column σ e.1 z = true
      else
        column σ e.1 z = false ∧ column σ e.2 z = true

/-- The actual local dot-and-arrow occurrences at a corner. -/
abbrev CornerOccurrence (σ : Cube → Bool) (v : Square) :=
  {t : CornerToken // t.Valid σ v}

/-- The weak order and tie restriction at one corner. Heights are doubled, so dots at integer
heights and arrows at half-integer heights cannot tie (Definition 2.6 [`def:decorated`]). -/
structure CornerDecoration (σ : Cube → Bool) (v : Square) where
  rank : CornerOccurrence σ v → ℤ
  tiedDotArrowNever : ∀ a b, rank a = rank b →
    (∃ i z, a.1 = .dot i z) → (∃ i d z, b.1 = .arrow i d z) → False
  tiedDotsDifferentSquares : ∀ a b, a ≠ b → rank a = rank b →
    ∀ i j z w, a.1 = .dot i z → b.1 = .dot j w → i ≠ j
  tiedArrowsDifferentEdges : ∀ a b, a ≠ b → rank a = rank b →
    ∀ i j d e z w, a.1 = .arrow i d z → b.1 = .arrow j e w → i ≠ j

/-- A decorated dot-and-arrow diagram consists of the interface diagram and a weak order of its
actual dot and arrow occurrences at every corner (Definition 2.6 [`def:decorated`]). -/
structure DecoratedDiagram where
  spin : Cube → Bool
  admissible : AdmissibleOneStep spin
  cornerOrder : ∀ v : Square, CornerDecoration spin v

/-- The weak order relation stored by a corner decoration. -/
def CornerDecoration.le {σ : Cube → Bool} {v : Square}
    (D : CornerDecoration σ v) (a b : CornerOccurrence σ v) : Prop := D.rank a ≤ D.rank b

/-- Build the decoration induced by the vertical coordinate of each face center. -/
noncomputable def cornerDecorationOf (σ : Cube → Bool) (v : Square) : CornerDecoration σ v where
  rank a := match a.1 with
    | .dot _ z => 2 * z
    | .arrow _ _ z => 2 * z + 1
  tiedDotArrowNever := by
    intro a b hab ha hb
    rcases ha with ⟨i, z, ha⟩
    rcases hb with ⟨j, d, w, hb⟩
    simp only [ha, hb] at hab
    omega
  tiedDotsDifferentSquares := by
    intro a b hab habRank i j z w ha hb
    simp only [ha, hb] at habRank
    have hzw : z = w := by omega
    intro hij
    subst j
    subst w
    have htok : a.1 = b.1 := by rw [ha, hb]
    apply hab
    exact Subtype.ext htok
  tiedArrowsDifferentEdges := by
    intro a b hab habRank i j d e z w ha hb
    simp only [ha, hb] at habRank
    have hzw : z = w := by omega
    intro hij
    subst j
    subst w
    cases d <;> cases e
    · have htok : a.1 = b.1 := by rw [ha, hb]
      apply hab
      exact Subtype.ext htok
    · have hv₁ : column σ (cornerEdge v i).1 z = false ∧
          column σ (cornerEdge v i).2 z = true := by
        simpa [CornerToken.Valid, ha] using a.2
      have hv₂ : column σ (cornerEdge v i).2 z = false ∧
          column σ (cornerEdge v i).1 z = true := by
        simpa [CornerToken.Valid, hb] using b.2
      simp_all
    · have hv₁ : column σ (cornerEdge v i).2 z = false ∧
          column σ (cornerEdge v i).1 z = true := by
        simpa [CornerToken.Valid, ha] using a.2
      have hv₂ : column σ (cornerEdge v i).1 z = false ∧
          column σ (cornerEdge v i).2 z = true := by
        simpa [CornerToken.Valid, hb] using b.2
      simp_all
    · have htok : a.1 = b.1 := by rw [ha, hb]
      apply hab
      exact Subtype.ext htok

/-- The interface-to-decoration map; its corner orders are induced by the vertical coordinate
of the face centers (§2.2 [`sec:enumeration`]). -/
noncomputable def toDecorated (σ : Cube → Bool) (hσ : AdmissibleOneStep σ) : DecoratedDiagram where
  spin := σ
  admissible := hσ
  cornerOrder := cornerDecorationOf σ

/-- The height order never ties a dot to an arrow. -/
theorem dot_arrow_order_never_ties (σ : Cube → Bool) (v : Square)
    (D : CornerDecoration σ v)
    (a b : CornerOccurrence σ v) (ha : ∃ i z, a.1 = .dot i z)
    (hb : ∃ i d z, b.1 = .arrow i d z) : D.rank a ≠ D.rank b := by
  intro hEq
  exact D.tiedDotArrowNever a b hEq ha hb

/-- On a run with no intervening vertical disagreement in either column, all arrows have the
same direction (§2.2 [`sec:enumeration`]). -/
theorem arrowRun_constant_direction (σ : Cube → Bool) (hσ : AdmissibleOneStep σ)
    (x y : Square) (hxy : SqAdj x y) (a b : ℤ)
    (hRun : a ≤ b ∧ ∀ z, a ≤ z → z < b →
      column σ x z = column σ x (z + 1) ∧ column σ y z = column σ y (z + 1))
    (p q : ℤ) (hp : a ≤ p ∧ p ≤ b) (hq : a ≤ q ∧ q ≤ b) :
    (column σ x p = false ∧ column σ y p = true) ↔
      (column σ x q = false ∧ column σ y q = true) := by
  rcases hRun with ⟨hab, hstable⟩
  have hcol : ∀ z, a ≤ z → z ≤ b → column σ x z = column σ x a ∧
      column σ y z = column σ y a := by
    intro z hz0 hzb
    constructor
    · exact Int.leInduction (m := a)
        (motive := fun n hn => ∀ hnb : n ≤ b, column σ x n = column σ x a)
        (by intro _; rfl)
        (fun n hna ih hnb => by
          have hs := (hstable n hna (by omega)).1
          calc
            column σ x (n + 1) = column σ x n := hs.symm
            _ = column σ x a := ih (by omega)) z hz0 hzb
    · exact Int.leInduction (m := a)
        (motive := fun n hn => ∀ hnb : n ≤ b, column σ y n = column σ y a)
        (by intro _; rfl)
        (fun n hna ih hnb => by
          have hs := (hstable n hna (by omega)).2
          calc
            column σ y (n + 1) = column σ y n := hs.symm
            _ = column σ y a := ih (by omega)) z hz0 hzb
  have hp' := hcol p hp.1 hp.2
  have hq' := hcol q hq.1 hq.2
  rw [hp'.1, hp'.2, hq'.1, hq'.2]

/-- The set of squares with more than one vertical disagreement; these are exactly the columns
that can differ from the graph column when the Tetris image is prescribed
(§2.2 [`sec:enumeration`]). -/
def defectSupport (σ : Cube → Bool) : Set Square := {x | 1 < dots σ x}

/-- Connected components of the defect support use square `∗`-adjacency, including corner
contacts (§2.2 [`sec:enumeration`]). -/
def DefectComponent (σ : Cube → Bool) (a b : Square) : Prop :=
  Relation.ReflTransGen (fun x y => x ∈ defectSupport σ ∧ y ∈ defectSupport σ ∧ SqStarAdj x y) a b

/-- The defect support is exactly the set of columns differing from the SOS graph when the
Tetris image is prescribed (§2.2 [`sec:enumeration`]). -/
theorem defectSupport_eq_columns_differ (σ : Cube → Bool) (hσ : AdmissibleOneStep σ)
    (h : Square → ℤ) (hT : T3EqHeight σ h) :
    defectSupport σ = {x | column σ x ≠ fun z => decide (z < h x)} := by
  ext x
  constructor
  · intro hx heq
    change 1 < dots σ x at hx
    have hone := (dots_eq_one_iff_sosGraph_of_T3 σ hσ h hT x).2 heq
    omega
  · intro hx
    change column σ x ≠ fun z => decide (z < h x) at hx
    change 1 < dots σ x
    by_contra hnot
    have hodd := dots_odd σ hσ x
    rcases hodd with ⟨k, hk⟩
    have hone : dots σ x = 1 := by omega
    have heq := (dots_eq_one_iff_sosGraph_of_T3 σ hσ h hT x).1 hone
    exact hx heq

/-- The source's graph-column characterization is the graph criterion for a one-dot column. -/
def OneDotIsGraphColumn (σ : Cube → Bool) (x : Square) : Prop :=
  dots σ x = 1 → column σ x = fun z => decide (z < charge (column σ x))

/-- One-square neighborhood for the square `∗`-distance
(§2.2 [`sec:enumeration`]). -/
noncomputable def sqStarDistToSet (x : Square) (D : Set Square) : WithTop ℕ :=
  sInf ((fun y => (sqStarDist x y : WithTop ℕ)) '' D)

/-- `D† = {x : dist_*(x,D) ≤ 1}`. -/
def nbhd1 (D : Set Square) : Set Square := {x | sqStarDistToSet x D ≤ 1}

/-- `D‡ = {x : dist_*(x,D) ≤ 2}`. -/
def nbhd2 (D : Set Square) : Set Square := {x | sqStarDistToSet x D ≤ 2}

end TiltedIsing.Impl.Tetris

end
