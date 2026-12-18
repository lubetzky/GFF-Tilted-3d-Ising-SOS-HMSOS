-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusLift
public import TiltedIsing.Impl.Lozenge.TorusPatternCount

/-!
# Small lifts on the diagonal torus

The geometric lift in the proof of Lemma 4.10 [`lem:periodic-locality`] is the inverse of diagonal projection
inside an embedded ball. The metric estimates are independent of the
combinatorics of the pattern.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open TiltedIsing.Impl.Tetris

/-- Real coordinates of an integer cube displacement. -/
def realCubeVector (c : ℤ × ℤ × ℤ) : Fin 3 → ℝ := fun i => cubeCoord c i

/-- The diagonal chart of a real translated cube displacement. -/
theorem diagonalCoordinates_realCube_add (x : Fin 3 → ℝ) (c : ℤ × ℤ × ℤ) :
    diagonalCoordinates (x+realCubeVector c) = diagonalCoordinates x+realHex (diagProj c) := by
  ext <;> simp [diagonalCoordinates, realCubeVector, cubeCoord, diagProj, realHex] <;> ring

/-- The real surface is invariant under the matching's lifted periods. -/
theorem matchingSteppedSurface_translate {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (t : L) {x : Fin 3 → ℝ}
    (hx : OnSteppedSurface (matchingSurface M) x) :
    OnSteppedSurface (matchingSurface M) (x+realCubeVector (matchingPeriodHom M t)) := by
  obtain ⟨c,i,hc,hx⟩ := hx
  refine ⟨c+matchingPeriodHom M t,i,?_,?_⟩
  · constructor
    · simpa only [matchingSurface_periodic] using hc.1
    · rw [add_right_comm c (matchingPeriodHom M t) (unitVec i), matchingSurface_periodic]
      exact hc.2
  · constructor
    · have hi := hx.1
      fin_cases i <;> simp [OnCubeFace, realCubeVector, cubeCoord] at hi ⊢ <;> linarith
    · intro k hk
      have hi := hx.2 k hk
      have he : cubeCoord (c+matchingPeriodHom M t) k =
          cubeCoord c k + cubeCoord (matchingPeriodHom M t) k := by
        fin_cases k <;> rfl
      rw [he, Int.cast_add]
      simpa [realCubeVector, add_sub_add_right_eq_sub] using hi

/-- Projection of the real stepped surface to the fixed diagonal torus. -/
def surfaceTorusProjection (n Θ₁ Θ₂ : ℕ+) (x : Fin 3 → ℝ) : FlatDiagonalTorus n Θ₁ Θ₂ :=
  flatTorusProjection n Θ₁ Θ₂ (diagonalCoordinates x)

/-- Every planar representative of a surface point has a unique surface lift. -/
theorem matchingSteppedSurface_lift_representative (n Θ₁ Θ₂ : ℕ+)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    {x : Fin 3 → ℝ} (hx : OnSteppedSurface (matchingSurface M) x)
    (p : DiagonalPoint)
    (hp : flatTorusProjection n Θ₁ Θ₂ p = surfaceTorusProjection n Θ₁ Θ₂ x) :
    ∃ y : Fin 3 → ℝ, OnSteppedSurface (matchingSurface M) y ∧ diagonalCoordinates y = p := by
  have hm := QuotientAddGroup.eq_iff_sub_mem.mp hp
  obtain ⟨t,ht,he⟩ := hm
  let t' : diagonalLattice n Θ₁ Θ₂ := ⟨t,ht⟩
  refine ⟨x+realCubeVector (matchingPeriodHom M t'), matchingSteppedSurface_translate M t' hx, ?_⟩
  rw [diagonalCoordinates_realCube_add]
  have hproj := matchingPeriodHom_projection M t'
  change diagProj (matchingPeriodHom M t') = t at hproj
  rw [hproj]
  change realHex t = p-diagonalCoordinates x at he
  rw [he]
  abel

/-- Closed flat distance at most `D`, using arbitrary covering representatives.
For this lattice quotient this is the usual flat metric bound. -/
def FlatWithin (n Θ₁ Θ₂ : ℕ+) (p q : FlatDiagonalTorus n Θ₁ Θ₂) (D : ℝ) : Prop :=
  ∃ x y : DiagonalPoint, flatTorusProjection n Θ₁ Θ₂ x = p ∧
    flatTorusProjection n Θ₁ Θ₂ y = q ∧ periodDistance true x y ≤ D

/-- Diameter at most `D` in the flat metric, the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
def HasFlatDiameter (n Θ₁ Θ₂ : ℕ+) (P : Set (FlatDiagonalTorus n Θ₁ Θ₂)) (D : ℝ) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, FlatWithin n Θ₁ Θ₂ p q D

/-- The local planar lift, normalized by a covering representative of a point
of the pattern. It includes all surface points over the pattern inside the
chosen radius-`D` ball, not just plaquette centers. -/
def surfacePatternLift (n Θ₁ Θ₂ : ℕ+)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (P : Set (FlatDiagonalTorus n Θ₁ Θ₂)) (center : DiagonalPoint) (D : ℝ) : Set (Fin 3 → ℝ) :=
  {x | OnSteppedSurface (matchingSurface M) x ∧ surfaceTorusProjection n Θ₁ Θ₂ x ∈ P ∧
    periodDistance true (diagonalCoordinates x) center ≤ D}

/-- The coordinate diameter of two points in the same covering ball is at most
six times its radius. This is uniform in every lattice and every matching. -/
theorem coordinateLength_le_of_periodDistance_le {p q center : DiagonalPoint} {D : ℝ}
    (hp : periodDistance true p center ≤ D) (hq : periodDistance true q center ≤ D) :
    coordinateLength (p-q) ≤ 6*D := by
  have hp' := (periodDistance_comparison true p center).1
  have hq' := (periodDistance_comparison true q center).1
  have hx := abs_sub_le p.1 center.1 q.1
  have hy := abs_sub_le p.2 center.2 q.2
  rw [abs_sub_comm center.1 q.1] at hx
  rw [abs_sub_comm center.2 q.2] at hy
  dsimp [coordinateLength] at *
  linarith

/-- A local lift has uniformly bounded full and transverse coordinate diameter.
The full ℓ¹ bound also controls ordinary Euclidean diameter. -/
theorem surfacePatternLift_diameter (n Θ₁ Θ₂ : ℕ+)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (P : Set (FlatDiagonalTorus n Θ₁ Θ₂)) (center : DiagonalPoint) (D : ℝ)
    {x y : Fin 3 → ℝ}
    (hx : x ∈ surfacePatternLift n Θ₁ Θ₂ M P center D)
    (hy : y ∈ surfacePatternLift n Θ₁ Θ₂ M P center D) :
    (∑ i : Fin 3, |x i-y i|) ≤ 90*D ∧
      |x 1-y 1|+|x 2-y 2| ≤ 90*D := by
  have hc := coordinateLength_le_of_periodDistance_le hx.2.2 hy.2.2
  have hd := (periodDistance_comparison true (diagonalCoordinates x) (diagonalCoordinates y)).2
  have h := steppedSurface_lipschitz (matchingSurface_monotone M) hx.1 hy.1
  constructor
  · linarith
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
    change |x 0-y 0|+(|x 1-y 1|+|x 2-y 2|) ≤ _ at h
    linarith [abs_nonneg (x 0-y 0)]

/-- Diagonal distance depends only on the difference of representatives. -/
theorem periodDistance_diagonal_eq_of_sub_eq {p q u v : DiagonalPoint}
    (h : p-q = u-v) : periodDistance true p q = periodDistance true u v := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  dsimp at h₁ h₂
  simp only [periodDistance, Bool.true_eq, ite_true, triangularDistanceSq, h₁, h₂]

/-- A short quotient displacement can be represented relative to any fixed lift
of its endpoint. -/
theorem flatWithin_representative (n Θ₁ Θ₂ : ℕ+) {p : FlatDiagonalTorus n Θ₁ Θ₂}
    (center : DiagonalPoint) {D : ℝ}
    (h : FlatWithin n Θ₁ Θ₂ p (flatTorusProjection n Θ₁ Θ₂ center) D) :
    ∃ u : DiagonalPoint, flatTorusProjection n Θ₁ Θ₂ u = p ∧ periodDistance true u center ≤ D := by
  obtain ⟨a,b,ha,hb,hd⟩ := h
  refine ⟨a-b+center, ?_, ?_⟩
  · change (QuotientAddGroup.mk' _) (a-b+center) = p
    rw [map_add, map_sub]
    change flatTorusProjection n Θ₁ Θ₂ a-flatTorusProjection n Θ₁ Θ₂ b+
      flatTorusProjection n Θ₁ Θ₂ center = p
    rw [ha,hb,sub_add_cancel]
  · have he : a-b+center-center = a-b := by abel
    rw [periodDistance_diagonal_eq_of_sub_eq he]
    exact hd

/-- Diagonal projection is injective on the entire real monotone boundary. -/
theorem steppedSurface_projection_injective {σ : ℤ × ℤ × ℤ → Bool}
    (hσ : Monotone3 σ) {x y : Fin 3 → ℝ}
    (hx : OnSteppedSurface σ x) (hy : OnSteppedSurface σ y)
    (he : diagonalCoordinates x = diagonalCoordinates y) : x = y := by
  have h := steppedSurface_lipschitz hσ hx hy
  rw [he] at h
  have hd : periodDistance true (diagonalCoordinates y) (diagonalCoordinates y) = 0 := by
    simp [periodDistance, triangularDistanceSq]
  rw [hd,mul_zero] at h
  funext i
  have hi : |x i-y i| ≤ ∑ j : Fin 3, |x j-y j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (x j-y j)) (Finset.mem_univ i)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hi.trans h) (abs_nonneg _)))

/-- Small covering balls inject into the flat diagonal torus. -/
theorem flatTorus_injectiveOn_ball (n Θ₁ Θ₂ : ℕ+) (center : DiagonalPoint) (D : ℝ)
    (hD : 6*D < (n : ℕ)) :
    Set.InjOn (flatTorusProjection n Θ₁ Θ₂) {p | periodDistance true p center ≤ D} := by
  intro p hp q hq he
  have hm := QuotientAddGroup.eq_iff_sub_mem.mp he
  obtain ⟨t,ht,het⟩ := hm
  have hc := coordinateLength_le_of_periodDistance_le hp hq
  by_cases hz : t = 0
  · subst t
    change realHex 0 = p-q at het
    have hzero : realHex 0 = (0 : DiagonalPoint) := by ext <;> norm_num [realHex]
    rw [hzero] at het
    exact sub_eq_zero.mp het.symm
  · have hs := diagonalLattice_shortest n Θ₁ Θ₂ t ht hz
    have hs' : ((n : ℕ) : ℝ) ≤ coordinateLength (realHex t) := by
      dsimp [coordinateLength, realHex]
      exact_mod_cast hs
    change realHex t = p-q at het
    rw [het] at hs'
    linarith

/-- The local lift is a bijective lift of any region lying on the matching's
projected surface. There is no extra path-independence or lifting hypothesis. -/
theorem surfacePatternLift_bijOn (n Θ₁ Θ₂ : ℕ+)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (P : Set (FlatDiagonalTorus n Θ₁ Θ₂))
    (hP : P ⊆ surfaceTorusProjection n Θ₁ Θ₂ '' {x | OnSteppedSurface (matchingSurface M) x})
    (center : DiagonalPoint) (hcenter : flatTorusProjection n Θ₁ Θ₂ center ∈ P)
    (D : ℝ) (hD : 6*D < (n : ℕ)) (hdiam : HasFlatDiameter n Θ₁ Θ₂ P D) :
    Set.BijOn (surfaceTorusProjection n Θ₁ Θ₂) (surfacePatternLift n Θ₁ Θ₂ M P center D) P := by
  refine ⟨fun _ hx => hx.2.1, ?_, ?_⟩
  · intro x hx y hy he
    apply steppedSurface_projection_injective (matchingSurface_monotone M) hx.1 hy.1
    exact flatTorus_injectiveOn_ball n Θ₁ Θ₂ center D hD hx.2.2 hy.2.2 he
  · intro p hp
    obtain ⟨u,hu,hud⟩ := flatWithin_representative n Θ₁ Θ₂ center (hdiam p hp _ hcenter)
    obtain ⟨x,hx,hxp⟩ := hP hp
    obtain ⟨y,hy,hyu⟩ := matchingSteppedSurface_lift_representative n Θ₁ Θ₂ M hx u (hu.trans hxp.symm)
    refine ⟨y, ⟨hy, ?_, ?_⟩, ?_⟩
    · simpa only [surfaceTorusProjection, hyu, hu] using hp
    · simpa only [hyu] using hud
    · simpa only [surfaceTorusProjection, hyu] using hu

/-- A finite torus pattern occurring in the given matching, recorded on the
quotient edge carrier. -/
def TorusSurfacePattern {n Θ₁ Θ₂ : ℕ+}
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂)) :=
  {P : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) //
    ∀ e ∈ P, e ∈ M.descend.subgraph.edgeSet}

/-- The region of a pattern is the projection of its matched unit faces.
The matching-to-face correspondence is `matchingFaceCube_edge`; hence every
edge in the typed carrier is represented, including edges crossing a period. -/
def torusSurfacePatternRegion {n Θ₁ Θ₂ : ℕ+}
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂)) (P : TorusSurfacePattern M) :
    Set (FlatDiagonalTorus n Θ₁ Θ₂) :=
  {z | ∃ p : HexCoord, ∃ x : Fin 3 → ℝ,
    s(quotientHex (diagonalLattice n Θ₁ Θ₂) (blackVertex p),
      quotientHex (diagonalLattice n Θ₁ Θ₂) (M.mate (blackVertex p))) ∈ P.val ∧
    OnCubeFace (matchingFaceCube M p) (M.val (blackVertex p)) x ∧
    surfaceTorusProjection n Θ₁ Θ₂ x = z}

/-- Pattern regions lie on the projected stepped surface, by construction. -/
theorem torusSurfacePatternRegion_subset {n Θ₁ Θ₂ : ℕ+}
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂)) (P : TorusSurfacePattern M) :
    torusSurfacePatternRegion M P ⊆
      surfaceTorusProjection n Θ₁ Θ₂ '' {x | OnSteppedSurface (matchingSurface M) x} := by
  rintro z ⟨p,x,_,hx,hz⟩
  exact ⟨x, ⟨_,_,matchingFaceCube_surface M p,hx⟩,hz⟩

/-- The small-pattern geometric lift bound of the proof of Lemma 4.10 [`lem:periodic-locality`]. The constants
are chosen from the compact slope range before the matching and the pattern.
Connectivity is stated on the triangle-support graph. The conclusion
actually holds for every such small region, without using connectivity.
The lift controls whole unit-face points, not merely centers. -/
theorem periodicLocality_liftDiameter (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ η : ℝ, 0 < η ∧ ∀ n Θ₁ Θ₂ : ℕ+,
      (((Θ₁ : ℕ) : ℝ)/(n : ℕ), ((Θ₂ : ℕ) : ℝ)/(n : ℕ)) ∈ K →
      ∀ (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
        (P : TorusSurfacePattern M),
      ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce
        (TorusPatterns.lozengePatternSupport P.val : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected →
      HasFlatDiameter n Θ₁ Θ₂ (torusSurfacePatternRegion M P) (η*(n : ℕ)) →
      ∀ center : DiagonalPoint, flatTorusProjection n Θ₁ Θ₂ center ∈ torusSurfacePatternRegion M P →
        Set.BijOn (surfaceTorusProjection n Θ₁ Θ₂)
          (surfacePatternLift n Θ₁ Θ₂ M (torusSurfacePatternRegion M P) center (η*(n : ℕ)))
          (torusSurfacePatternRegion M P) ∧
        (∀ x ∈ surfacePatternLift n Θ₁ Θ₂ M (torusSurfacePatternRegion M P) center (η*(n : ℕ)),
          ∀ y ∈ surfacePatternLift n Θ₁ Θ₂ M (torusSurfacePatternRegion M P) center (η*(n : ℕ)),
          (∑ i : Fin 3, |x i-y i|) ≤ 90*(η*(n : ℕ)) ∧
            |x 1-y 1|+|x 2-y 2| ≤ 90*(η*(n : ℕ))) ∧
        Set.InjOn (flatTorusProjection n Θ₁ Θ₂)
          {p | periodDistance true p center ≤ 4*(η*(n : ℕ))} ∧
        (∀ v ∈ transverseLattice n Θ₁ Θ₂, v ≠ 0 →
          90*(η*(n : ℕ)) < periodDistance false (realHex v) 0 / 10) := by
  obtain ⟨c,hc,hshort⟩ := periodicHmsos_shortest K hK
  let η := min (1/100 : ℝ) (c/3600)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  refine ⟨η,hη,?_⟩
  intro n Θ₁ Θ₂ hs M P _hconn hdiam center hcenter
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have he : η ≤ 1/100 := min_le_left _ _
  have hc' : η ≤ c/3600 := min_le_right _ _
  have hD : 6*(η*(n : ℕ)) < (n : ℕ) := by nlinarith
  refine ⟨surfacePatternLift_bijOn n Θ₁ Θ₂ M _ (torusSurfacePatternRegion_subset M P)
    center hcenter _ hD hdiam, ?_, ?_, ?_⟩
  · intro x hx y hy
    exact surfacePatternLift_diameter n Θ₁ Θ₂ M _ center _ hx hy
  · exact flatTorus_injectiveOn_ball n Θ₁ Θ₂ center _ (by nlinarith)
  · intro v hv hne
    have h := (hshort n Θ₁ Θ₂ hs v hne).1 hv
    nlinarith

end TiltedIsing.Impl.Lozenge

end

/-!
## `lem:periodic-locality#lift-diameter`

```lean
theorem periodicLocality_liftDiameter (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ η : ℝ, 0 < η ∧ ∀ n Θ₁ Θ₂ : ℕ+,
      (((Θ₁ : ℕ) : ℝ)/(n : ℕ), ((Θ₂ : ℕ) : ℝ)/(n : ℕ)) ∈ K →
      ∀ (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
        (P : TorusSurfacePattern M),
      ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce
        (TorusPatterns.lozengePatternSupport P.val : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected →
      HasFlatDiameter n Θ₁ Θ₂ (torusSurfacePatternRegion M P) (η*(n : ℕ)) →
      ∀ center : DiagonalPoint, flatTorusProjection n Θ₁ Θ₂ center ∈ torusSurfacePatternRegion M P →
        Set.BijOn (surfaceTorusProjection n Θ₁ Θ₂)
          (surfacePatternLift n Θ₁ Θ₂ M (torusSurfacePatternRegion M P) center (η*(n : ℕ)))
          (torusSurfacePatternRegion M P) ∧
        (∀ x ∈ surfacePatternLift n Θ₁ Θ₂ M (torusSurfacePatternRegion M P) center (η*(n : ℕ)),
          ∀ y ∈ surfacePatternLift n Θ₁ Θ₂ M (torusSurfacePatternRegion M P) center (η*(n : ℕ)),
          (∑ i : Fin 3, |x i-y i|) ≤ 90*(η*(n : ℕ)) ∧
            |x 1-y 1|+|x 2-y 2| ≤ 90*(η*(n : ℕ))) ∧
        Set.InjOn (flatTorusProjection n Θ₁ Θ₂)
          {p | periodDistance true p center ≤ 4*(η*(n : ℕ))} ∧
        (∀ v ∈ transverseLattice n Θ₁ Θ₂, v ≠ 0 →
          90*(η*(n : ℕ)) < periodDistance false (realHex v) 0 / 10)
```

- Compact physical slopes: `(K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)` and the displayed slope-membership hypothesis.
- η_* depends only on K: `∃ η, 0 < η ∧ ∀ n Θ₁ Θ₂, ...`, before the period parameters, matching, and pattern.
- The pattern occurs in a torus matching: `M : PeriodicHoneycombMatching ...` and `P : TorusSurfacePattern M`; the latter is a finite subset of edges of `M.descend` on the quotient carrier.
- Connected torus pattern: connectivity of the quotient honeycomb induced on `lozengePatternSupport P.val`.
- diam(P) ≤ η_* n: `HasFlatDiameter ... (torusSurfacePatternRegion M P) (η*(n : ℕ))`.
- Each choice of a lift: `∀ center`, with its projection in the pattern region.
- The planar lift: `Set.BijOn ... (surfacePatternLift ...) (torusSurfacePatternRegion M P)`.
- Uniform Lipschitz control: `steppedSurface_lipschitz` proves full coordinate ℓ¹ distance ≤ 15 times the diagonal Euclidean distance; the node uses its consequence for every pair of whole-face points of the lift.
- Lifted plaquette and transverse diameter ≤ Cη_*n: the two inequalities for every `x,y` in the lift, with absolute `C = 90`.
- Ball of radius 4η_*n embeds: the `Set.InjOn` clause for `periodDistance true p center ≤ 4*(η*(n : ℕ))`.
- Less than one tenth of the shortest transverse period: the final strict inequality, for every nonzero `v` in `transverseLattice`.
-/

/-!

```text
'TiltedIsing.Impl.Lozenge.periodicLocality_liftDiameter' depends on axioms: [propext, Classical.choice, Quot.sound]
```
-/
