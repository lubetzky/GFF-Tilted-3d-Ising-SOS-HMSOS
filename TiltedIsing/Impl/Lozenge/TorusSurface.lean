-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusHeight
public import TiltedIsing.Impl.Lozenge.TorusCardinality
public import TiltedIsing.Impl.Lozenge.Projection

/-!
# The stepped surface and monodromy of a torus matching

The inverse matching-to-surface construction in §3.3.5 [`sec:interface-perturbations`]. The normalization fixes the last occupied cube of the diagonal
fiber through the origin. No positive orientation-density hypothesis is used.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open TiltedIsing.Impl.Tetris

/-- The two orders around a triangular cell give the same diagonal increment.
Only one of the first two orientations can occur at a black triangle. -/
theorem matchingHeight_diagonal {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (p : HexCoord) :
    matchingHeight M (p+(1,1)) = matchingHeight M p +
      (if M.val (blackVertex p) = 2 then 0 else -1) := by
  have hN : M.val (whiteVertex (p+(1,0))) = 1 ↔ M.val (blackVertex p) = 1 := by
    simpa [lozengeNeighbor, honeycombNeighborCoord, blackVertex, whiteVertex] using
      M.choice_neighbor_iff (blackVertex p) 1
  have hn := matchingHeight_north M (p+(1,0))
  have he := matchingHeight_east M p
  rw [show p+(1,0)+(0,1) = p+(1,1) by ext <;> simp] at hn
  simp only [matchingEastStep, matchingNorthStep, hN] at he hn
  split_ifs at he hn ⊢ <;> omega

/-- The integer cube at diagonal coordinates `p` and diagonal level `k`. -/
def matchingCube (p : HexCoord) (k : ℤ) : ℤ × ℤ × ℤ := (p.1+k,p.2+k,k)

/-- Occupancy below the globally integrated matching height, §3.3.5 [`sec:interface-perturbations`].
This definition covers frozen sectors as well as sectors with three positive counts. -/
def matchingSurface {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L)
    (c : ℤ × ℤ × ℤ) : Bool := decide (c.2.2 ≤ matchingHeight M (diagProj c))

/-- The matching surface has occupied and vacant ends in the diagonal direction. -/
theorem matchingSurface_diagonal_ends {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (p : HexCoord) (k : ℤ) :
    matchingSurface M (matchingCube p k) = decide (k ≤ matchingHeight M p) := by
  simp [matchingSurface, matchingCube, diagProj]

/-- The inverse construction is a coordinatewise monotone stepped surface. -/
theorem matchingSurface_monotone {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) : Monotone3 (matchingSurface M) := by
  intro c i hc
  have hc' : c.2.2 ≤ matchingHeight M (diagProj c) := by
    simpa only [matchingSurface, decide_eq_true_eq] using hc
  change decide ((c-unitVec i).2.2 ≤ matchingHeight M (diagProj (c-unitVec i))) = true
  rw [decide_eq_true_eq]
  fin_cases i
  · have h := matchingHeight_east M (diagProj (c-unitVec 0))
    have hp : diagProj (c-unitVec 0)+(1,0) = diagProj c := by
      ext <;> simp [diagProj, unitVec] <;> ring
    rw [hp] at h
    have hs : matchingEastStep M (diagProj (c-unitVec 0)) ≤ 0 := by
      unfold matchingEastStep; split_ifs <;> omega
    simp only [unitVec, Prod.snd_sub, Prod.mk_sub_mk] at *
    dsimp at *
    omega
  · have h := matchingHeight_north M (diagProj (c-unitVec 1))
    have hp : diagProj (c-unitVec 1)+(0,1) = diagProj c := by
      ext <;> simp [diagProj, unitVec] <;> ring
    rw [hp] at h
    have hs : matchingNorthStep M (diagProj (c-unitVec 1)) ≤ 0 := by
      unfold matchingNorthStep; split_ifs <;> omega
    simp only [unitVec, Prod.snd_sub, Prod.mk_sub_mk] at *
    dsimp at *
    omega
  · have h := matchingHeight_diagonal M (diagProj c)
    have hp : diagProj (c-unitVec 2) = diagProj c+(1,1) := by
      ext <;> simp [diagProj, unitVec] <;> ring
    rw [← hp] at h
    have hs : (-1 : ℤ) ≤ if M.val (blackVertex (diagProj c)) = 2 then 0 else -1 := by
      split_ifs <;> omega
    simp only [unitVec, Prod.snd_sub, Prod.mk_sub_mk] at *
    dsimp at *
    omega

/-- The lifted plaquette at black triangle `p`. The three cases are the three
successive faces around that triangle, with the chosen face fixed by its normal. -/
def matchingFaceCube {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L)
    (p : HexCoord) : ℤ × ℤ × ℤ :=
  matchingCube p (matchingHeight M p) +
    (if M.val (blackVertex p) = 0 then 0
     else if M.val (blackVertex p) = 1 then unitVec 0 else unitVec 0 + unitVec 1)

/-- Every matched lozenge is the projection of its explicitly lifted unit face. -/
theorem matchingFaceCube_edge {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (p : HexCoord) :
    plaquetteEdge (matchingFaceCube M p) (M.val (blackVertex p)) =
      (blackVertex p, M.mate (blackVertex p)) := by
  have hv : M.val (blackVertex p) = 0 ∨ M.val (blackVertex p) = 1 ∨
      M.val (blackVertex p) = 2 := by omega
  rcases hv with hv | hv | hv <;>
    simp only [matchingFaceCube, hv, Fin.reduceEq, ite_true, ite_false] <;>
    simp only [PeriodicHoneycombMatching.mate, hv] <;>
    rcases p with ⟨x,y⟩ <;>
    simp [lozengeNeighbor,
      plaquetteEdge, matchingCube, diagProj, unitVec, honeycombNeighborCoord,
      blackVertex, whiteVertex, Prod.mk_add_mk, add_comm] <;> ring_nf <;> simp

/-- A face lifted from a matched lozenge is on the constructed surface. -/
theorem matchingFaceCube_surface {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (p : HexCoord) :
    IsSurfacePlaquette (matchingSurface M) (matchingFaceCube M p)
      (M.val (blackVertex p)) := by
  rcases p with ⟨x,y⟩
  have he := matchingHeight_east M (x,y)
  have hn := matchingHeight_north M ((x,y)+(1,0))
  have hd := matchingHeight_diagonal M (x,y)
  have hN : M.val (whiteVertex ((x,y)+(1,0))) = 1 ↔ M.val (blackVertex (x,y)) = 1 := by
    simpa [lozengeNeighbor, honeycombNeighborCoord, blackVertex, whiteVertex] using
      M.choice_neighbor_iff (blackVertex (x,y)) 1
  simp only [matchingEastStep, matchingNorthStep, hN] at he hn
  have hv : M.val (blackVertex (x,y)) = 0 ∨ M.val (blackVertex (x,y)) = 1 ∨
      M.val (blackVertex (x,y)) = 2 := by omega
  rcases hv with hv | hv | hv <;>
    simp [IsSurfacePlaquette, matchingSurface, matchingFaceCube, hv, matchingCube,
      unitVec, diagProj, Prod.mk_add_mk] at he hn hd ⊢ <;>
    ring_nf at he hn hd ⊢ <;> omega

/-- There are no additional surface faces beyond the matching's lifted faces. -/
theorem matchingSurface_face {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (c : ℤ × ℤ × ℤ) (i : Fin 3)
    (hc : IsSurfacePlaquette (matchingSurface M) c i) :
    ∃ p : HexCoord, M.val (blackVertex p) = i ∧ c = matchingFaceCube M p := by
  rcases c with ⟨x,y,z⟩
  have hc' := hc
  simp only [IsSurfacePlaquette, matchingSurface, decide_eq_true_eq, decide_eq_false_iff_not,
    not_le] at hc'
  fin_cases i
  · let p : HexCoord := (x-z,y-z)
    have he := matchingHeight_east M p
    have hk : z ≤ matchingHeight M p ∧ matchingHeight M (p+(1,0)) < z := by
      simpa [p, diagProj, unitVec, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hc'
    have hv : M.val (blackVertex p) = 0 := by
      unfold matchingEastStep at he
      split_ifs at he <;> omega
    have hz : z = matchingHeight M p := by simp [matchingEastStep, hv] at he; omega
    refine ⟨p, hv, ?_⟩
    simp only [matchingFaceCube, hv, ite_true, add_zero]
    dsimp [matchingCube, p] at *
    ext <;> dsimp <;> omega
  · let p : HexCoord := (x-z-1,y-z)
    have he := matchingHeight_east M p
    have hn := matchingHeight_north M (p+(1,0))
    have hN : M.val (whiteVertex (p+(1,0))) = 1 ↔ M.val (blackVertex p) = 1 := by
      simpa [lozengeNeighbor, honeycombNeighborCoord, blackVertex, whiteVertex] using
        M.choice_neighbor_iff (blackVertex p) 1
    have hk : z ≤ matchingHeight M (p+(1,0)) ∧
        matchingHeight M (p+(1,0)+(0,1)) < z := by
      simpa [p, diagProj, unitVec, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hc'
    simp only [matchingNorthStep, hN] at hn
    have hv : M.val (blackVertex p) = 1 := by split_ifs at hn <;> omega
    have hz : z = matchingHeight M p := by simp [matchingEastStep, hv] at he; simp [hv] at hn; omega
    refine ⟨p, hv, ?_⟩
    simp only [matchingFaceCube, hv, Fin.reduceEq, ite_false, ite_true]
    dsimp [matchingCube, p, unitVec] at *
    ext <;> dsimp <;> omega
  · let p : HexCoord := (x-z-1,y-z-1)
    have hd := matchingHeight_diagonal M p
    have hk : z ≤ matchingHeight M (p+(1,1)) ∧ matchingHeight M p < z+1 := by
      simpa [p, diagProj, unitVec, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hc'
    have hv : M.val (blackVertex p) = 2 := by split_ifs at hd <;> omega
    have hz : z = matchingHeight M p := by simp [hv] at hd; omega
    refine ⟨p, hv, ?_⟩
    simp only [matchingFaceCube, hv, Fin.reduceEq, ite_false]
    dsimp [matchingCube, p, unitVec] at *
    ext <;> dsimp <;> omega

/-- Projection of the constructed stepped surface is exactly the given plane
matching, with each face represented by its black endpoint. -/
theorem matchingSurface_image {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) :
    surfacePlaquetteImage (matchingSurface M) =
      Set.range (fun p : HexCoord => (blackVertex p, M.mate (blackVertex p))) := by
  ext e
  constructor
  · rintro ⟨⟨⟨c,i⟩,hc⟩, rfl⟩
    obtain ⟨p,hi,hc⟩ := matchingSurface_face M c i hc
    exact ⟨p, by simpa only [surfacePlaquetteEdge, hc, ← hi] using (matchingFaceCube_edge M p).symm⟩
  · rintro ⟨p,rfl⟩
    exact ⟨⟨(matchingFaceCube M p, M.val (blackVertex p)), matchingFaceCube_surface M p⟩,
      matchingFaceCube_edge M p⟩

/-- Period offsets preserve the entire constructed configuration. -/
theorem matchingSurface_periodic {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (t : L) (c : ℤ × ℤ × ℤ) :
    matchingSurface M (c+matchingPeriodHom M t) = matchingSurface M c := by
  have hp : diagProj (c+matchingPeriodHom M t) = diagProj c+t.val := by
    change diagonalProjection (c+matchingPeriodHom M t) = _
    rw [map_add, matchingPeriodHom_projection]
    rfl
  simp only [matchingSurface, hp, matchingHeight_translate M t t.property]
  change decide (c.2.2+matchingHeight M t ≤ matchingHeight M (diagProj c)+matchingHeight M t) = _
  simp

/-- Translating the black coordinate by a period translates its face by `g_M`.
This makes the lifted-face definition of monodromy explicit. -/
theorem matchingFaceCube_translate {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (t : L) (p : HexCoord) :
    matchingFaceCube M (p+t.val) = matchingFaceCube M p + matchingPeriodHom M t := by
  have hv : M.val (blackVertex (p+t.val)) = M.val (blackVertex p) := by
    simpa [translateHex, blackVertex] using M.choice_translate t t.property (blackVertex p)
  simp only [matchingFaceCube, hv, matchingHeight_translate M t t.property]
  change matchingCube (p+t.val) (matchingHeight M p+matchingHeight M t) + _ = _
  unfold matchingCube matchingPeriodHom
  ext <;> simp <;> ring

/-- The chosen period is the unique surface displacement with that prescribed
projection. In particular the constructed period lattice is intrinsic. -/
theorem matchingPeriodHom_unique {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (t : L) (v : ℤ × ℤ × ℤ)
    (hv : diagonalProjection v = t.val)
    (hp : ∀ c, matchingSurface M (c+v) = matchingSurface M c) :
    v = matchingPeriodHom M t := by
  have h₀ := hp 0
  have h₁ := hp (1,1,1)
  have hp₁ : diagProj ((1,1,1)+v) = t.val := by
    change diagonalProjection ((1,1,1)+v) = _
    rw [map_add, hv]
    change (0 : HexCoord)+t.val = t.val
    simp
  have hbase : matchingSurface M 0 = true := by
    change decide ((0 : ℤ) ≤ matchingHeight M 0) = true
    simp
  have hnext : matchingSurface M (1,1,1) = false := by
    change decide ((1 : ℤ) ≤ matchingHeight M 0) = false
    simp
  rw [zero_add, hbase] at h₀
  rw [hnext] at h₁
  have hlow : v.2.2 ≤ matchingHeight M t.val := by
    simpa only [matchingSurface, show diagProj v = t.val from hv, decide_eq_true_eq] using h₀
  have hhigh : matchingHeight M t.val < v.2.2+1 := by
    simpa only [matchingSurface, hp₁, Prod.snd_add, decide_eq_false_iff_not, not_le,
      add_comm (1 : ℤ)] using h₁
  have hz : v.2.2 = matchingHeight M t.val := by omega
  change (v.1-v.2.2,v.2.1-v.2.2) = t.val at hv
  have hx := congrArg Prod.fst hv
  have hy := congrArg Prod.snd hv
  change v = (t.val.1+matchingHeight M t, t.val.2+matchingHeight M t, matchingHeight M t)
  ext <;> dsimp at * <;> omega

/-- The source period-lattice definition, §3.3.5 [`sec:interface-perturbations`], on the fixed diagonal
torus. The numerical regime is inherited from its standing local-embedding
convention (§3.1.3 [`sec:periodic-hmsos`]). The surface is reconstructed from the matching,
including frozen sectors; neither integrability nor existence of a surface is
assumed. `lozengeCount` counts the normal of each lifted face by
`matchingFaceCube_edge` and `plaquetteEdge_orientation`. -/
theorem periodLatticeDefinition (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    let P := honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M
    Monotone3 (matchingSurface P) ∧
      surfacePlaquetteImage (matchingSurface P) =
        Set.range (fun p : HexCoord => (blackVertex p, P.mate (blackVertex p))) ∧
      (∀ p k, matchingSurface P (matchingCube p k) = decide (k ≤ matchingHeight P p)) ∧
      (∀ t : diagonalLattice n Θ₁ Θ₂,
        diagonalProjection (matchingPeriodHom P t) = t.val ∧
        (∀ c, matchingSurface P (c+matchingPeriodHom P t) = matchingSurface P c) ∧
        (∀ v, diagonalProjection v = t.val →
          (∀ c, matchingSurface P (c+v) = matchingSurface P c) → v = matchingPeriodHom P t)) ∧
      matchingPeriodLattice P = (matchingPeriodHom P).range ∧
      ∑ i : Fin 3, lozengeCount n Θ₁ Θ₂ M i = torusArea n Θ₁ Θ₂ := by
  dsimp only
  let P := honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M
  exact ⟨matchingSurface_monotone P, matchingSurface_image P,
    matchingSurface_diagonal_ends P,
    fun t => ⟨matchingPeriodHom_projection P t, matchingSurface_periodic P t,
      fun v hv hp => matchingPeriodHom_unique P t v hv hp⟩,
    rfl, lozengeCount_sum n Θ₁ Θ₂ M⟩

end TiltedIsing.Impl.Lozenge

end

/-!
## `sec:interface-perturbed-positive-completion#period-lattice-definition`

```lean
theorem periodLatticeDefinition (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    let P := honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M
    Monotone3 (matchingSurface P) ∧
      surfacePlaquetteImage (matchingSurface P) =
        Set.range (fun p : HexCoord => (blackVertex p, P.mate (blackVertex p))) ∧
      (∀ p k, matchingSurface P (matchingCube p k) = decide (k ≤ matchingHeight P p)) ∧
      (∀ t : diagonalLattice n Θ₁ Θ₂,
        diagonalProjection (matchingPeriodHom P t) = t.val ∧
        (∀ c, matchingSurface P (c+matchingPeriodHom P t) = matchingSurface P c) ∧
        (∀ v, diagonalProjection v = t.val →
          (∀ c, matchingSurface P (c+v) = matchingSurface P c) → v = matchingPeriodHom P t)) ∧
      matchingPeriodLattice P = (matchingPeriodHom P).range ∧
      ∑ i : Fin 3, lozengeCount n Θ₁ Θ₂ M i = torusArea n Θ₁ Θ₂
```

- Physical periods / Λ = ΥΓ: the domain `diagonalLattice n Θ₁ Θ₂` of every `t` is the image of the physical lattice.
- Positive period parameters: `n Θ₁ Θ₂ : ℕ+`. The numerical `hn` is inherited from the standing local-embedding convention, §3.1.3 [`sec:periodic-hmsos`].
- For each perfect matching: `(M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))`.
- Fix one lifted face: `matchingHeight` is normalized at the origin (`matchingHeight_zero`); `matchingFaceCube` fixes the chosen face with its matching normal.
- The matching lifts to a monotone stepped surface: `Monotone3 (matchingSurface P)` and the exact `surfacePlaquetteImage` equality.
- The two diagonal ends: the clause for all `p k` gives occupancy exactly at levels `k ≤ matchingHeight P p`.
- The period homomorphism: `matchingPeriodHom P` has type `diagonalLattice n Θ₁ Θ₂ →+ (ℤ × ℤ × ℤ)` by definition.
- Υg_M(λ) = λ: `diagonalProjection (matchingPeriodHom P t) = t.val`.
- Actual surface periods and intrinsic offsets: the two clauses following the projection equation give configuration invariance and uniqueness among displacements with the prescribed projection.
- Γ_M = g_M(Λ): `matchingPeriodLattice P = (matchingPeriodHom P).range`.
- N_i counts faces normal to x_i: `lozengeCount` counts the orientation of each black triangle; `matchingFaceCube_edge` and `plaquetteEdge_orientation` identify this with the normal of its lifted unit face.
- ∑ N_i = N₀ = n(n+Θ₁+Θ₂): the final equality, with `torusArea` unfolded as in `TorusCardinality`.
-/

/-!

```text
'TiltedIsing.Impl.Lozenge.periodLatticeDefinition' depends on axioms: [propext, Classical.choice, Quot.sound]
```
-/
