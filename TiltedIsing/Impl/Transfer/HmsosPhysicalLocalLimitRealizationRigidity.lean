-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRealizationTransport

/-! # Common-lift rigidity on the whole planar reference carrier

§6.3.1 [`sec:hmsos-reconstruction`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. Two ended monotone surfaces
with the same full tiling differ by one common integer diagonal lift.
The generic geometric edge calculations below follow the already
compiled finite-volume calculations in `RootingUniqueLiftBijectionQuotient`.
No periodicity assumption is needed.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem diagonalSurfaceHeight_east_bounds (σ : Cube → Bool)
    (hmono : Monotone3 σ) (hends : ∀ p, HasEnds (diagonalSurfaceFiber σ p))
    (p : HexCoord) :
    diagonalSurfaceHeight σ p - 1 ≤ diagonalSurfaceHeight σ (p + (1, 0)) ∧
      diagonalSurfaceHeight σ (p + (1, 0)) ≤ diagonalSurfaceHeight σ p := by
  let q := diagonalSurfaceHeight σ
  have hcut := diagonalSurfaceFiber_height_iff σ hmono hends
  change q p - 1 ≤ q (p + (1, 0)) ∧ q (p + (1, 0)) ≤ q p
  constructor
  · by_contra hlt
    have hbelow : q (p + (1, 0)) < q p - 1 := by omega
    have htrue' : q p - 1 < q p := by omega
    have htrue : diagonalSurfaceFiber σ p (q p - 1) = true :=
      (hcut p (q p - 1)).2 (by simpa [q] using htrue')
    have hstep := hmono (matchingCube p (q p - 1)) 1 htrue
    have hstep' := hmono (matchingCube p (q p - 1) - TiltedIsing.unitVec 1) 2 hstep
    have heq : matchingCube p (q p - 1) - TiltedIsing.unitVec 1 -
        TiltedIsing.unitVec 2 = matchingCube (p + (1, 0)) (q p - 2) := by
      ext <;> simp [matchingCube, TiltedIsing.unitVec] <;> omega
    rw [heq] at hstep'
    have hfalse' : ¬ (q p - 2 < q (p + (1, 0))) := by omega
    have hfalse := (hcut (p + (1, 0)) (q p - 2)).not.mpr
      (by simpa [q] using hfalse')
    change ¬ σ (matchingCube (p + (1, 0)) (q p - 2)) = true at hfalse
    exact hfalse hstep'
  · by_contra hlt
    have habove : q p < q (p + (1, 0)) := by omega
    have htrue : diagonalSurfaceFiber σ (p + (1, 0)) (q p) = true :=
      (hcut (p + (1, 0)) (q p)).2 (by simpa [q] using habove)
    have hstep := hmono (matchingCube (p + (1, 0)) (q p)) 0 htrue
    have heq : matchingCube (p + (1, 0)) (q p) - TiltedIsing.unitVec 0 =
        matchingCube p (q p) := by
      ext <;> simp [matchingCube, TiltedIsing.unitVec] <;> omega
    rw [heq] at hstep
    have hnot : ¬ (q p < q p) := by omega
    have hfalse := (hcut p (q p)).not.mpr (by simpa [q] using hnot)
    change ¬ σ (matchingCube p (q p)) = true at hfalse
    exact hfalse hstep
private theorem diagonalSurfaceHeight_north_bounds (σ : Cube → Bool)
    (hmono : Monotone3 σ) (hends : ∀ p, HasEnds (diagonalSurfaceFiber σ p))
    (p : HexCoord) :
    diagonalSurfaceHeight σ p - 1 ≤ diagonalSurfaceHeight σ (p + (0, 1)) ∧
      diagonalSurfaceHeight σ (p + (0, 1)) ≤ diagonalSurfaceHeight σ p := by
  let q := diagonalSurfaceHeight σ
  have hcut := diagonalSurfaceFiber_height_iff σ hmono hends
  change q p - 1 ≤ q (p + (0, 1)) ∧ q (p + (0, 1)) ≤ q p
  constructor
  · by_contra hlt
    have hbelow : q (p + (0, 1)) < q p - 1 := by omega
    have htrue' : q p - 1 < q p := by omega
    have htrue : diagonalSurfaceFiber σ p (q p - 1) = true :=
      (hcut p (q p - 1)).2 (by simpa [q] using htrue')
    have hstep := hmono (matchingCube p (q p - 1)) 0 htrue
    have hstep' := hmono (matchingCube p (q p - 1) - TiltedIsing.unitVec 0) 2 hstep
    have heq : matchingCube p (q p - 1) - TiltedIsing.unitVec 0 -
        TiltedIsing.unitVec 2 = matchingCube (p + (0, 1)) (q p - 2) := by
      ext <;> simp [matchingCube, TiltedIsing.unitVec] <;> omega
    rw [heq] at hstep'
    have hfalse' : ¬ (q p - 2 < q (p + (0, 1))) := by omega
    have hfalse := (hcut (p + (0, 1)) (q p - 2)).not.mpr
      (by simpa [q] using hfalse')
    change ¬ σ (matchingCube (p + (0, 1)) (q p - 2)) = true at hfalse
    exact hfalse hstep'
  · by_contra hlt
    have habove : q p < q (p + (0, 1)) := by omega
    have htrue : diagonalSurfaceFiber σ (p + (0, 1)) (q p) = true :=
      (hcut (p + (0, 1)) (q p)).2 (by simpa [q] using habove)
    have hstep := hmono (matchingCube (p + (0, 1)) (q p)) 1 htrue
    have heq : matchingCube (p + (0, 1)) (q p) - TiltedIsing.unitVec 1 =
        matchingCube p (q p) := by
      ext <;> simp [matchingCube, TiltedIsing.unitVec] <;> omega
    rw [heq] at hstep
    have hnot : ¬ (q p < q p) := by omega
    have hfalse := (hcut p (q p)).not.mpr (by simpa [q] using hnot)
    change ¬ σ (matchingCube p (q p)) = true at hfalse
    exact hfalse hstep
private theorem diagonalSurfaceEdge0_mem_iff (σ : Cube → Bool)
    (hmono : Monotone3 σ) (hends : ∀ p, HasEnds (diagonalSurfaceFiber σ p))
    (p : HexCoord) :
    (blackVertex p, whiteVertex (p - (0, 1))) ∈ surfacePlaquetteImage σ ↔
      diagonalSurfaceHeight σ (p + (1, 0)) = diagonalSurfaceHeight σ p - 1 := by
  let q := diagonalSurfaceHeight σ
  have hcut := diagonalSurfaceFiber_height_iff σ hmono hends
  have hb := diagonalSurfaceHeight_east_bounds σ hmono hends p
  constructor
  · intro he
    obtain ⟨⟨⟨c, i⟩, hc⟩, hEdge⟩ := Set.mem_range.mp he
    have hi : i = 0 := by
      have h := congrArg (fun e : HexVertex × HexVertex => edgeOrientation e.1 e.2) hEdge
      calc
        i = edgeOrientation (plaquetteEdge c i).1 (plaquetteEdge c i).2 :=
          (plaquetteEdge_orientation c i).symm
        _ = edgeOrientation (blackVertex p) (whiteVertex (p - (0, 1))) := by
          simpa [surfacePlaquetteEdge] using h
        _ = 0 := by
          simpa [honeycombNeighborCoord] using edgeOrientation_blackNeighbor p 0
    subst i
    have hdiag : diagProj c = p := by
      have h := congrArg (fun e : HexVertex × HexVertex => e.1) hEdge
      change blackVertex (diagProj c) = blackVertex p at h
      exact congrArg Prod.fst h
    have hcEq : c = matchingCube p c.2.2 := by
      rcases c with ⟨x, y, z⟩
      change (x - z, y - z) = p at hdiag
      rcases p with ⟨a, b⟩
      simp only [Prod.mk.injEq] at hdiag
      ext <;> simp [matchingCube] <;> omega
    rw [hcEq] at hc
    have htrue' : c.2.2 < q p := by
      have ht := (hcut p c.2.2).1 hc.1
      simpa [q] using ht
    have hfalse' : ¬ c.2.2 < q (p + (1, 0)) := by
      intro hlt
      have ht := (hcut (p + (1, 0)) c.2.2).2 hlt
      change σ (matchingCube (p + (1, 0)) c.2.2) = true at ht
      have heq' : matchingCube (p + (1, 0)) c.2.2 =
          matchingCube p c.2.2 + TiltedIsing.unitVec 0 := by
        ext <;> simp [matchingCube, TiltedIsing.unitVec] <;> omega
      rw [heq', hc.2] at ht
      cases ht
    have hq : q (p + (1, 0)) = q p - 1 := by
      dsimp [q] at htrue' hfalse' hb ⊢
      omega
    exact hq
  · intro hdrop
    let k := q p - 1
    have hface : IsSurfacePlaquette σ (matchingCube p k) 0 := by
      constructor
      · have hlt : k < q p := by dsimp [k]; omega
        have ht := (hcut p k).2 (by simpa [q] using hlt)
        simpa [diagonalSurfaceFiber, k, matchingCube] using ht
      · have hdrop' : q (p + (1, 0)) = q p - 1 := by simpa [q] using hdrop
        have hlt : ¬ k < q (p + (1, 0)) := by rw [hdrop']; dsimp [k]; omega
        have ht := (hcut (p + (1, 0)) k).not.mpr (by simpa [q] using hlt)
        have heq : matchingCube p k + TiltedIsing.unitVec 0 =
            matchingCube (p + (1, 0)) k := by
          ext <;> simp [matchingCube, TiltedIsing.unitVec] <;> omega
        simpa [diagonalSurfaceFiber, heq] using ht
    refine ⟨⟨⟨matchingCube p k, 0⟩, hface⟩, ?_⟩
    simp [surfacePlaquetteEdge, plaquetteEdge, matchingCube, diagProj, k,
      blackVertex, whiteVertex]
private theorem diagonalSurfaceEdge1_mem_iff (σ : Cube → Bool)
    (hmono : Monotone3 σ) (hends : ∀ p, HasEnds (diagonalSurfaceFiber σ p))
    (p : HexCoord) :
    (blackVertex (p - (1, 0)), whiteVertex p) ∈ surfacePlaquetteImage σ ↔
      diagonalSurfaceHeight σ (p + (0, 1)) = diagonalSurfaceHeight σ p - 1 := by
  let q := diagonalSurfaceHeight σ
  have hcut := diagonalSurfaceFiber_height_iff σ hmono hends
  have hb := diagonalSurfaceHeight_north_bounds σ hmono hends p
  constructor
  · intro he
    obtain ⟨⟨⟨c, i⟩, hc⟩, hEdge⟩ := Set.mem_range.mp he
    have hi : i = 1 := by
      have h := congrArg (fun e : HexVertex × HexVertex => edgeOrientation e.1 e.2) hEdge
      calc
        i = edgeOrientation (plaquetteEdge c i).1 (plaquetteEdge c i).2 :=
          (plaquetteEdge_orientation c i).symm
        _ = edgeOrientation (blackVertex (p - (1, 0))) (whiteVertex p) := by
          simpa [surfacePlaquetteEdge] using h
        _ = 1 := by
          have hp : p - (1, 0) + (1, 0) = p := by ext <;> simp <;> omega
          have hbase := edgeOrientation_blackNeighbor (p - (1, 0)) 1
          change edgeOrientation (blackVertex (p - (1, 0)))
            (whiteVertex (p - (1, 0) + (1, 0))) = 1 at hbase
          rw [hp] at hbase
          exact hbase
    subst i
    have hdiag : diagProj c = p := by
      have h := congrArg (fun e : HexVertex × HexVertex => e.2) hEdge
      change whiteVertex (diagProj c) = whiteVertex p at h
      have h' := congrArg Prod.fst h
      exact h'
    have hcEq : c = matchingCube p c.2.2 := by
      rcases c with ⟨x, y, z⟩
      change (x - z, y - z) = p at hdiag
      rcases p with ⟨a, b⟩
      simp only [Prod.mk.injEq] at hdiag
      ext <;> simp [matchingCube] <;> omega
    rw [hcEq] at hc
    have htrue' : c.2.2 < q p := by
      have ht := (hcut p c.2.2).1 hc.1
      simpa [q] using ht
    have hfalse' : ¬ c.2.2 < q (p + (0, 1)) := by
      intro hlt
      have ht := (hcut (p + (0, 1)) c.2.2).2 hlt
      change σ (matchingCube (p + (0, 1)) c.2.2) = true at ht
      have heq' : matchingCube (p + (0, 1)) c.2.2 =
          matchingCube p c.2.2 + TiltedIsing.unitVec 1 := by
        ext <;> simp [matchingCube, TiltedIsing.unitVec] <;> omega
      rw [heq', hc.2] at ht
      cases ht
    have hq : q (p + (0, 1)) = q p - 1 := by
      dsimp [q] at htrue' hfalse' hb ⊢
      omega
    exact hq
  · intro hdrop
    let k := q p - 1
    have hface : IsSurfacePlaquette σ (matchingCube p k) 1 := by
      constructor
      · have hlt : k < q p := by dsimp [k]; omega
        have ht := (hcut p k).2 (by simpa [q] using hlt)
        simpa [diagonalSurfaceFiber, k, matchingCube] using ht
      · have hdrop' : q (p + (0, 1)) = q p - 1 := by simpa [q] using hdrop
        have hlt : ¬ k < q (p + (0, 1)) := by rw [hdrop']; dsimp [k]; omega
        have ht := (hcut (p + (0, 1)) k).not.mpr (by simpa [q] using hlt)
        have heq : matchingCube p k + TiltedIsing.unitVec 1 =
            matchingCube (p + (0, 1)) k := by
          ext <;> simp [matchingCube, TiltedIsing.unitVec] <;> omega
        simpa [diagonalSurfaceFiber, heq] using ht
    refine ⟨⟨⟨matchingCube p k, 1⟩, hface⟩, ?_⟩
    simp [surfacePlaquetteEdge, plaquetteEdge, matchingCube, diagProj, k,
      blackVertex, whiteVertex]

/-- Coordinate ends and monotonicity give diagonal ends without a torus
or a quantitative slope hypothesis. -/
theorem hmsosPlanarReference_diagonalEnds (φ : PlanarFootprintReference) :
    ∀ p, HasEnds (diagonalSurfaceFiber φ.spin p) := by
  intro p
  obtain ⟨⟨L, hL⟩, ⟨R, hR⟩⟩ := φ.ends 0 (p.1, p.2, 0)
  refine ⟨⟨min (L - 1 - p.1) 0, ?_⟩, ⟨max (R - p.1) 0, ?_⟩⟩
  · intro k hk
    have hbase : φ.spin (L - 1, p.2, 0) = true := hL (L - 1) (by omega)
    have h := hmsosPlanarReference_antitone_cube φ
      (show matchingCube p k ≤ (L - 1, p.2, 0) by
        change p.1 + k ≤ L - 1 ∧ p.2 + k ≤ p.2 ∧ k ≤ 0
        exact ⟨by omega, by omega, by omega⟩)
    exact le_antisymm le_top (hbase ▸ h)
  · intro k hk
    have hbase : φ.spin (R, p.2, 0) = false := hR R le_rfl
    have h := hmsosPlanarReference_antitone_cube φ
      (show (R, p.2, 0) ≤ matchingCube p k by
        change R ≤ p.1 + k ∧ p.2 ≤ p.2 + k ∧ 0 ≤ k
        exact ⟨by omega, by omega, by omega⟩)
    exact le_antisymm (hbase ▸ h) bot_le

/-- Monotone spins with diagonal ends and the same tiling have diagonal
graph cutoffs with the same increments. -/
theorem hmsosMonotoneSpin_diagonalHeight_difference
    (φ τ : Cube → Bool) (hφ : Monotone3 φ) (hτ : Monotone3 τ)
    (heφ : ∀ p, HasEnds (diagonalSurfaceFiber φ p))
    (heτ : ∀ p, HasEnds (diagonalSurfaceFiber τ p))
    (ht : surfacePlaquetteImage φ = surfacePlaquetteImage τ) (p : HexCoord) :
    diagonalSurfaceHeight φ p - diagonalSurfaceHeight τ p =
      diagonalSurfaceHeight φ 0 - diagonalSurfaceHeight τ 0 := by
  have hsteps (p : HexCoord) :
      (diagonalSurfaceHeight φ (p + (1, 0)) - diagonalSurfaceHeight τ (p + (1, 0)) =
        diagonalSurfaceHeight φ p - diagonalSurfaceHeight τ p) ∧
      (diagonalSurfaceHeight φ (p + (0, 1)) - diagonalSurfaceHeight τ (p + (0, 1)) =
        diagonalSurfaceHeight φ p - diagonalSurfaceHeight τ p) := by
    have he0 : (diagonalSurfaceHeight φ (p + (1, 0)) = diagonalSurfaceHeight φ p - 1) ↔
        (diagonalSurfaceHeight τ (p + (1, 0)) = diagonalSurfaceHeight τ p - 1) := by
      rw [← diagonalSurfaceEdge0_mem_iff φ hφ heφ,
        ← diagonalSurfaceEdge0_mem_iff τ hτ heτ]
      exact Set.ext_iff.mp ht _
    have he1 : (diagonalSurfaceHeight φ (p + (0, 1)) = diagonalSurfaceHeight φ p - 1) ↔
        (diagonalSurfaceHeight τ (p + (0, 1)) = diagonalSurfaceHeight τ p - 1) := by
      rw [← diagonalSurfaceEdge1_mem_iff φ hφ heφ,
        ← diagonalSurfaceEdge1_mem_iff τ hτ heτ]
      exact Set.ext_iff.mp ht _
    have hφ0 := diagonalSurfaceHeight_east_bounds φ hφ heφ p
    have hτ0 := diagonalSurfaceHeight_east_bounds τ hτ heτ p
    have hφ1 := diagonalSurfaceHeight_north_bounds φ hφ heφ p
    have hτ1 := diagonalSurfaceHeight_north_bounds τ hτ heτ p
    constructor <;> omega
  let d : HexCoord → ℤ := fun p => diagonalSurfaceHeight φ p - diagonalSurfaceHeight τ p -
    (diagonalSurfaceHeight φ 0 - diagonalSurfaceHeight τ 0)
  have haxis : ∀ y, d (0, y) = 0 := by
    apply int_eq_zero_of_step
    · change diagonalSurfaceHeight φ 0 - diagonalSurfaceHeight τ 0 -
        (diagonalSurfaceHeight φ 0 - diagonalSurfaceHeight τ 0) = 0
      omega
    · intro y
      have h := (hsteps (0, y)).2
      dsimp [d]
      simpa only [Prod.mk_add_mk, zero_add] using congrArg (fun v => v -
        (diagonalSurfaceHeight φ 0 - diagonalSurfaceHeight τ 0)) h
  have hall : d p = 0 := by
    apply int_eq_zero_of_step (fun x => d (x, p.2)) (haxis p.2)
    intro x
    have h := (hsteps (x, p.2)).1
    dsimp [d]
    simpa only [Prod.mk_add_mk, add_zero] using congrArg (fun v => v -
      (diagonalSurfaceHeight φ 0 - diagonalSurfaceHeight τ 0)) h
  dsimp [d] at hall
  omega

/-- The diagonal graph cutoffs of two proper references with the same
tiling have the same increments. -/
theorem hmsosPlanarReference_diagonalHeight_difference
    (φ τ : PlanarFootprintReference) (ht : φ.tiling = τ.tiling) (p : HexCoord) :
    diagonalSurfaceHeight φ.spin p - diagonalSurfaceHeight τ.spin p =
      diagonalSurfaceHeight φ.spin 0 - diagonalSurfaceHeight τ.spin 0 :=
  hmsosMonotoneSpin_diagonalHeight_difference φ.spin τ.spin φ.monotone τ.monotone
    (hmsosPlanarReference_diagonalEnds φ) (hmsosPlanarReference_diagonalEnds τ) ht p

/-- Diagonal ends suffice to identify two monotone realizations of the
same tiling up to a single common height shift. -/
theorem hmsosMonotoneSpin_commonLiftShift
    (φ τ : Cube → Bool) (hφ : Monotone3 φ) (hτ : Monotone3 τ)
    (heφ : ∀ p, HasEnds (diagonalSurfaceFiber φ p))
    (heτ : ∀ p, HasEnds (diagonalSurfaceFiber τ p))
    (ht : surfacePlaquetteImage φ = surfacePlaquetteImage τ) :
    ∃ k : ℤ, ∀ c : Cube, τ c = φ (c + (k, k, k)) := by
  let k := diagonalSurfaceHeight φ 0 - diagonalSurfaceHeight τ 0
  refine ⟨k, ?_⟩
  intro c
  have hheight := hmsosMonotoneSpin_diagonalHeight_difference φ τ hφ hτ heφ heτ ht (diagProj c)
  have hc : matchingCube (diagProj c) c.2.2 = c := by
    ext <;> simp [matchingCube, diagProj]
  have hc' : matchingCube (diagProj c) (c.2.2 + k) = c + (k, k, k) := by
    ext <;> simp [matchingCube, diagProj] <;> ring
  have hτ := diagonalSurfaceFiber_height_iff τ hτ heτ (diagProj c) c.2.2
  have hφ := diagonalSurfaceFiber_height_iff φ hφ heφ (diagProj c) (c.2.2 + k)
  change τ (matchingCube (diagProj c) c.2.2) = true ↔ _ at hτ
  change φ (matchingCube (diagProj c) (c.2.2 + k)) = true ↔ _ at hφ
  rw [hc] at hτ
  rw [hc'] at hφ
  have hi : τ c = true ↔ φ (c + (k, k, k)) = true := by
    rw [hτ, hφ]
    dsimp [k] at *
    omega
  cases h₁ : τ c <;> cases h₂ : φ (c + (k, k, k)) <;> simp_all

/-- Equal tilings determine one simultaneous diagonal shift on every
cube, rather than separate shifts for individual observed marks. -/
theorem hmsosPlanarReference_commonLiftShift
    (φ τ : PlanarFootprintReference) (ht : φ.tiling = τ.tiling) :
    ∃ k : ℤ, ∀ c : Cube, τ.spin c = φ.spin (c + (k, k, k)) :=
  hmsosMonotoneSpin_commonLiftShift φ.spin τ.spin φ.monotone τ.monotone
    (hmsosPlanarReference_diagonalEnds φ) (hmsosPlanarReference_diagonalEnds τ) ht

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction statements

These declarations are geometric or law-transport construction helpers
for the proof of Lemma 6.15 [`lem:physical-reconstruction`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. They do not
register `#apply-reconstruction`, the physical-local-limit parent, or
the physical-GFF transfer parent.

* Reference, matching and family parameters range over their whole
  displayed carriers. The families retain full finite supports and
  changed-cube sets, including every sorting height.
* Every displayed finite window, coordinate, integer shift and period is
  universally quantified in the order printed in its header. A fixed
  patch embedding threshold is chosen after that patch and before all
  sufficiently large periods. This is not a uniform defect-size cutoff.
* `hshift` and `ht` express actual common-lift or tiling identities.
  Their use on canonical realizations is discharged by the proved
  rigidity and raw-matching identities. They are helper comparison
  conditions, not new premises of a source parent theorem.
* `hmono` is the actual fiber's retained physical monotonicity;
  `hsheet` is the exact faithful observation-sheet predicate.
  `hinj`, `hcover`, `href`, `hq`, `hdots`, and `hcolumns`, when present,
  are the explicitly displayed geometric or finite certificate
  conditions. The stronger embedded-window theorem discharges query
  sheet membership from canonical quotient injectivity.
* `hvalid` and `hmarg`, when present, are the support conclusion of the
  exact joint statement and the proved reference-marginal equality. No
  auxiliary stationary physical coupling is assumed.
* `hw` is precisely the actual admissible winding regime. Its positive
  first limiting slope gives divergence of the first winding; the
  second winding is unrestricted in the fixed-window injection bound.
* Each final proposition below is the exact proved conclusion: whole
  law equality, simultaneous family/observation transport, clopen cover,
  actual embedded list/spin/height agreement, or eventual canonical
  quotient injectivity, as indicated by its docstring.

### `hmsosPlanarReference_diagonalEnds`

```lean
theorem hmsosPlanarReference_diagonalEnds (φ : PlanarFootprintReference) :
    ∀ p, HasEnds (diagonalSurfaceFiber φ.spin p)
```

### `hmsosPlanarReference_diagonalHeight_difference`

```lean
theorem hmsosPlanarReference_diagonalHeight_difference
    (φ τ : PlanarFootprintReference) (ht : φ.tiling = τ.tiling) (p : HexCoord) :
    diagonalSurfaceHeight φ.spin p - diagonalSurfaceHeight τ.spin p =
      diagonalSurfaceHeight φ.spin 0 - diagonalSurfaceHeight τ.spin 0
```

### `hmsosPlanarReference_commonLiftShift`

```lean
theorem hmsosPlanarReference_commonLiftShift
    (φ τ : PlanarFootprintReference) (ht : φ.tiling = τ.tiling) :
    ∃ k : ℤ, ∀ c : Cube, τ.spin c = φ.spin (c + (k, k, k))
```
-/
