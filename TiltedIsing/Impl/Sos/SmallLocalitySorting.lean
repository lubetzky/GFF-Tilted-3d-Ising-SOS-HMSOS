-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalitySupport

/-! # Global sorting constraints under embedded copying

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. A sorting line outside the projected support is unchanged;
a line meeting it is a period translate of its unique embedded lift. Thus
the whole sorting constraint, rather than just values at bounded heights,
is retained under copying.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- A spin field on the physical quotient is invariant under every physical
period, with no choice of a fundamental cell. -/
theorem sosPhysicalPullback_periodic (n Θ₁ Θ₂ : ℕ+)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (p : Square) (c : Cube) :
    f (QuotientAddGroup.mk (c + physicalPeriods n Θ₁ Θ₂ p)) =
      f (QuotientAddGroup.mk c) := by
  apply congrArg f
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact ⟨p, by abel⟩

/-- Period translation transports the prescribed sorting ends. -/
theorem hasEnds_fiber_period_translate (i : Fin 3) (g : Cube → Bool) (δ c : Cube)
    (hg : ∀ x, g (x + δ) = g x) (hc : HasEnds (fiber i g c)) :
    HasEnds (fiber i g (c + δ)) := by
  have he (z : ℤ) : fiber i g (c + δ) z = fiber i g c (z - cubeCoord δ i) := by
    have hh : setCubeCoord (c + δ) i z =
        setCubeCoord c i (z - cubeCoord δ i) + δ := by
      fin_cases i <;> ext <;> simp [setCubeCoord, cubeCoord] <;> ring
    unfold fiber
    rw [hh, hg]
  obtain ⟨⟨L, hL⟩, ⟨R, hR⟩⟩ := hc
  exact ⟨⟨L + cubeCoord δ i, fun z hz => (he z).trans (hL _ (by omega))⟩,
    ⟨R + cubeCoord δ i, fun z hz => (he z).trans (hR _ (by omega))⟩⟩

/-- Every sorting line whose quotient class meets the patch is a physical
period translate of a line in that patch. -/
theorem sosSmallLocality_fiber_representative (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (V : Set Square) (c : Cube)
    (hc : ∃ v ∈ V,
      (QuotientAddGroup.mk v : AxisSquareTorus n Θ₁ Θ₂ i) =
        QuotientAddGroup.mk (axisPlanePoint i c)) :
    ∃ (p : Square) (b : Cube), axisPlanePoint i b ∈ V ∧
      c = b + physicalPeriods n Θ₁ Θ₂ p := by
  obtain ⟨v, hv, he⟩ := hc
  obtain ⟨p, hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he.symm
  let δ := physicalPeriods n Θ₁ Θ₂ p
  have hb : axisPlanePoint i (c - δ) = v := by
    change axisProjection i (c - δ) = v
    rw [map_sub]
    have hδ : axisProjection i δ = axisPlanePoint i c - v := hp
    rw [hδ]
    change axisPlanePoint i c - (axisPlanePoint i c - v) = v
    abel
  exact ⟨p, c - δ, hb ▸ hv, by dsimp [δ]; abel⟩

/-- A line outside the projected patch is entirely unchanged, not merely
unchanged on a finite set of sample heights. -/
theorem sosSmallLocality_copy_fiber_outside (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S : Set Cube) (V : Set Square)
    (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) (c : Cube)
    (hc : ¬ ∃ v ∈ V,
      (QuotientAddGroup.mk v : AxisSquareTorus n Θ₁ Θ₂ i) =
        QuotientAddGroup.mk (axisPlanePoint i c)) :
    fiber i (fun x => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk x)) c =
      fiber i (fun x => f (QuotientAddGroup.mk x)) c := by
  funext z
  apply (LocalCopy.copy _ f S σ).2
  rintro ⟨x, hx, he⟩
  apply hc
  refine ⟨axisPlanePoint i x, hSV hx, ?_⟩
  have hh := physicalQuotient_eq_implies_axisQuotient_eq n Θ₁ Θ₂ i x
    (setCubeCoord c i z) he
  rwa [axisPlanePoint_setCubeCoord] at hh

/-- Copying preserves prescribed ends on every sorting fiber. A line in a
translated patch uses the ends of its lifted line; every other line uses the
reference ends. -/
theorem sosSmallLocality_copy_hasFiberEnds (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S : Set Cube) (V : Set Square)
    (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) (hf : HasFiberEnds i (fun x => f (QuotientAddGroup.mk x)))
    (hσ : HasFiberEnds i σ.1) :
    HasFiberEnds i (fun x => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk x)) := by
  intro c
  by_cases hc : ∃ v ∈ V,
      (QuotientAddGroup.mk v : AxisSquareTorus n Θ₁ Θ₂ i) =
        QuotientAddGroup.mk (axisPlanePoint i c)
  · obtain ⟨p, b, hb, rfl⟩ := sosSmallLocality_fiber_representative n Θ₁ Θ₂ i V c hc
    apply hasEnds_fiber_period_translate i _ _ b
      (sosPhysicalPullback_periodic n Θ₁ Θ₂ (LocalCopy.copy _ f S σ).1 p)
    rw [sosSmallLocality_copy_fiber n Θ₁ Θ₂ i f S V hSV hV σ b hb]
    exact hσ b
  · rw [sosSmallLocality_copy_fiber_outside n Θ₁ Θ₂ i f S V hSV σ c hc]
    exact hf c

/-- The full sorting equation is equivalent on the plane and on the periodic
copy. This is the actual Tetris constraint, with no added height cutoff. -/
theorem sosSmallLocality_copy_sorting_iff (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S : Set Cube) (V : Set Square)
    (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) (hf : HasFiberEnds i (fun x => f (QuotientAddGroup.mk x)))
    (hσ : HasFiberEnds i σ.1)
    (hsorted : tetris i (fun x => f (QuotientAddGroup.mk x)) =
      (fun x => f (QuotientAddGroup.mk x))) :
    tetris i (fun x => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk x)) =
        (fun x => f (QuotientAddGroup.mk x)) ↔
      tetris i σ.1 = (fun x => f (QuotientAddGroup.mk x)) := by
  let g : Cube → Bool := fun x => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk x)
  have hg : HasFiberEnds i g := sosSmallLocality_copy_hasFiberEnds n Θ₁ Θ₂ i
    f S V hSV hV σ hf hσ
  have hp (p : Square) (b : Cube) : tetris i g (b + physicalPeriods n Θ₁ Θ₂ p) =
      tetris i g b := by
    have hh := tetris_translate i g hg (physicalPeriods n Θ₁ Θ₂ p) b
    have he : (fun x => g (x + physicalPeriods n Θ₁ Θ₂ p)) = g :=
      funext (sosPhysicalPullback_periodic n Θ₁ Θ₂ (LocalCopy.copy _ f S σ).1 p)
    rw [he] at hh
    exact hh.symm
  constructor
  · intro h
    funext c
    by_cases hc : axisPlanePoint i c ∈ V
    · rw [← sosSmallLocality_copy_tetris n Θ₁ Θ₂ i f S V hSV hV σ c hc]
      exact congrFun h c
    · have he : fiber i σ.1 c = fiber i (fun x => f (QuotientAddGroup.mk x)) c := by
        funext z
        apply σ.2
        intro hm
        exact hc (by simpa only [Set.mem_preimage, axisPlanePoint_setCubeCoord] using hSV hm)
      change sorted (fiber i σ.1 c) _ = _
      rw [he]
      exact congrFun hsorted c
  · intro h
    funext c
    by_cases hc : ∃ v ∈ V,
        (QuotientAddGroup.mk v : AxisSquareTorus n Θ₁ Θ₂ i) =
          QuotientAddGroup.mk (axisPlanePoint i c)
    · obtain ⟨p, b, hb, rfl⟩ := sosSmallLocality_fiber_representative n Θ₁ Θ₂ i V c hc
      change tetris i g _ = _
      rw [hp, sosPhysicalPullback_periodic n Θ₁ Θ₂ f p b]
      rw [sosSmallLocality_copy_tetris n Θ₁ Θ₂ i f S V hSV hV σ b hb]
      exact congrFun h b
    · change sorted (fiber i g c) _ = _
      rw [sosSmallLocality_copy_fiber_outside n Θ₁ Θ₂ i f S V hSV σ c hc]
      exact congrFun hsorted c

end
end TiltedIsing.Impl.Sos
end

/-!
## Small-locality continuation helpers

### `sosPhysicalPullback_periodic`

Lean statement, verbatim:

```lean
theorem sosPhysicalPullback_periodic (n Θ₁ Θ₂ : ℕ+)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (p : Square) (c : Cube) :
    f (QuotientAddGroup.mk (c + physicalPeriods n Θ₁ Θ₂ p)) =
      f (QuotientAddGroup.mk c)
```

### `hasEnds_fiber_period_translate`

Lean statement, verbatim:

```lean
theorem hasEnds_fiber_period_translate (i : Fin 3) (g : Cube → Bool) (δ c : Cube)
    (hg : ∀ x, g (x + δ) = g x) (hc : HasEnds (fiber i g c)) :
    HasEnds (fiber i g (c + δ))
```

### `sosSmallLocality_fiber_representative`

Lean statement, verbatim:

```lean
theorem sosSmallLocality_fiber_representative (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (V : Set Square) (c : Cube)
    (hc : ∃ v ∈ V,
      (QuotientAddGroup.mk v : AxisSquareTorus n Θ₁ Θ₂ i) =
        QuotientAddGroup.mk (axisPlanePoint i c)) :
    ∃ (p : Square) (b : Cube), axisPlanePoint i b ∈ V ∧
      c = b + physicalPeriods n Θ₁ Θ₂ p
```

### `sosSmallLocality_copy_fiber_outside`

Lean statement, verbatim:

```lean
theorem sosSmallLocality_copy_fiber_outside (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S : Set Cube) (V : Set Square)
    (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) (c : Cube)
    (hc : ¬ ∃ v ∈ V,
      (QuotientAddGroup.mk v : AxisSquareTorus n Θ₁ Θ₂ i) =
        QuotientAddGroup.mk (axisPlanePoint i c)) :
    fiber i (fun x => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk x)) c =
      fiber i (fun x => f (QuotientAddGroup.mk x)) c
```

### `sosSmallLocality_copy_hasFiberEnds`

Lean statement, verbatim:

```lean
theorem sosSmallLocality_copy_hasFiberEnds (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S : Set Cube) (V : Set Square)
    (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) (hf : HasFiberEnds i (fun x => f (QuotientAddGroup.mk x)))
    (hσ : HasFiberEnds i σ.1) :
    HasFiberEnds i (fun x => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk x))
```

### `sosSmallLocality_copy_sorting_iff`

Lean statement, verbatim:

```lean
theorem sosSmallLocality_copy_sorting_iff (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S : Set Cube) (V : Set Square)
    (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) (hf : HasFiberEnds i (fun x => f (QuotientAddGroup.mk x)))
    (hσ : HasFiberEnds i σ.1)
    (hsorted : tetris i (fun x => f (QuotientAddGroup.mk x)) =
      (fun x => f (QuotientAddGroup.mk x))) :
    tetris i (fun x => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk x)) =
        (fun x => f (QuotientAddGroup.mk x)) ↔
      tetris i σ.1 = (fun x => f (QuotientAddGroup.mk x))
```

Source correspondence for these helper declarations:

* the proof of Lemma 4.13 [`lem:sos-small-locality`]: `n Θ₁ Θ₂` are the physical period data; `V`, `S`, `T`,
  their inclusions, injectivity and neighbor conditions describe an embedded
  sheet and its complete sorting cylinders. The uniform scale choice remains
  the proved `sosSmallLocality_chooseEta`; these helpers do not replace it.
* the proof of Lemma 4.13 [`lem:sos-small-locality`]: `fiber`, `charge`, `HasFiberEnds` and `tetris` are the
  sorting definitions on their whole carriers. The copying map is
  `LocalCopy.copy`; its inverse is `LocalCopy.lift`. Every displayed equivalence
  is between these explicit maps, not a claim of equal cardinalities.
* the proof of Lemma 4.13 [`lem:sos-small-locality`]: retained coordinate monotonicities are `AntitoneIn`; both
  positive and negative boundary neighbors are included when this is needed.
* the proof of Lemma 4.13 [`lem:sos-small-locality`]: `axisDefectSupport`, `axisReferenceFootprint`,
  `orientedReferenceFaces` and `IsReferencePlaquette` are the actual predicates. Graph isomorphisms retain adjacency; direction and orientation
  labels of faces and bonds are kept. Local bond sums count their displayed
  physical bonds; no equality with a global energy is asserted here.
* Scope: these are proof ingredients, not the `#lift-bijection` node. The
  history-family indexing, carried-face union, witness closure/enlargement
  tests and global excess identification still require assembly. In particular
  `SosLocalHistorySpinConstraints` names only the two sorting equations and
  retained monotonicities, not the complete source history carrier.

-/
