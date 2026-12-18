-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmSpinLift
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRealizationGlue

/-! # Finite certificates for whole sorting columns

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. Once a bounded full mark is anchored in the common
reference lift, a finite matching patch determines the reference on
every sorting column needed for admissibility.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

/-- The two transition cubes per column determine the entire sorting
column on every proper monotone reference with the same tests. -/
theorem hmsosReferenceColumns_eq_of_transitionAgreement
    (φ ψ : PlanarFootprintReference) (S : Finset Square)
    (h : ∀ z ∈ S, ∀ k ∈ ({TiltedIsing.columnHeight φ.spin z - 1,
        TiltedIsing.columnHeight φ.spin z} : Finset ℤ),
      ψ.spin (z.1, z.2, k) = φ.spin (z.1, z.2, k)) :
    ∀ c : Cube, squareOfCube c ∈ S → ψ.spin c = φ.spin c := by
  rintro ⟨x, y, k⟩ hc
  change (x, y) ∈ S at hc
  let z : Square := (x, y)
  let b := TiltedIsing.columnHeight φ.spin z
  have hlow := h z hc (b - 1) (Finset.mem_insert_self _ _)
  have hhigh := h z hc b (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [footprintStack_graph ψ.spin ψ.monotone (ψ.ends 2) z,
    footprintStack_graph φ.spin φ.monotone (φ.ends 2) z] at hlow hhigh
  have hl : b - 1 < TiltedIsing.columnHeight ψ.spin z := by
    apply of_decide_eq_true
    rw [hlow]
    exact decide_eq_true (by omega)
  have hh : ¬ b < TiltedIsing.columnHeight ψ.spin z := by
    apply of_decide_eq_false
    rw [hhigh]
    simp [b]
  have he : TiltedIsing.columnHeight ψ.spin z = b := by omega
  change ψ.spin (z.1, z.2, k) = φ.spin (z.1, z.2, k)
  rw [footprintStack_graph ψ.spin ψ.monotone (ψ.ends 2) z,
    footprintStack_graph φ.spin φ.monotone (φ.ends 2) z, he]

/-- Finitely many matching orientations certify entire sorting columns
on a specified finite set, using the same normalized lift for both laws. -/
theorem hmsosPalmReferenceColumns_finitePatch
    (M : PlaneHoneycombMatching)
    (hM : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (S : Finset Square) :
    ∃ V : Finset HexVertex, ∀ (N : PlaneHoneycombMatching)
      (hN : ∀ i : Fin 3, HasFiberEnds i (matchingSurface N)),
      (∀ v ∈ V, N.val v = M.val v) →
      ∀ c : Cube, squareOfCube c ∈ S →
        (hmsosPalmPlanarReference N hN).spin c = (hmsosPalmPlanarReference M hM).spin c := by
  let φ := hmsosPalmPlanarReference M hM
  let C := S.biUnion (fun z =>
    ({(z.1, z.2, TiltedIsing.columnHeight φ.spin z - 1),
      (z.1, z.2, TiltedIsing.columnHeight φ.spin z)} : Finset Cube))
  obtain ⟨V, hV⟩ := hmsosPalmSortedReferenceSpin_finitePatch C
  refine ⟨V, fun N hN hNM => hmsosReferenceColumns_eq_of_transitionAgreement φ
    (hmsosPalmPlanarReference N hN) S ?_⟩
  intro z hz k hk
  apply hV N M hNM
  apply Finset.mem_biUnion.mpr
  refine ⟨z, hz, ?_⟩
  rcases Finset.mem_insert.mp hk with he | he
  · rw [he]
    exact Finset.mem_insert_self _ _
  · rw [Finset.mem_singleton.mp he]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction helpers

### `hmsosReferenceColumns_eq_of_transitionAgreement`

```lean
theorem hmsosReferenceColumns_eq_of_transitionAgreement
    (φ ψ : PlanarFootprintReference) (S : Finset Square)
    (h : ∀ z ∈ S, ∀ k ∈ ({TiltedIsing.columnHeight φ.spin z - 1,
        TiltedIsing.columnHeight φ.spin z} : Finset ℤ),
      ψ.spin (z.1, z.2, k) = φ.spin (z.1, z.2, k)) :
    ∀ c : Cube, squareOfCube c ∈ S → ψ.spin c = φ.spin c
```

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. Two transition values at each selected sorting column determine all of that column in both proper monotone lifts.

### `hmsosPalmReferenceColumns_finitePatch`

```lean
theorem hmsosPalmReferenceColumns_finitePatch
    (M : PlaneHoneycombMatching)
    (hM : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (S : Finset Square) :
    ∃ V : Finset HexVertex, ∀ (N : PlaneHoneycombMatching)
      (hN : ∀ i : Fin 3, HasFiberEnds i (matchingSurface N)),
      (∀ v ∈ V, N.val v = M.val v) →
      ∀ c : Cube, squareOfCube c ∈ S →
        (hmsosPalmPlanarReference N hN).spin c = (hmsosPalmPlanarReference M hM).spin c
```

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. A finite patch of the normalized matching determines every specified reference sorting column for any comparison matching with ended fibers.
-/
