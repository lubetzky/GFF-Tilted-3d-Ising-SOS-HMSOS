-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalCompleteHistoryProjection
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitReferenceColumns

/-! # The common SOS reference lift and its column chart

§6.4 [`sec:sos-physical-limit`]. The horizontal face at the diagonal root selects the
common physical lift. On that lift a finite raw reference patch certifies
the physical column height and hence the reference tile queried by the
complete-history projection.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The raw matching surface shifted to the horizontal Palm origin. -/
def sosPalmNativeSpin (M : PlaneHoneycombMatching) (c : Cube) : Bool :=
  matchingSurface M (c + (1,1,1))

/-- The proper common reference in physical SOS coordinates. -/
def sosPalmPlanarReference (M : PlaneHoneycombMatching)
    (hM : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) : PlanarFootprintReference where
  spin := sosPalmNativeSpin M
  monotone := by
    intro c i hc
    have he : (c - TiltedIsing.unitVec i) + (1,1,1) =
        (c + (1,1,1)) - TiltedIsing.unitVec i := by abel
    change matchingSurface M ((c - TiltedIsing.unitVec i) + (1,1,1)) = true
    rw [he]
    exact matchingSurface_monotone M (c + (1,1,1)) i hc
  ends := by
    intro i c
    have hf (k : ℤ) :
        fiber i (sosPalmNativeSpin M) c k =
          fiber i (matchingSurface M) (c + (1,1,1)) (k + 1) := by
      fin_cases i <;> rfl
    obtain ⟨⟨L,hL⟩,⟨U,hU⟩⟩ := hM i (c + (1,1,1))
    refine ⟨⟨L-1, fun k hk => ?_⟩, ⟨U-1, fun k hk => ?_⟩⟩
    · rw [hf]
      exact hL _ (by omega)
    · rw [hf]
      exact hU _ (by omega)

/-- The native SOS lift uses the same origin as the source Palm height. -/
theorem sosPalmPlanarReference_height_eq
    (M : PlaneHoneycombMatching)
    (hM : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) (z : Square) :
    TiltedIsing.columnHeight (sosPalmPlanarReference M hM).spin z =
      physicalPalmReferenceHeight M z := by
  let ω := column (matchingSurface M) (z + (1,1))
  have hω : HasEnds ω := hM 2 (z.1+1,z.2+1,0)
  change charge (fun k => ω (k+1)) = charge ω - 1
  simpa [sub_neg_eq_add, sub_eq_add_neg] using charge_shift ω hω (-1)

/-- A finite matching patch determines the native Palm reference spins
on any fixed finite set of physical cubes. -/
theorem sosPalmNativeSpin_finitePatch (C : Finset Cube) :
    ∃ V : Finset HexVertex, ∀ (M N : PlaneHoneycombMatching),
      (∀ v ∈ V, M.val v = N.val v) →
      ∀ c ∈ C, sosPalmNativeSpin M c = sosPalmNativeSpin N c := by
  obtain ⟨V,hV⟩ := hmsosPalmSortedReferenceSpin_finitePatch (C.image footprintUnsortCube)
  refine ⟨V, fun M N h c hc => ?_⟩
  have he := hV M N h (footprintUnsortCube c) (Finset.mem_image_of_mem _ hc)
  simpa only [sosPalmNativeSpin, hmsosPalmSortedReferenceSpin, footprintSortCube,
    footprintUnsortCube, Prod.eta] using he

/-- A finite reference tile chart identifies the column-height and
reference-face values in the normalized physical lift. -/
theorem sosPalmReferenceColumns_finitePatch
    (M : PlaneHoneycombMatching)
    (hM : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) (S : Finset Square) :
    ∃ V : Finset HexVertex, ∀ (N : PlaneHoneycombMatching)
      (hN : ∀ i : Fin 3, HasFiberEnds i (matchingSurface N)),
      (∀ v ∈ V, N.val v = M.val v) →
      ∀ z ∈ S,
        TiltedIsing.columnHeight (sosPalmPlanarReference N hN).spin z =
          TiltedIsing.columnHeight (sosPalmPlanarReference M hM).spin z ∧
        columnReferenceFace (sosPalmPlanarReference N hN).spin z =
          columnReferenceFace (sosPalmPlanarReference M hM).spin z := by
  let φ := sosPalmPlanarReference M hM
  let C := S.biUnion fun z =>
    ({(z.1,z.2,TiltedIsing.columnHeight φ.spin z-1),
      (z.1,z.2,TiltedIsing.columnHeight φ.spin z)} : Finset Cube)
  obtain ⟨V,hV⟩ := sosPalmNativeSpin_finitePatch C
  refine ⟨V, fun N hN hraw => ?_⟩
  let ψ := sosPalmPlanarReference N hN
  have hagree := hmsosReferenceColumns_eq_of_transitionAgreement φ ψ S (by
    intro z hz k hk
    have hc : (z.1,z.2,k) ∈ C := by
      apply Finset.mem_biUnion.mpr
      refine ⟨z,hz,?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton.mp hk]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact hV N M hraw _ hc)
  intro z hz
  have hcol : column ψ.spin z = column φ.spin z := by
    funext k
    exact hagree (z.1,z.2,k) hz
  have hh : TiltedIsing.columnHeight ψ.spin z = TiltedIsing.columnHeight φ.spin z := by
    exact congrArg charge hcol
  exact ⟨hh, by unfold columnReferenceFace; rw [hh]⟩

end
end TiltedIsing.Impl.Transfer
end
