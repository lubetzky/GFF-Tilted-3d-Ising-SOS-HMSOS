-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryLimitSupport

/-! # Recovering a complete history from its normalized SOS code -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Height of the component's selected reference tile, used to restore
its common lift. -/
def sosPlanarHistoryAnchorHeight (φ : PlanarFootprintReference)
    (P : Finset (HexVertex × HexVertex)) : ℤ :=
  if h : ∃ t ∈ P, True then
    if ht : h.choose ∈ φ.tiling then (φ.face ⟨h.choose, ht⟩).val.1.2.2 else 0
  else 0

@[simp] theorem SosPlanarHistoryCode.diagonalShift_zero (d : SosPlanarHistoryCode) :
    d.diagonalShift 0 = d := by
  cases d
  simp [SosPlanarHistoryCode.diagonalShift, ← Prod.zero_eq_mk]

/-- Normalization subtracts the anchor height on the common diagonal. -/
theorem SosPlanarHistoryCode.normalize_eq_diagonalShift (φ : PlanarFootprintReference) (d : SosPlanarHistoryCode) :
    d.normalize φ = d.diagonalShift (sosPlanarHistoryAnchorHeight φ d.pattern) := by
  unfold SosPlanarHistoryCode.normalize sosPlanarHistoryAnchorHeight
  split
  · split <;> simp
  · simp

/-- Restore the actual common reference height to both stage masks and
both defect families. -/
def SosPlanarHistoryCode.denormalize (φ : PlanarFootprintReference) (d : SosPlanarHistoryCode) :
    SosPlanarHistoryCode :=
  d.diagonalShift (-sosPlanarHistoryAnchorHeight φ d.pattern)

theorem SosPlanarHistoryCode.denormalize_normalize (φ : PlanarFootprintReference)
    (d : SosPlanarHistoryCode) : (d.normalize φ).denormalize φ = d := by
  unfold SosPlanarHistoryCode.denormalize
  rw [SosPlanarHistoryCode.normalize_pattern, SosPlanarHistoryCode.normalize_eq_diagonalShift,
    SosPlanarHistoryCode.diagonalShift_add, add_neg_cancel, SosPlanarHistoryCode.diagonalShift_zero]

/-- On a fixed planar reference a normalized complete component code
recovers the original whole history, including its intermediate state. -/
theorem sosPlanarNormalizedHistoryCode_injective (φ : PlanarFootprintReference)
    (P : Finset (HexVertex × HexVertex)) :
    Function.Injective (fun h : SosFinitePlanarHistory φ => (sosPlanarHistoryCode P h).normalize φ) := by
  intro h k he
  apply sosPlanarHistoryCode_injective φ P
  simpa only [SosPlanarHistoryCode.denormalize_normalize] using
    congrArg (SosPlanarHistoryCode.denormalize φ) he

/-- Each code in a realized finite list has a unique complete history
on any proper planar reference containing its enlarged pattern.
The equivalence moves the entire history, including its two
unordered defect families. -/
theorem sosPlanarHistoryCode_realize_of_contained {β : ℝ}
    (hR : 2 ≤ historyRadius β) (F : Finset SosPlanarHistoryCode)
    (hF : (SosPlanarHistoryObservation.ofCodes F).IsRealizable β)
    (φ : PlanarFootprintReference) (d : SosPlanarHistoryCode) (hd : d ∈ F)
    (hφ : (d.pattern : Set _) ⊆ φ.tiling) :
    ∃! h : SosPlanarContributingHistory φ β d.pattern,
      (sosPlanarHistoryCode d.pattern h.val).normalize φ = d := by
  obtain ⟨Ω, ψ, hΩ, z, hz⟩ := hF
  have he : F = (Finset.univ : Finset ↥z.1.val).image
      (fun P => (sosPlanarHistoryCode P.val (z.2 P).val).normalize ψ) :=
    Option.some.inj hz
  rw [he] at hd
  obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hd
  rw [SosPlanarHistoryCode.normalize_pattern]
  have hp : (P.val : Set _) ⊆ ψ.tiling :=
    fun _ he => hΩ ((sosPlanarWindowCollection_member Ω z.1 P).1 he)
  have hPφ : (P.val : Set _) ⊆ φ.tiling := by
    rw [SosPlanarHistoryCode.normalize_pattern] at hφ
    exact hφ
  have hc := (sosPlanarWindowCollection_member Ω z.1 P).2
  let g := planarHistory_contributingReferenceEquiv_of_radius ψ φ β hR P.val hp hPφ hc (z.2 P)
  have hg := sosPlanarHistoryCode_normalize_transport ψ φ β hR P.val hp hPφ hc (z.2 P)
  refine ⟨g, hg, fun h hh => Subtype.ext ?_⟩
  exact sosPlanarNormalizedHistoryCode_injective φ P.val (hh.trans hg.symm)

/-- Both successive spin changes are read from the normalized mask on
its common lift. The final mask is relative to the reference, so its
symmetric difference with the intermediate mask gives the inner change. -/
def SosPlanarHistoryCode.stageFlags (φ : PlanarFootprintReference)
    (d : SosPlanarHistoryCode) (c : Cube) : Bool × Bool :=
  let h := d.denormalize φ
  (decide (c ∈ h.intermediate),
    decide (decide (c ∈ h.finalState) ≠ decide (c ∈ h.intermediate)))

/-- The two code flags agree with the exact successive spin changes of
the complete planar history on every cube. -/
theorem sosPlanarHistoryCode_stageFlags {φ : PlanarFootprintReference}
    (P : Finset (HexVertex × HexVertex)) (h : SosFinitePlanarHistory φ) (c : Cube) :
    ((sosPlanarHistoryCode P h).normalize φ).stageFlags φ c =
      (decide (h.intermediate.val c ≠ φ.spin c),
        decide (h.finalState.val c ≠ h.intermediate.val c)) := by
  unfold SosPlanarHistoryCode.stageFlags
  dsimp only
  rw [SosPlanarHistoryCode.denormalize_normalize]
  have hIntermediate : decide (c ∈ (sosPlanarHistoryCode P h).intermediate) =
      decide (h.intermediate.val c ≠ φ.spin c) :=
    Bool.decide_congr (Set.Finite.mem_toFinset _)
  have hFinal : decide (c ∈ (sosPlanarHistoryCode P h).finalState) =
      decide (h.finalState.val c ≠ φ.spin c) :=
    Bool.decide_congr (Set.Finite.mem_toFinset _)
  rw [hIntermediate, hFinal]
  cases hφ : φ.spin c <;> cases hH : h.intermediate.val c <;>
    cases hS : h.finalState.val c <;> simp [hφ, hH, hS]

end
end TiltedIsing.Impl.Transfer
end
