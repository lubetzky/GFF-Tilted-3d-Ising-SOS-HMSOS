-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityHistoryTranslation
public import TiltedIsing.Impl.Sos.SmallLocalityCopy
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryNested
public import TiltedIsing.Impl.Sos.PlanarHistoryTranslationTests
import TiltedIsing.Impl.Sos.SmallLocalityHistoryUniqueness

/-! # Complete periodic copying commutes with a physical chart shift -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- A state and its translated state can use different confinement
windows. Their actual periodic copies are translates, since the
support of each copy is the quotient image of the entire change set. -/
theorem sosLocalityPeriodicStateCopy_spatialShift
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b)
    (v : Cube) (S T : Set Cube)
    (hS : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n a b) S)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n a b) T)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n a b)
      (sosSmallLocality_surfaceSpin φ) S)
    (τ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n a b)
      (sosSmallLocality_surfaceSpin (sosLocalitySurfaceShift v φ)) T)
    (he : τ.1 = sosLocalitySpinShift v σ.1) (c : Cube) :
    (LocalCopy.copy _ _ T τ).1 (QuotientAddGroup.mk c) =
      (LocalCopy.copy _ _ S σ).1 (QuotientAddGroup.mk (c + v)) := by
  let π : Cube → Cube ⧸ physicalLattice n a b := QuotientAddGroup.mk
  let f := sosSmallLocality_surfaceSpin φ
  let g := sosSmallLocality_surfaceSpin (sosLocalitySurfaceShift v φ)
  have href (x : Cube) : g (π x) = f (π (x + v)) := rfl
  have hquot (x y : Cube) : π x = π y ↔ π (x + v) = π (y + v) := by
    change QuotientAddGroup.mk x = QuotientAddGroup.mk y ↔
      (QuotientAddGroup.mk (x + v) : Cube ⧸ physicalLattice n a b) = QuotientAddGroup.mk (y + v)
    rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, add_right_cancel_iff]
  have hd : ((LocalCopy.copy π g T τ).1 (π c) ≠ g (π c)) ↔
      ((LocalCopy.copy π f S σ).1 (π (c+v)) ≠ f (π (c+v))) := by
    change π c ∈ {q | (LocalCopy.copy π g T τ).1 q ≠ g q} ↔
      π (c+v) ∈ {q | (LocalCopy.copy π f S σ).1 q ≠ f q}
    rw [LocalCopy.copy_disagreement_support π g T hT τ,
      LocalCopy.copy_disagreement_support π f S hS σ]
    constructor
    · rintro ⟨x, hx, hq⟩
      refine ⟨x+v, ?_, (hquot x c).mp hq⟩
      change τ.1 x ≠ g (π x) at hx
      rw [he, href] at hx
      exact hx
    · rintro ⟨x, hx, hq⟩
      refine ⟨x-v, ?_, (hquot (x-v) c).mpr (by rwa [sub_add_cancel])⟩
      change τ.1 (x-v) ≠ g (π (x-v))
      rw [he, href]
      change σ.1 x ≠ f (π x) at hx
      simpa only [sosLocalitySpinShift, sub_add_cancel] using hx
  rw [href] at hd
  change (LocalCopy.copy π g T τ).1 (π c) =
    (LocalCopy.copy π f S σ).1 (π (c+v))
  generalize (LocalCopy.copy π g T τ).1 (π c) = x at hd ⊢
  generalize (LocalCopy.copy π f S σ).1 (π (c+v)) = y at hd ⊢
  generalize f (π (c+v)) = z at hd
  cases x <;> cases y <;> cases z <;> simp_all

/-- A complete component lifted on any embedded chart copies to the
translated periodic component when its intrinsic history is translated.
The two embeddings need only contain the corresponding enlarged patterns. -/
theorem sosRadiusHistoryChart_componentEquiv_shift
    {n a b : ℕ+} {β ρ σ : ℝ} {o p : DiagonalPoint}
    {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.1) (v : Cube)
    (B : SosEnlargedCoefficientScales n a b β)
    (C : SosPhysicalRadiusHistoryChart φ β ρ o)
    (D : SosPhysicalRadiusHistoryChart (sosLocalitySurfaceShift v φ) β σ p)
    (P : Finset (HexVertex × HexVertex)) (hP : P ⊆ C.tiles)
    (hP' : P.image (planarHistory_tileShift v) ⊆ D.tiles)
    (x : SosPlanarContributingHistory (planarHistory_reference φ hφ) β P) :
    let hψ := sosLocalitySurfaceShift_monotone v φ hφ
    let x' : SosPlanarContributingHistory (planarHistory_reference (sosLocalitySurfaceShift v φ) hψ)
        β (P.image (planarHistory_tileShift v)) :=
      ⟨x.1.shift v, (planarHistory_translate_summandIncluded v x.1 β P).mpr x.2⟩
    (D.componentEquiv hψ B _ hP' x').1 =
      sosLocalityHistoryShift v (C.componentEquiv hφ B P hP x).1 := by
  intro hψ x'
  let ψ := sosLocalitySurfaceShift v φ
  let P' := P.image (planarHistory_tileShift v)
  let W := planarHistory_boxWindow C.lower C.upper
  let W' := planarHistory_boxWindow D.lower D.upper
  let c₀ := (planarHistory_contributingBoxEquiv (planarHistory_reference φ hφ)
    β B.radiusLower P C.lower C.upper (fun q hq => C.box q ⟨hq.1, hP hq.2⟩) x).1
  let d₀ := (planarHistory_contributingBoxEquiv (planarHistory_reference ψ hψ)
    β B.radiusLower P' D.lower D.upper (fun q hq => D.box q ⟨hq.1, hP' hq.2⟩) x').1
  let c := planarHistory_localize φ W hφ c₀
  let d := planarHistory_localize ψ W' hψ d₀
  let π : Cube → Cube ⧸ physicalLattice n a b := QuotientAddGroup.mk
  let f := sosSmallLocality_surfaceSpin φ
  let g := sosSmallLocality_surfaceSpin ψ
  apply sosSmallLocality_history_eq_of_surfaces_eq
  · funext r
    change (LocalCopy.copy π g W' d.intermediate).1 (π r) =
      (LocalCopy.copy π f W c.intermediate).1 (π (r + v))
    exact sosLocalityPeriodicStateCopy_spatialShift φ v W W'
      (C.geometry.physical_injective.mono C.geometry.window_subset)
      (D.geometry.physical_injective.mono D.geometry.window_subset)
      c.intermediate d.intermediate rfl r
  · funext r
    change (LocalCopy.copy π g W' d.finalState).1 (π r) =
      (LocalCopy.copy π f W c.finalState).1 (π (r + v))
    exact sosLocalityPeriodicStateCopy_spatialShift φ v W W'
      (C.geometry.physical_injective.mono C.geometry.window_subset)
      (D.geometry.physical_injective.mono D.geometry.window_subset)
      c.finalState d.finalState rfl r

end
end TiltedIsing.Impl.Transfer
end
