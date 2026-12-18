-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockHistoryEnergy
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion

/-! # The projected changes of a copied marked-gas history -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

private theorem quotientTriangle_period_diag (N : PeriodicHoneycombMatching Λ)
    (d : Λ) (x : Cube) (a : ℤ) (k : Fin 6) :
    quotientHex Λ (hexTri (x + matchingPeriodHom N d + (a, a, a)) k) =
      quotientHex Λ (hexTri x k) := by
  rw [hexTri_vertical _ _ (by simp [diagProj]), hexTri_translate, diagProj_matchingPeriodHom N d]
  exact quotientHex_translate_period d.property _

private theorem stageChangedTriangles_eq_of_copySupport
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆ P.support)
    (N : PeriodicHoneycombMatching Λ) (a b : ℤ) {σ τ : Cube → Bool}
    (hσ : σ = B.val.history.lower.intermediate ∨ σ = B.val.history.lower.finalSurface ∨
      σ = B.val.history.interface)
    (hcopy : AuxiliaryStageCopySupport N (P.liftComponent root) (a, a, a) (b, b, b)
      (auxiliaryReference S₀) σ τ) :
    quotientHex Λ '' projectCubeSet {c | σ c ≠ auxiliaryReference S₀ c} =
      quotientHex Λ '' projectCubeSet {c | τ c ≠ matchingSurface N c} := by
  let A : Cube := (a, a, a)
  let D : Cube := (b, b, b)
  let M := (S₀).planeMatching
  let φ := auxiliaryReference S₀
  have periodic : CylPeriodic (matchingPeriodHom M) σ := by
    rcases hσ with rfl | rfl | rfl
    · exact B.val.history.lower.intermediatePeriodic.1
    · exact B.val.history.lower.finalPeriodic.1
    · exact B.val.history.interfaceAdmissible.1
  have hφ : CylPeriodic (matchingPeriodHom M) φ := matchingSurface_periodic M
  have forget (y : Cube) (k : Fin 6) : hexTri (y - A) k = hexTri (y - D) k := by
    rw [sub_eq_add_neg, sub_eq_add_neg, hexTri_vertical _ _ (by simp [A, diagProj]),
      hexTri_vertical _ _ (by simp [D, diagProj])]
  ext u
  constructor
  · rintro ⟨v, ⟨x, hx, hv⟩, rfl⟩
    obtain ⟨d, hd⟩ := auxiliaryNormalizedBlock_stageChange_lifts U s B P hP root hW σ hσ x hx a
    obtain ⟨k, rfl⟩ := cubeProjection_mem_hexTri hv
    let y := x + matchingPeriodHom M d + A
    have hc : σ (y - A) ≠ φ (y - A) := by
      change σ (x + matchingPeriodHom M d + A - A) ≠ φ (x + matchingPeriodHom M d + A - A)
      rwa [add_sub_cancel_right, periodic, hφ]
    have hchange : τ (y - D) ≠ matchingSurface N (y - D) := (hcopy y).mpr
      ⟨0, by simpa only [map_zero, sub_zero] using hd,
        by simpa only [map_zero, sub_zero] using hc⟩
    refine ⟨hexTri (y - D) k, ⟨y - D, hchange, hexTri_mem_projection _ _⟩, ?_⟩
    rw [← forget, sub_eq_add_neg, hexTri_vertical _ _ (by simp [A, diagProj])]
    exact quotientTriangle_period_diag U s M d x a k
  · rintro ⟨v, ⟨x, hx, hv⟩, rfl⟩
    obtain ⟨k, rfl⟩ := cubeProjection_mem_hexTri hv
    have hc : τ (x + D - D) ≠ matchingSurface N (x + D - D) := by rwa [add_sub_cancel_right]
    obtain ⟨d, _, hd⟩ := (hcopy (x + D)).mp hc
    let y := x + D - matchingPeriodHom N d
    refine ⟨hexTri (y - A) k, ⟨y - A, hd, hexTri_mem_projection _ _⟩, ?_⟩
    rw [forget, show y - D = x + matchingPeriodHom N (-d) by dsimp [y]; rw [map_neg]; abel]
    have hp := quotientTriangle_period_diag U s N (-d) x 0 k
    change quotientHex Λ (hexTri (x + matchingPeriodHom N (-d) + 0) k) =
      quotientHex Λ (hexTri x k) at hp
    simpa only [add_zero] using hp

/-- The exact history copy of an actual marked gas block preserves the
three sets of projected changed triangles used in the expanded footprint,
including triangles incident to far transitions (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryGas_historyBlock_copy_projection
    (h₃M : AuxiliarySectorVerticalActive S₀) (t : ℝ)
    (g : (auxiliaryNormalizedGasData U s t).Config)
    (B : AuxiliaryNormalizedBlock S₀) (hB : Sum.inl B ∈ g.support)
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hWin : (periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (auxiliaryGasPatternTiles U s t g) : Set _) ⊆ P.support)
    (N : HoneycombTorusMatching Λ) (hTiles : auxiliaryGasPatternTiles U s t g ⊆ canonicalMatchingTiles N)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (S₀).localEmbedding N))
    (height : ℤ) :
    let N₀ := interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N
    let N' := N₀.planeMatching
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let W := P.liftComponent root
    let T := B.val.history.lower.intermediate
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    let φ := auxiliaryReference S₀
    ∃ X : AuxiliaryInterfaceHistory N₀,
      (∀ c, MeetsW W c →
        X.history.lower.intermediate (c - D) = T (c - A) ∧
        X.history.lower.finalSurface (c - D) = S (c - A) ∧
        X.history.interface (c - D) = I (c - A)) ∧
      AuxiliaryStageCopySupport N' W A D φ T X.history.lower.intermediate ∧
      AuxiliaryStageCopySupport N' W A D φ S X.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport N' W A D φ I X.history.interface ∧
      X.history.excess = B.val.history.excess ∧
      (quotientHex Λ '' projectCubeSet {c | T c ≠ φ c} =
        quotientHex Λ '' projectCubeSet {c | X.history.lower.intermediate c ≠ auxiliaryReference N₀ c}) ∧
      (quotientHex Λ '' projectCubeSet {c | S c ≠ φ c} =
        quotientHex Λ '' projectCubeSet {c | X.history.lower.finalSurface c ≠ auxiliaryReference N₀ c}) ∧
      (quotientHex Λ '' projectCubeSet {c | I c ≠ φ c} =
        quotientHex Λ '' projectCubeSet {c | X.history.interface c ≠ auxiliaryReference N₀ c}) := by
  intro N₀ N' a b A D W T S I φ
  have hW := auxiliaryGas_historyBlock_window_subset U s t g B hB P hWin
  obtain ⟨X, hcopy, hT, hS, hI, hE⟩ :=
    auxiliaryGas_historyBlock_copy_excess U s h₃M t g B hB P hP root hM hWin N hTiles hN height
  exact ⟨X, hcopy, hT, hS, hI, hE,
    stageChangedTriangles_eq_of_copySupport U s B P hP root hW N' a b (Or.inl rfl) hT,
    stageChangedTriangles_eq_of_copySupport U s B P hP root hW N' a b (Or.inr (Or.inl rfl)) hS,
    stageChangedTriangles_eq_of_copySupport U s B P hP root hW N' a b (Or.inr (Or.inr rfl)) hI⟩

end TiltedIsing.Impl.RG
