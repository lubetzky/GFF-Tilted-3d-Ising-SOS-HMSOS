-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryProjection
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLift
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion

/-! # Copying the revised auxiliary spin differences across period maps

See the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]. The copy uses the revised window's three
changed-cube projections, with the spin alignment on a chosen diagonal lift.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {S₀ : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S₀)

local notation "Λ" => diagonalLattice S₀.n S₀.Θ₁ S₀.Θ₂

/-- Copy an actual history stage by placing its changed spins on the
selected lift, then periodically extending them to the destination
cylinder. On that lift the copied spins agree with the original spins
after both reference heights have been aligned (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirst_stageCopy (P : TorusPartialMatching Λ)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (N : PeriodicHoneycombMatching Λ) (hN : P.ContainedIn N)
    (σ : Cube → Bool)
    (hσ : σ = X.history.lower.intermediate ∨ σ = X.history.lower.finalSurface ∨
      σ = X.history.interface)
    (height : ℤ) :
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N root.val.1
    ∃ τ : Cube → Bool, CylPeriodic (matchingPeriodHom N) τ ∧
      (∀ c, MeetsW (P.liftComponent root) c →
        τ (c - (b, b, b)) = σ (c - (a, a, a))) ∧
      (∀ c, τ (c - (b, b, b)) ≠ matchingSurface N (c - (b, b, b)) ↔
        ∃ d : Λ, let x := c - matchingPeriodHom N d
          IsWCube (P.liftComponent root) x ∧
            σ (x - (a, a, a)) ≠ auxiliaryReference S₀ (x - (a, a, a))) := by
  intro a b
  let A : Cube := (a, a, a)
  let D : Cube := (b, b, b)
  let W := P.liftComponent root
  let M := (S₀).planeMatching
  have hσper : CylPeriodic (matchingPeriodHom M) σ := by
    rcases hσ with rfl | rfl | rfl
    · exact X.history.lower.intermediatePeriodic.1
    · exact X.history.lower.finalPeriodic.1
    · exact X.history.interfaceAdmissible.1
  let changed (c : Cube) : Prop := ∃ d : Λ,
    IsWCube W (c - matchingPeriodHom N d) ∧
      σ (c - matchingPeriodHom N d - A) ≠ matchingSurface M (c - matchingPeriodHom N d - A)
  have hper (d : Λ) (c : Cube) : changed (c + matchingPeriodHom N d) ↔ changed c := by
    constructor
    · rintro ⟨e, he⟩
      refine ⟨e - d, ?_⟩
      rwa [map_sub, show c - (matchingPeriodHom N e - matchingPeriodHom N d) =
        c + matchingPeriodHom N d - matchingPeriodHom N e by abel]
    · rintro ⟨e, he⟩
      refine ⟨e + d, ?_⟩
      rwa [map_add, show c + matchingPeriodHom N d - (matchingPeriodHom N e + matchingPeriodHom N d) =
        c - matchingPeriodHom N e by abel]
  let τ (x : Cube) := if changed (x + D) then !(matchingSurface N x) else matchingSurface N x
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro d x
    change (if changed (x + matchingPeriodHom N d + D) then
      !(matchingSurface N (x + matchingPeriodHom N d)) else
      matchingSurface N (x + matchingPeriodHom N d)) = _
    rw [add_right_comm x _ D, hper, matchingSurface_periodic]
  · intro c hc
    have hchanged : changed c ↔ σ (c - A) ≠ matchingSurface M (c - A) := by
      constructor
      · rintro ⟨d, hd, he⟩
        have hsum : c - matchingPeriodHom N d + matchingPeriodHom N d = c := sub_add_cancel _ _
        have hdest : MeetsW W (c - matchingPeriodHom N d + matchingPeriodHom N d) := hsum.symm ▸ hc
        have hperiod := auxiliaryBlockLift_period_eq M N P hP hM hN root d hd hdest
        have hcube : c - matchingPeriodHom N d - A + matchingPeriodHom M d = c - A := by
          rw [hperiod]
          abel
        rwa [← hσper d (c - matchingPeriodHom N d - A),
          ← matchingSurface_periodic M d (c - matchingPeriodHom N d - A), hcube] at he
      · intro h
        have htri (k : Fin 6) : hexTri c k ∈ P.liftSupport := by
          have hA : diagProj A = 0 := by simp [A, diagProj]
          have htri' : hexTri (c - A) k ∈ P.liftSupport :=
            hW (auxiliaryLiftFirst_stageChange_in_window X σ hσ (c - A)
              (show σ (c - A) ≠ auxiliaryReference S₀ (c - A) from h)
              (hexTri_mem_projection (c - A) k))
          rw [← hexTri_vertical (c - A) A hA, sub_add_cancel] at htri'
          exact htri'
        obtain ⟨k, hk⟩ := hc
        have hfull : IsWCube W c := hexTri_all_mem_of_one
          (fun _ _ hv hu hadj => liftComponent_closed P root hv hu hadj) c htri hk
        exact ⟨0, by simpa using hfull, by simpa using h⟩
    have href := auxiliaryRootedReference_spin_eq_of_meets
      S₀.planeMatching N P hM hN root height c hc
    dsimp only at href
    change matchingSurface M (c - A) = matchingSurface N (c - D) at href
    change (if changed (c - D + D) then !(matchingSurface N (c - D)) else
      matchingSurface N (c - D)) = σ (c - A)
    rw [sub_add_cancel, hchanged, ← href]
    cases matchingSurface M (c - A) <;> cases σ (c - A) <;> simp
  · intro c
    change (if changed (c - D + D) then !(matchingSurface N (c - D)) else
      matchingSurface N (c - D)) ≠ matchingSurface N (c - D) ↔ changed c
    rw [sub_add_cancel]
    by_cases h : changed c <;> simp only [h, ite_true, ite_false, iff_true, iff_false]
    · cases matchingSurface N (c - D) <;> decide
    · simp

private theorem auxiliaryStageCopy_antitone {L : AddSubgroup HexCoord}
    (N : PeriodicHoneycombMatching L) (W : Set HexVertex)
    (σ τ : Cube → Bool) (a b : Cube) (j : Fin 3) (hσ : AntitoneIn j σ)
    (hτ : CylPeriodic (matchingPeriodHom N) τ)
    (hcopy : ∀ c, MeetsW W c → τ (c - b) = σ (c - a))
    (hchanges : ∀ c, τ (c - b) ≠ matchingSurface N (c - b) →
      ∃ d : L, IsWCube W (c - matchingPeriodHom N d)) :
    AntitoneIn j τ := by
  let u := TiltedIsing.unitVec j
  have hstep (x : Cube) : stepCube x j = x + u := by
    fin_cases j <;> simp [u, stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec, Prod.add_def]
  intro x
  rw [hstep]
  let c := x + b
  let G := matchingPeriodHom N
  have compare (d : L) (z : Cube) (hz : MeetsW W (z - G d)) :
      τ (z - b) = σ (z - G d - a) := by
    have he : z - G d - b + G d = z - b := by abel
    rw [← he, hτ]
    exact hcopy _ hz
  have nearby (d : L) (hc : MeetsW W (c - G d)) (hu : MeetsW W (c + u - G d)) :
      τ (x + u) ≤ τ x := by
    have h₀ := compare d c hc
    have h₁ := compare d (c + u) hu
    change τ (x + b - b) = _ at h₀
    rw [add_sub_cancel_right] at h₀
    have hc' : c + u - b = x + u := by dsimp [c]; abel
    rw [hc'] at h₁
    rw [h₀, h₁, show c + u - G d - a = c - G d - a + u by abel, ← hstep]
    exact hσ _
  by_cases hx : τ x = matchingSurface N x
  · by_cases hy : τ (x + u) = matchingSurface N (x + u)
    · rw [hx, hy, ← hstep]
      exact antitoneIn_of_isMonotoneSurface
        (isMonotoneSurface_of_monotone3 (matchingSurface_monotone N)) j x
    · have he : c + u - b = x + u := by dsimp [c]; abel
      obtain ⟨d, hd⟩ := hchanges (c + u) (by rwa [he])
      refine nearby d (auxiliaryFaceNeighbor_meets hd ⟨j, Or.inr ?_⟩) ⟨0, hd 0⟩
      change c + u - G d = c - G d + u
      abel
  · obtain ⟨d, hd⟩ := hchanges c (by simpa only [c, add_sub_cancel_right] using hx)
    refine nearby d ⟨0, hd 0⟩ (auxiliaryFaceNeighbor_meets hd ⟨j, Or.inl ?_⟩)
    change c + u - G d = c - G d + u
    abel

private theorem copiedStageDifferences {L : AddSubgroup HexCoord}
    (N : PeriodicHoneycombMatching L) (W : Set HexVertex) (A D : Cube)
    (φ σ κ τ ρ : Cube → Bool)
    (hτ : CylPeriodic (matchingPeriodHom N) τ)
    (hρ : CylPeriodic (matchingPeriodHom N) ρ)
    (hcτ : ∀ c, MeetsW W c → τ (c - D) = σ (c - A))
    (hcρ : ∀ c, MeetsW W c → ρ (c - D) = κ (c - A))
    (hdτ : AuxiliaryStageCopySupport N W A D φ σ τ)
    (hdρ : AuxiliaryStageCopySupport N W A D φ κ ρ) (c : Cube) :
    τ (c - D) ≠ ρ (c - D) ↔
      ∃ d : L, let x := c - matchingPeriodHom N d
        IsWCube W x ∧ σ (x - A) ≠ κ (x - A) := by
  let G := matchingPeriodHom N
  have compare (d : L) (hd : IsWCube W (c - G d)) :
      τ (c - D) ≠ ρ (c - D) ↔ σ (c - G d - A) ≠ κ (c - G d - A) := by
    have he : c - G d - D + G d = c - D := by abel
    have hm : MeetsW W (c - G d) := ⟨0, hd 0⟩
    rw [← he, hτ, hρ, hcτ _ hm, hcρ _ hm]
  constructor
  · intro hc
    by_cases h : τ (c - D) = matchingSurface N (c - D)
    · obtain ⟨d, hd, _⟩ := (hdρ c).mp (fun he => hc (h.trans he.symm))
      exact ⟨d, hd, (compare d hd).mp hc⟩
    · obtain ⟨d, hd, _⟩ := (hdτ c).mp h
      exact ⟨d, hd, (compare d hd).mp hc⟩
  · rintro ⟨d, hd, h⟩
    exact (compare d hd).mpr h

/-- Copy the three actual auxiliary stages at once using the revised window.
The lower graphs are monotone in their sorting directions. Both relative
differences are exactly the periodizations of their lifted source changes,
including at cubes where the lower changes cancel (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirst_stagesCopy
    (P : TorusPartialMatching Λ) (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (root : P.liftSupport) (hM : P.ContainedIn S₀.planeMatching)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (N : PeriodicHoneycombMatching Λ) (hN : P.ContainedIn N) (height : ℤ) :
    let a := height - matchingHeight S₀.planeMatching root.val.1
    let b := height - matchingHeight N root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let W := P.liftComponent root
    let T := X.history.lower.intermediate
    let S := X.history.lower.finalSurface
    let I := X.history.interface
    let φ := auxiliaryReference S₀
    let G := matchingPeriodHom N
    ∃ T' S' I' : Cube → Bool,
      CylPeriodic G T' ∧ CylPeriodic G S' ∧ CylPeriodic G I' ∧
      AntitoneIn 1 T' ∧ AntitoneIn 2 T' ∧ AntitoneIn 2 S' ∧
      (∀ c, MeetsW W c → T' (c - D) = T (c - A) ∧ S' (c - D) = S (c - A) ∧
        I' (c - D) = I (c - A)) ∧
      AuxiliaryStageCopySupport N W A D φ T T' ∧ AuxiliaryStageCopySupport N W A D φ S S' ∧
      AuxiliaryStageCopySupport N W A D φ I I' ∧
      (∀ c, S' (c - D) ≠ T' (c - D) ↔
        ∃ d : Λ, let x := c - G d
          IsWCube W x ∧ S (x - A) ≠ T (x - A)) ∧
      (∀ c, I' (c - D) ≠ S' (c - D) ↔
        ∃ d : Λ, let x := c - G d
          IsWCube W x ∧ I (x - A) ≠ S (x - A)) := by
  intro a b A D W T S I φ G
  obtain ⟨T', hT', hT, hTdiff⟩ :=
    auxiliaryLiftFirst_stageCopy X P hW hP root hM N hN T (Or.inl rfl) height
  obtain ⟨S', hS', hS, hSdiff⟩ :=
    auxiliaryLiftFirst_stageCopy X P hW hP root hM N hN S (Or.inr (Or.inl rfl)) height
  obtain ⟨I', hI', hI, hIdiff⟩ :=
    auxiliaryLiftFirst_stageCopy X P hW hP root hM N hN I (Or.inr (Or.inr rfl)) height
  have periodize {u v : Cube → Bool}
      (h : AuxiliaryStageCopySupport N W A D φ u v) (c : Cube)
      (hc : v (c - D) ≠ matchingSurface N (c - D)) : ∃ d : Λ, IsWCube W (c - G d) := by
    obtain ⟨d, hd, _⟩ := (h c).mp hc
    exact ⟨d, hd⟩
  refine ⟨T', S', I', hT', hS', hI',
    auxiliaryStageCopy_antitone N W T T' A D 1
      (sosBudget_hmsos_antitone T X.history.lower.intermediateHmsos) hT' hT (periodize hTdiff),
    auxiliaryStageCopy_antitone N W T T' A D 2
      (sosBudget_graph_antitone T X.history.lower.intermediateHmsos.1) hT' hT (periodize hTdiff),
    auxiliaryStageCopy_antitone N W S S' A D 2 X.history.lower.finalSos hS' hS (periodize hSdiff),
    fun c hc => ⟨hT c hc, hS c hc, hI c hc⟩, hTdiff, hSdiff, hIdiff,
    copiedStageDifferences N W A D φ S T S' T' hS' hT' hS hT hSdiff hTdiff,
    copiedStageDifferences N W A D φ I S I' S' hI' hS' hI hS hIdiff hSdiff⟩

end
end TiltedIsing.Impl.RG
