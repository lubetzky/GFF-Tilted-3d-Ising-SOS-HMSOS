-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerColumns
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion
import TiltedIsing.Impl.Tetris.SortingPeriodic

/-! # Sorting on the copied lower-stage fibers -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

private theorem axisColumnCube_coord (i : Fin 3) (x : Cube) :
    axisColumnCube i (axisProjection i x) (cubeCoord x i) = x := by
  fin_cases i <;> rcases x with ⟨x, y, z⟩ <;> rfl

private theorem axisColumnCube_add_shift (i : Fin 3) (z : Square) (k : ℤ) (v : Cube) :
    axisColumnCube i z k + v = axisColumnCube i (z + axisProjection i v) (k + cubeCoord v i) := by
  fin_cases i <;> rfl

private theorem sortingCollar_self (i : Fin 3) (c : Cube) :
    axisProjection i c ∈ nbhd2 {axisPlanePoint i c} := by
  change axisPlanePoint i c ∈ nbhd2 {axisPlanePoint i c}
  exact mem_nbhd2_of_sqStarDist_le (a := axisPlanePoint i c) (by simp)
    (by simp [sqStarDist_eq_supDist])

/-- A period aligning two anchored sorting dots belongs to the common stabilizer. -/
theorem lowerCollar_period {L : AddSubgroup HexCoord}
    (M N : PeriodicHoneycombMatching L) (P : TorusPartialMatching L)
    (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (hM : P.ContainedIn M) (hN : P.ContainedIn N) (root : P.liftSupport)
    (i : Fin 3) {τ τ' : Cube → Bool} {h : Square → ℤ} {t : Cube}
    (hg : AxisHeightGraph i τ h) (hp : CylPeriodic (matchingPeriodHom N) τ')
    {z w : Square}
    (hz : ∀ v ∈ projectedPlaquetteTriangles (axisColumnDot i z (h z)).1, v ∈ P.liftComponent root)
    (hw : ∀ v ∈ projectedPlaquetteTriangles (axisColumnDot i w (h w)).1, v ∈ P.liftComponent root)
    (hcopyz : ∀ k, τ' (axisColumnCube i z k + t) = τ (axisColumnCube i z k))
    (hcopyw : ∀ k, τ' (axisColumnCube i w k + t) = τ (axisColumnCube i w k))
    (d : L) (hd : w + axisProjection i (matchingPeriodHom N d) = z) :
    d ∈ P.componentStabilizer root ∧ matchingPeriodHom M d = matchingPeriodHom N d := by
  let g := matchingPeriodHom N d
  have level (k : ℤ) :
      axisColumnCube i w k + t + g = axisColumnCube i z (k + cubeCoord g i) + t := by
    rw [add_right_comm _ t g, axisColumnCube_add_shift, hd]
  have step (k : ℤ) : decide (k + cubeCoord g i < h z) = decide (k < h w) := by
    rw [← hg z, ← hg w, ← hcopyz, ← hcopyw, ← level]
    exact hp d _
  have hl : h w - 1 + cubeCoord g i < h z := by simpa using step (h w - 1)
  have hr : h z ≤ h w + cubeCoord g i := by simpa using step (h w)
  have hheight : h z = h w + cubeCoord g i := by omega
  let a := axisColumnDot i w (h w)
  let b := axisColumnDot i z (h z)
  have he : interfaceTranslateBond g a.1 = b.1 := by
    change (axisColumnCube i w (h w - 1) + g, i) = (axisColumnCube i z (h z - 1), i)
    rw [axisColumnCube_add_shift, hd, hheight]
    congr 2
    omega
  obtain ⟨v, hv⟩ := projectedPlaquetteTriangles_nonempty a.1
  have hvg : translateHex d.val v ∈ projectedPlaquetteTriangles b.1 := by
    change translateHex d.val v ∈ (projectedPlaquetteTriangles b.1 : Set HexVertex)
    rw [← he, projectedPlaquetteTriangles_translateBond, diagProj_matchingPeriodHom N d]
    exact ⟨v, hv, rfl⟩
  have hs := mem_componentStabilizer_of_meet P root d.property (hw v hv) (hz _ hvg)
  exact ⟨hs, periodMapStabilizer P hP M N hM hN root ⟨d, hs⟩⟩

private theorem lowerStage_sort_of_copy {L : AddSubgroup HexCoord}
    (M N : PeriodicHoneycombMatching L) (P : TorusPartialMatching L)
    (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (hM : P.ContainedIn M) (hN : P.ContainedIn N) (root : P.liftSupport)
    (i : Fin 3) {σ τ σ' τ' : Cube → Bool} {t : Cube}
    (hpσ : CylPeriodic (matchingPeriodHom M) σ) (hpτ : CylPeriodic (matchingPeriodHom M) τ)
    (hpσ' : CylPeriodic (matchingPeriodHom N) σ') (hpτ' : CylPeriodic (matchingPeriodHom N) τ')
    (hcopy : ∀ x, MeetsW (P.liftComponent root) x → σ' (x + t) = σ x)
    (hlift : ∀ x, σ x ≠ τ x → ∃ d : L, IsWCube (P.liftComponent root) (x + matchingPeriodHom M d))
    (hchange : ∀ x, σ' (x + t) ≠ τ' (x + t) ↔ ∃ d : L,
      let y := x - matchingPeriodHom N d
      IsWCube (P.liftComponent root) y ∧ σ y ≠ τ y)
    (hactive : (∃ x, σ x ≠ τ x) →
      HasFiberEnds i σ ∧ HasFiberEnds i τ ∧ AntitoneIn i τ ∧ tetris i σ = τ)
    (hcollar : ∀ x, IsWCube (P.liftComponent root) x → σ x ≠ τ x →
      ∀ f ∈ axisReferenceFootprint i τ (nbhd2 {axisPlanePoint i x}),
        ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root)
    (hcols : ∀ x, IsWCube (P.liftComponent root) x → σ x ≠ τ x →
      ∀ z ∈ nbhd2 {axisPlanePoint i x}, ∀ k : ℤ,
        τ' (axisColumnCube i z k + t) = τ (axisColumnCube i z k)) :
    ∀ x y, axisProjection i x = axisProjection i y → σ' y ≠ τ' y → tetris i σ' x = τ' x := by
  let W := P.liftComponent root
  let G := matchingPeriodHom N
  let F := matchingPeriodHom M
  intro x y hxy hy
  let z := y - t
  have hz : z + t = y := sub_add_cancel _ _
  obtain ⟨d₀, hcW, hc⟩ := (hchange z).mp (hz.symm ▸ hy)
  let c := z - G d₀
  let u := t + G d₀
  have he : c + u = y := by dsimp [c, u, z]; abel
  have hx : axisProjection i x = axisProjection i (c + u) := by rwa [he]
  obtain ⟨hσends, hτends, hτ, hsort⟩ := hactive ⟨c, hc⟩
  let H (v : Square) := charge (axisDefectSupport.axisFiber i τ v)
  have hg : AxisHeightGraph i τ H := axisHeightGraph_of_antitone i τ hτ hτends
  have dot (y : Cube) (hyW : IsWCube W y) (hy : σ y ≠ τ y)
      (v : Square) (hv : v ∈ nbhd2 {axisPlanePoint i y}) :
      ∀ p ∈ projectedPlaquetteTriangles (axisColumnDot i v (H v)).1, p ∈ W :=
    hcollar y hyW hy _ (axisColumnDot_mem i τ H hg _ v hv)
  have source_in_lift (y : Cube) (hp : axisProjection i y = axisProjection i c) (hy : σ y ≠ τ y) :
      IsWCube W y := by
    obtain ⟨d, hyW⟩ := hlift y hy
    let y' := y + F d
    have hy' : σ y' ≠ τ y' := by
      change σ (y + matchingPeriodHom M d) ≠ τ (y + matchingPeriodHom M d)
      rwa [hpσ, hpτ]
    have hproj : axisProjection i y' + axisProjection i (F (-d)) = axisProjection i c := by
      rw [← map_add, show y' + F (-d) = y by dsimp [y', F]; rw [map_neg, add_neg_cancel_right]]
      exact hp
    obtain ⟨hs, _⟩ := lowerCollar_period M M P hP hM hM root i hg hpτ (t := 0)
      (dot c hcW hc _ (sortingCollar_self i c))
      (dot y' hyW hy' _ (sortingCollar_self i y'))
      (by simp) (by simp) (-d) hproj
    intro j
    have hj := (hs (hexTri y' j)).mpr (hyW j)
    rw [← diagProj_matchingPeriodHom M (-d), ← hexTri_translate] at hj
    have hback : y' + matchingPeriodHom M (-d) = y := by
      dsimp [y', F]
      rw [map_neg, add_neg_cancel_right]
    rwa [hback] at hj
  have compare (y : Cube) (hp : axisProjection i y = axisProjection i c) :
      σ' (y + u) = σ y ∧ τ' (y + u) = τ y := by
    have ref : τ' (y + u) = τ y := by
      rw [show y + u = y + t + G d₀ by dsimp [u]; abel, hpτ']
      have h := hcols c hcW hc _ (sortingCollar_self i c) (cubeCoord y i)
      rwa [← hp, axisColumnCube_coord] at h
    refine ⟨?_, ref⟩
    rw [show y + u = y + t + G d₀ by dsimp [u]; abel, hpσ']
    by_cases hy : σ y ≠ τ y
    · exact hcopy y ⟨0, source_in_lift y hp hy 0⟩
    have ref₀ : τ' (y + t) = τ y := by
      have h := hcols c hcW hc _ (sortingCollar_self i c) (cubeCoord y i)
      rwa [← hp, axisColumnCube_coord] at h
    by_cases hdiff : σ' (y + t) ≠ τ' (y + t)
    · obtain ⟨d, hyW, hyDiff⟩ := (hchange y).mp hdiff
      let y' := y - G d
      have hproj : axisProjection i y' + axisProjection i (G d) = axisProjection i c := by
        rw [← map_add, sub_add_cancel]
        exact hp
      obtain ⟨_, hper⟩ := lowerCollar_period M N P hP hM hN root i hg hpτ'
        (dot c hcW hc _ (sortingCollar_self i c))
        (dot y' hyW hyDiff _ (sortingCollar_self i y'))
        (hcols c hcW hc _ (sortingCollar_self i c))
        (hcols y' hyW hyDiff _ (sortingCollar_self i y')) d hproj
      have hy' : y' + F d = y := by
        change y' + matchingPeriodHom M d = y
        rw [hper]
        exact sub_add_cancel _ _
      exact (hy (by rwa [← hy', hpσ, hpτ])).elim
    · exact (not_ne_iff.mp hdiff).trans (ref₀.trans (not_ne_iff.mp hy).symm)
  have hf : fiber i σ' x = fiber i (fun y => σ (y + -u)) x := by
    funext m
    let y := setCubeCoord x i m - u
    have hy : y + u = setCubeCoord x i m := sub_add_cancel _ _
    have hxy : axisProjection i (setCubeCoord x i m) = axisProjection i x := by fin_cases i <;> rfl
    have hp : axisProjection i y = axisProjection i c := by
      rw [map_sub, hxy, hx, map_add, add_sub_cancel_right]
    have h := (compare y hp).1
    rw [hy] at h
    simpa only [fiber, y, sub_eq_add_neg] using h
  change sorted (fiber i σ' x) (cubeCoord x i) = τ' x
  rw [hf]
  change tetris i (fun y => σ (y + -u)) x = τ' x
  rw [tetris_translate i σ hσends, hsort, ← sub_eq_add_neg]
  have he := (compare (x - u) (by rw [map_sub, hx, map_add, add_sub_cancel_right])).2
  rwa [sub_add_cancel, eq_comm] at he

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- Sorting each changed lower-stage fiber of the actual copied block
returns the reference fiber in its destination cylinder. In directions
0 and 1 the complete fiber comparisons allow periods outside the common
stabilizer only until two anchored dots identify them (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_lowerStageCopy_sorts_on_changedColumns
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (N : PeriodicHoneycombMatching Λ) (hN : P.ContainedIn N)
    (h₃ : AuxiliarySectorVerticalActive S₀) (height : ℤ) :
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let W := P.liftComponent root
    let T := B.val.history.lower.intermediate
    let S := B.val.history.lower.finalSurface
    let φ := auxiliaryReference S₀
    let G := matchingPeriodHom N
    ∃ T' S' : Cube → Bool,
      CylPeriodic G T' ∧ CylPeriodic G S' ∧ AntitoneIn 1 T' ∧ AntitoneIn 2 T' ∧
      AntitoneIn 2 S' ∧
      (∀ c, MeetsW W c → T' (c - D) = T (c - A) ∧ S' (c - D) = S (c - A)) ∧
      AuxiliaryStageCopySupport N W A D φ T T' ∧ AuxiliaryStageCopySupport N W A D φ S S' ∧
      (∀ c, S' (c - D) ≠ T' (c - D) ↔
        ∃ d : Λ, let x := c - G d
          IsWCube W x ∧ S (x - A) ≠ T (x - A)) ∧
      (T = φ → T' = matchingSurface N) ∧ (S = T → S' = T') ∧
      (∀ x y, axisProjection 0 x = axisProjection 0 y →
        T' y ≠ matchingSurface N y → tetris 0 T' x = matchingSurface N x) ∧
      (∀ x y, axisProjection 1 x = axisProjection 1 y → S' y ≠ T' y → tetris 1 S' x = T' x) := by
  intro a b A D W T S φ G
  obtain ⟨T', S', hpT', hpS', ht₁, ht₂, hs₂, hcopy, hTchange, hSchange, hchange,
    hTId, hSId, hcols0, hcols1⟩ :=
    auxiliaryNormalizedBlock_lowerStageCopy_referenceColumns U s B P hP root hM hW N hN h₃ height
  refine ⟨T', S', hpT', hpS', ht₁, ht₂, hs₂, hcopy, hTchange, hSchange, hchange, hTId, hSId, ?_⟩
  let M := (S₀).planeMatching
  let t := A - D
  have hA : diagProj A = 0 := by simp [A, diagProj]
  have meets (c : Cube) (hc : MeetsW W c) : MeetsW W (c + A) := by
    obtain ⟨j, hj⟩ := hc
    exact ⟨j, by rwa [hexTri_vertical _ _ hA]⟩
  have hcopied (c : Cube) (hc : MeetsW W c) : T' (c + t) = T c ∧ S' (c + t) = S c := by
    have h := hcopy (c + A) (meets c hc)
    change T' (c + A - D) = T (c + A - A) ∧ S' (c + A - D) = S (c + A - A) at h
    rw [add_sub_cancel_right] at h
    simpa only [t, sub_eq_add_neg, add_assoc] using h
  have changes {σ τ σ' τ' : Cube → Bool}
      (h : ∀ c, σ' (c - D) ≠ τ' (c - D) ↔ ∃ d : Λ, let x := c - G d
        IsWCube W x ∧ σ (x - A) ≠ τ (x - A)) (x : Cube) :
      σ' (x + t) ≠ τ' (x + t) ↔ ∃ d : Λ, let y := x - G d
        IsWCube W y ∧ σ y ≠ τ y := by
    rw [show x + t = x + A - D by dsimp [t]; abel, h]
    refine exists_congr (fun d => ?_)
    dsimp only
    have he : x + A - G d - A = x - G d := by abel
    have hw : IsWCube W (x + A - G d) ↔ IsWCube W (x - G d) := by
      rw [show x + A - G d = x - G d + A by abel]
      simp only [IsWCube, hexTri_vertical _ _ hA]
    rw [he, hw]
  have stageLift (σ : Cube → Bool)
      (hσ : σ = T ∨ σ = S ∨ σ = B.val.history.interface) (c : Cube) (hc : σ c ≠ φ c) :
      ∃ d : Λ, IsWCube W (c + matchingPeriodHom M d) := by
    obtain ⟨d, hd⟩ := auxiliaryNormalizedBlock_stageChange_lifts U s B P hP root hW σ hσ c hc 0
    change IsWCube W (c + matchingPeriodHom M d + 0) at hd
    exact ⟨d, by simpa only [add_zero] using hd⟩
  have outerActive (h : ∃ c, T c ≠ φ c) :
      HasFiberEnds 0 T ∧ HasFiberEnds 0 φ ∧ AntitoneIn 0 φ ∧ tetris 0 T = φ := by
    obtain ⟨c, hc⟩ := h
    have h0 : lozengeCount (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).matching 0 ≠ 0 :=
      fun he => hc (congrFun (B.val.outerStep.1 he) c)
    exact ⟨auxiliarySector_hasFiberEnds_of_cylSurface S₀ h₃ B.val.history.lower.intermediatePeriodic 0 h0,
      auxiliaryReference_hasFiberEnds S₀ 0 h0,
      antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S₀) 0,
      (B.val.outerStep.2 h0).1⟩
  have innerActive (h : ∃ c, S c ≠ T c) :
      HasFiberEnds 1 S ∧ HasFiberEnds 1 T ∧ AntitoneIn 1 T ∧ tetris 1 S = T := by
    obtain ⟨c, hc⟩ := h
    have h1 : lozengeCount (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).matching 1 ≠ 0 :=
      fun he => hc (congrFun (B.val.innerStep.1 he) c)
    exact ⟨auxiliarySector_hasFiberEnds_of_cylSurface S₀ h₃ B.val.history.lower.finalPeriodic 1 h1,
      (B.val.innerStep.2 h1).2.1,
      sosBudget_hmsos_antitone T B.val.history.lower.intermediateHmsos,
      (B.val.innerStep.2 h1).1⟩
  constructor
  · exact lowerStage_sort_of_copy M N P hP hM hN root 0
      B.val.history.lower.intermediatePeriodic.1 (auxiliaryReference_periodic S₀)
      hpT' (matchingSurface_periodic N) (fun x hx => (hcopied x hx).1)
      (stageLift T (Or.inl rfl)) (changes hTchange) outerActive
      (fun x hx hd => auxiliaryNormalizedBlock_outerCollar_in_lift U s B P root hW h₃ hx hd)
      hcols0
  · have liftInner (c : Cube) (hc : S c ≠ T c) :
        ∃ d : Λ, IsWCube W (c + matchingPeriodHom M d) := by
      by_cases h : T c = φ c
      · exact stageLift S (Or.inr (Or.inl rfl)) c (fun he => hc (he.trans h.symm))
      · exact stageLift T (Or.inl rfl) c h
    exact lowerStage_sort_of_copy M N P hP hM hN root 1
      B.val.history.lower.finalPeriodic.1 B.val.history.lower.intermediatePeriodic.1
      hpS' hpT' (fun x hx => (hcopied x hx).2) liftInner (changes hchange) innerActive
      (fun x hx hd => auxiliaryNormalizedBlock_innerCollar_in_lift U s B P root hW hx hd)
      hcols1

end TiltedIsing.Impl.RG
