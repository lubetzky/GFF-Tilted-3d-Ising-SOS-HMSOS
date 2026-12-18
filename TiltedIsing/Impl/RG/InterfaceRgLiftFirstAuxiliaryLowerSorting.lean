-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryLowerRecovery
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerSorting
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerColumns
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockEnds
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorLabelEligibility
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLift
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement
import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryWindows
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion
import TiltedIsing.Impl.Tetris.SortingPeriodic

/-! # Lower sorting on the lift-first copied supports -/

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

private theorem liftFirstLowerStage_sort_of_copy {L : AddSubgroup HexCoord}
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

/-- The singleton collar of an anchored change is contained in its actual
lifted support component's collar on the same diagonal sheet. -/
theorem liftFirstCollar_of_change {Λ : AddSubgroup HexCoord}
    (P : TorusPartialMatching Λ) (root : P.liftSupport)
    {G : Λ →+ Cube} (i : Fin 3) {σ τ : Cube → Bool}
    (F : Finset (CylAxisDefect G i τ)) (hF : CylAxisDefectFamilySeparated F)
    (hp : σ = combineCylAxisDefectFamily G i τ F hF)
    (hA : ∀ (d : ↥F) (r : Square), r ∈ cylAxisSupportLift G i d.val.support →
      ∃ root' : P.liftSupport,
        (∀ f ∈ cylLiftFirstComponentFaces G i τ d.val.support r,
          ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root') ∧
        (∀ c, axisPlanePoint i c ∈ cylLiftedSupportComponent G i d.val.support r →
          σ c ≠ τ c → IsWCube (P.liftComponent root') c))
    (c : Cube) (hc : IsWCube (P.liftComponent root) c) (h : σ c ≠ τ c) :
    ∀ f ∈ axisReferenceFootprint i τ (nbhd2 {axisPlanePoint i c}),
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root := by
  obtain ⟨d, hd, hs⟩ := cyl_patch_changed_spin_support F hF c (hp ▸ h)
  obtain ⟨r, hf, hr⟩ := hA ⟨d, hd⟩ (axisPlanePoint i c) hs
  have hreach := (hc 0).2.trans ((hr c ⟨hs, .refl⟩ h 0).2.symm)
  intro f hface v hv
  have he := hf f (cylLiftFirst_singletonFootprint_subset i τ hs hface) v hv
  exact ⟨he.1, hreach.trans he.2⟩

variable {S₀ : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S₀)

local notation "Λ" => diagonalLattice S₀.n S₀.Θ₁ S₀.Θ₂

/-- Every changed cube can be placed on the chosen lift by a source period. -/
theorem liftFirst_stageChange_lifts (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (root : P.liftSupport) (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (σ : Cube → Bool)
    (hσ : σ = X.history.lower.intermediate ∨ σ = X.history.lower.finalSurface ∨ σ = X.history.interface)
    (x : Cube) (hx : σ x ≠ auxiliaryReference S₀ x) :
    ∃ d : Λ, IsWCube (P.liftComponent root) (x + auxiliaryPeriodMap S₀ d) := by
  have hall (j : Fin 6) : hexTri x j ∈ P.liftSupport :=
    hW (auxiliaryLiftFirst_stageChange_in_window X σ hσ x hx (hexTri_mem_projection x j))
  have hcovered (k : Fin 6) : quotientHex Λ (hexTri x k) ∈ P.support := hall k
  obtain ⟨v, hv, he⟩ := liftComponent_projects_onto_support P hP root (hcovered 0)
  obtain ⟨hd, hcolor⟩ := (quotientHex_eq_iff Λ v (hexTri x 0)).mp he
  let d : Λ := ⟨v.1 - (hexTri x 0).1, hd⟩
  have hshift (k : Fin 6) : hexTri (x + auxiliaryPeriodMap S₀ d) k = translateHex d.val (hexTri x k) := by
    rw [hexTri_translate]
    exact congrArg (fun t => translateHex t _) (matchingPeriodHom_projection S₀.planeMatching d)
  have hv' : hexTri (x + auxiliaryPeriodMap S₀ d) 0 = v := by
    rw [hshift]
    exact Prod.ext (by change (hexTri x 0).1 + (v.1 - (hexTri x 0).1) = v.1; abel) hcolor.symm
  exact ⟨d, hexTri_all_mem_of_one
    (fun _ _ hv hu hadj => liftComponent_closed P root hv hu hadj) _
    (fun j => by rw [hshift]; exact liftSupport_translate P d.property (hall j)) (hv' ▸ hv)⟩

/-- Sorting each changed lower-stage fiber of the actual copied block
returns the reference fiber in its destination cylinder. In directions
0 and 1 the complete fiber comparisons allow periods outside the common
stabilizer only until two anchored dots identify them (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirst_lowerStageCopy_sorts_on_changedColumns
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn S₀.planeMatching)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (N : PeriodicHoneycombMatching Λ) (hN : P.ContainedIn N)
    (h₃ : AuxiliarySectorVerticalActive S₀) (height : ℤ) :
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let W := P.liftComponent root
    let T := X.history.lower.intermediate
    let S := X.history.lower.finalSurface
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
  obtain ⟨T', S', _, hpT', hpS', _, ht₁, ht₂, hs₂, hc, hTchange, hSchange, _, hchange, _⟩ :=
    auxiliaryLiftFirst_stagesCopy X P hP root hM hW N hN height
  have hcopy (c : Cube) (h : MeetsW W c) : T' (c - D) = T (c - A) ∧ S' (c - D) = S (c - A) :=
    ⟨(hc c h).1, (hc c h).2.1⟩
  have identity {σ τ σ' τ' : Cube → Bool}
      (hdiff : ∀ c, σ' (c - D) ≠ τ' (c - D) ↔ ∃ d : Λ, let x := c - G d
        IsWCube W x ∧ σ (x - A) ≠ τ (x - A)) (he : σ = τ) : σ' = τ' := by
    funext c
    by_contra h
    have hn : σ' (c + D - D) ≠ τ' (c + D - D) := by rwa [add_sub_cancel_right]
    obtain ⟨_, _, hx⟩ := (hdiff (c + D)).mp hn
    exact hx (congrFun he _)
  refine ⟨T', S', hpT', hpS', ht₁, ht₂, hs₂, hcopy, hTchange, hSchange, hchange,
    identity hTchange, identity hchange, ?_⟩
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
      (hσ : σ = T ∨ σ = S ∨ σ = X.history.interface) (c : Cube) (hc : σ c ≠ φ c) :
      ∃ d : Λ, IsWCube W (c + matchingPeriodHom M d) := by
    exact liftFirst_stageChange_lifts X P hP root hW σ hσ c hc
  have outerActive (h : ∃ c, T c ≠ φ c) :
      HasFiberEnds 0 T ∧ HasFiberEnds 0 φ ∧ AntitoneIn 0 φ ∧ tetris 0 T = φ := by
    obtain ⟨c, hc⟩ := h
    have h0 : lozengeCount (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).matching 0 ≠ 0 :=
      fun he => hc (congrFun (X.outerStep.1 he) c)
    exact ⟨auxiliarySector_hasFiberEnds_of_cylSurface S₀ h₃ X.history.lower.intermediatePeriodic 0 h0,
      auxiliaryReference_hasFiberEnds S₀ 0 h0,
      antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S₀) 0,
      (X.outerStep.2 h0).1⟩
  have innerActive (h : ∃ c, S c ≠ T c) :
      HasFiberEnds 1 S ∧ HasFiberEnds 1 T ∧ AntitoneIn 1 T ∧ tetris 1 S = T := by
    obtain ⟨c, hc⟩ := h
    have h1 : lozengeCount (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).matching 1 ≠ 0 :=
      fun he => hc (congrFun (X.innerStep.1 he) c)
    exact ⟨auxiliarySector_hasFiberEnds_of_cylSurface S₀ h₃ X.history.lower.finalPeriodic 1 h1,
      (X.innerStep.2 h1).2.1,
      sosBudget_hmsos_antitone T X.history.lower.intermediateHmsos,
      (X.innerStep.2 h1).1⟩
  have hmon := antitoneIn_of_isMonotoneSurface
    (isMonotoneSurface_of_monotone3 (matchingSurface_monotone N)) 0
  have href (c : Cube) (hc : MeetsW W c) : matchingSurface N (c + t) = φ c := by
    have h := auxiliaryRootedReference_spin_eq_of_meets S₀.planeMatching N P hM hN root height
      (c + A) (meets c hc)
    change φ (c + A - A) = matchingSurface N (c + A - D) at h
    rw [add_sub_cancel_right, add_sub_assoc] at h
    exact h.symm
  have outerAnchor (c : Cube) (hc : IsWCube W c) (h : T c ≠ φ c) :=
    liftFirstCollar_of_change P root 0 X.history.lower.outerDefects X.history.lower.outerSeparated
      X.history.lower.intermediateIsPatch
      (fun d r hr => auxiliaryLiftFirst_outer_diagonalComponent X P hW h₃ d hr) c hc h
  have innerAnchor (c : Cube) (hc : IsWCube W c) (h : S c ≠ T c) :=
    liftFirstCollar_of_change P root 1 X.history.lower.innerDefects X.history.lower.innerSeparated
      X.history.lower.finalIsPatch
      (fun d r hr => auxiliaryLiftFirst_inner_diagonalComponent X P hW d hr) c hc h
  constructor
  · refine liftFirstLowerStage_sort_of_copy M N P hP hM hN root 0
      X.history.lower.intermediatePeriodic.1 (auxiliaryReference_periodic S₀)
      hpT' (matchingSurface_periodic N) (fun x hx => (hcopied x hx).1)
      (stageLift T (Or.inl rfl)) (changes hTchange) outerActive outerAnchor ?_
    intro c hc h z hz
    obtain ⟨_, he, ha, _⟩ := outerActive ⟨c, h⟩
    let v (q : Square) := charge (axisDefectSupport.axisFiber 0 φ q)
    have hg := axisHeightGraph_of_antitone 0 φ ha he
    exact anchoredColumn_eq 0 z hg hmon href
      (outerAnchor c hc h _ (axisColumnDot_mem 0 φ v hg _ z hz))
  · have liftInner (c : Cube) (hc : S c ≠ T c) :
        ∃ d : Λ, IsWCube W (c + matchingPeriodHom M d) := by
      by_cases h : T c = φ c
      · exact stageLift S (Or.inr (Or.inl rfl)) c (fun he => hc (he.trans h.symm))
      · exact stageLift T (Or.inl rfl) c h
    refine liftFirstLowerStage_sort_of_copy M N P hP hM hN root 1
      X.history.lower.finalPeriodic.1 X.history.lower.intermediatePeriodic.1
      hpS' hpT' (fun x hx => (hcopied x hx).2) liftInner (changes hchange) innerActive innerAnchor ?_
    intro c hc h z hz
    obtain ⟨_, he, ha, _⟩ := innerActive ⟨c, h⟩
    let v (q : Square) := charge (axisDefectSupport.axisFiber 1 T q)
    have hg := axisHeightGraph_of_antitone 1 T ha he
    exact anchoredColumn_eq 1 z hg ht₁ (fun x hx => (hcopied x hx).1)
      (innerAnchor c hc h _ (axisColumnDot_mem 1 T v hg _ z hz))

end TiltedIsing.Impl.RG
