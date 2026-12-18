-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryHistoryCopy
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockHistoryCopy
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalSupport
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerSorting
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerColumns
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerOwners
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryStageEnds

/-! # Lift-first transport of actual stage owners across period maps -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

private theorem liftFirstSupport_quotientRelations
    {L : AddSubgroup HexCoord} (M N : PeriodicHoneycombMatching L)
    (P : TorusPartialMatching L) (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (hM : P.ContainedIn M) (hN : P.ContainedIn N) (root : P.liftSupport)
    (i : Fin 3) (a b t : Cube) {τ τ' : Cube → Bool} {h : Square → ℤ}
    (hg : AxisHeightGraph i τ h)
    (hp : CylPeriodic (matchingPeriodHom M) τ) (hp' : CylPeriodic (matchingPeriodHom N) τ')
    (x y : Cube)
    (hdots : ∀ c, (c = x ∨ c = y) → ∀ z ∈ nbhd2 {axisPlanePoint i c},
      ∀ v ∈ projectedPlaquetteTriangles (axisColumnDot i z (h z)).1, v ∈ P.liftComponent root)
    (hcols : ∀ c, (c = x ∨ c = y) → ∀ z ∈ nbhd2 {axisPlanePoint i c}, ∀ k,
      τ' (axisColumnCube i z k + t) = τ (axisColumnCube i z k)) :
    let G := matchingPeriodHom M
    let G' := matchingPeriodHom N
    let q (z : Cube) : CylAxisSquareTorus G i := QuotientAddGroup.mk (axisProjection i (z - a))
    let q' (z : Cube) : CylAxisSquareTorus G' i := QuotientAddGroup.mk (axisProjection i (z - b))
    (q x = q y ↔ q' x = q' y) ∧
    (CylAxisQuotientSqStarAdj G i (q x) (q y) ↔ CylAxisQuotientSqStarAdj G' i (q' x) (q' y)) := by
  dsimp only
  rw [axisQuotient_eq_iff, axisQuotient_eq_iff, axisQuotient_adj_iff, axisQuotient_adj_iff]
  let G := matchingPeriodHom M
  let G' := matchingPeriodHom N
  have center (c : Cube) : axisProjection i c ∈ nbhd2 {axisPlanePoint i c} := by
    change axisPlanePoint i c ∈ nbhd2 {axisPlanePoint i c}
    exact mem_nbhd2_of_sqStarDist_le (a := axisPlanePoint i c) (by simp) (by simp [sqStarDist_eq_supDist])
  have near (v : Square) (hv : SqStarAdj (axisProjection i x) v) : v ∈ nbhd2 {axisPlanePoint i x} := by
    apply mem_nbhd2_of_sqStarDist_le (a := axisPlanePoint i x) (by simp)
    have hadj := sqStarGraph.adj_symm hv
    change sqStarDist v (axisProjection i x) ≤ 2
    rw [sqStarDist_eq_supDist, hadj.2]
    decide
  have hperiod (d : L) (v : Square) (hv : v ∈ nbhd2 {axisPlanePoint i x}) :
      axisProjection i (y + G d) = v ↔ axisProjection i (y + G' d) = v := by
    constructor
    · intro he
      obtain ⟨hs, _⟩ := lowerCollar_period M M P hP hM hM root i hg hp (t := 0)
        (hdots x (Or.inl rfl) v hv) (hdots y (Or.inr rfl) _ (center y))
        (by simp) (by simp) d (by rwa [map_add] at he)
      rw [← periodMapStabilizer P hP M N hM hN root ⟨d, hs⟩]
      exact he
    · intro he
      obtain ⟨_, hs⟩ := lowerCollar_period M N P hP hM hN root i hg hp'
        (hdots x (Or.inl rfl) v hv) (hdots y (Or.inr rfl) _ (center y))
        (hcols x (Or.inl rfl) v hv) (hcols y (Or.inr rfl) _ (center y))
        d (by rwa [map_add] at he)
      rw [hs]
      exact he
  refine ⟨exists_congr (fun d => hperiod d _ (center x)), ?_⟩
  apply exists_congr
  intro d
  constructor
  · intro hd
    rw [(hperiod d _ (near _ hd)).mp rfl]
    exact hd
  · intro hd
    rw [(hperiod d _ (near _ hd)).mpr rfl]
    exact hd

variable {S₀ : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S₀)
local notation "Λ" => diagonalLattice S₀.n S₀.Θ₁ S₀.Θ₂

/-- The admissible destination history retains the actual outer, inner and
third-stage defect owners on each lifted changed column. Period relations
are read from the anchored sorting dots in the revised window. -/
theorem auxiliaryLiftFirst_historyCopy_with_owners
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn S₀.planeMatching)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (N : HoneycombTorusMatching Λ)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv S₀.n S₀.Θ₁ S₀.Θ₂ S₀.localEmbedding N))
    (h₃M : AuxiliarySectorVerticalActive S₀)
    (h₃N : AuxiliarySectorVerticalActive
      (interfaceMatchingSectorOf S₀.n S₀.Θ₁ S₀.Θ₂ S₀.localEmbedding N))
    (height : ℤ) :
    let N₀ := interfaceMatchingSectorOf S₀.n S₀.Θ₁ S₀.Θ₂ S₀.localEmbedding N
    let N' := N₀.planeMatching
    let a := height - matchingHeight S₀.planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let W := P.liftComponent root
    let T := X.history.lower.intermediate
    let H := X.history.lower.finalSurface
    let I := X.history.interface
    let φ := auxiliaryReference S₀
    ∃ Y : AuxiliaryInterfaceHistory N₀,
      (∀ c, MeetsW W c →
        Y.history.lower.intermediate (c - D) = T (c - A) ∧
        Y.history.lower.finalSurface (c - D) = H (c - A) ∧
        Y.history.interface (c - D) = I (c - A)) ∧
      AuxiliaryStageCopySupport N' W A D φ T Y.history.lower.intermediate ∧
      AuxiliaryStageCopySupport N' W A D φ H Y.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport N' W A D φ I Y.history.interface ∧
      AuxiliaryOwnerSupportMatch 0 X.history.lower.outerDefects Y.history.lower.outerDefects T W A D ∧
      AuxiliaryOwnerSupportMatch 1 X.history.lower.innerDefects Y.history.lower.innerDefects H W A D ∧
      AuxiliaryOwnerSupportMatch 2 X.history.verticalDefects Y.history.verticalDefects I W A D := by
  intro N₀ N' a b A D W T H I φ
  let M := S₀.planeMatching
  let t := A - D
  obtain ⟨Y, hcopy, hT, hH, hI, hinner, hvert⟩ :=
    auxiliaryLiftFirst_historyCopy X P hP root hM hW N hN h₃M h₃N height
  have hA : diagProj A = 0 := by simp [A, a, diagProj]
  have liftStage (σ : Cube → Bool)
      (hσ : σ = T ∨ σ = H ∨ σ = I) (x : Cube) (hx : σ x ≠ φ x) :
      ∃ d : Λ, IsWCube W (x + auxiliaryPeriodMap S₀ d + A) := by
    obtain ⟨d, hd⟩ := liftFirst_stageChange_lifts X P hP root hW σ hσ x hx
    exact ⟨d, fun j => by rw [hexTri_vertical _ _ hA]; exact hd j⟩
  have meet_shift (x : Cube) (hx : MeetsW W x) : MeetsW W (x + A) := by
    obtain ⟨j, hj⟩ := hx
    exact ⟨j, by rwa [hexTri_vertical _ _ hA]⟩
  have is_shift (x : Cube) (hx : IsWCube W x) : IsWCube W (x - A) := by
    intro j
    rw [sub_eq_add_neg, hexTri_vertical _ _ (by simp [A, a, diagProj])]
    exact hx j
  have refCopy (x : Cube) (hx : MeetsW W x) : matchingSurface N' (x + t) = φ x := by
    have he := auxiliaryRootedReference_spin_eq_of_meets M N' P hM hN root height
      (x + A) (meet_shift x hx)
    change φ (x + A - A) = matchingSurface N' (x + A - D) at he
    rw [add_sub_cancel_right, add_sub_assoc] at he
    exact he.symm
  have copy (x : Cube) (hx : MeetsW W x) :
      Y.history.lower.intermediate (x + t) = T x ∧ Y.history.lower.finalSurface (x + t) = H x := by
    have hh := hcopy (x + A) (meet_shift x hx)
    change Y.history.lower.intermediate (x + A - D) = T (x + A - A) ∧
      Y.history.lower.finalSurface (x + A - D) = H (x + A - A) ∧ _ at hh
    rw [add_sub_cancel_right, add_sub_assoc] at hh
    exact ⟨hh.1, hh.2.1⟩
  have relations (i : Fin 3) {σ τ τ' : Cube → Bool}
      (hp : CylPeriodic (matchingPeriodHom M) τ) (hp' : CylPeriodic (matchingPeriodHom N') τ')
      (hmono : AntitoneIn i τ') (hcopyτ : ∀ x, MeetsW W x → τ' (x + t) = τ x)
      (hgraph : (∃ c, σ c ≠ τ c) → HasFiberEnds i τ ∧ AntitoneIn i τ)
      (hcollar : ∀ c, IsWCube W c → σ c ≠ τ c →
        ∀ f ∈ axisReferenceFootprint i τ (nbhd2 {axisPlanePoint i c}),
          ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W)
      (x y : Cube) (hx : IsWCube W x) (hy : IsWCube W y)
      (hxd : σ (x - A) ≠ τ (x - A)) (hyd : σ (y - A) ≠ τ (y - A)) :
      let q (z : Cube) : CylAxisSquareTorus (auxiliaryPeriodMap S₀) i :=
        QuotientAddGroup.mk (axisProjection i (z - A))
      let q' (z : Cube) : CylAxisSquareTorus (auxiliaryPeriodMap N₀) i :=
        QuotientAddGroup.mk (axisProjection i (z - D))
      (q x = q y ↔ q' x = q' y) ∧
      (CylAxisQuotientSqStarAdj (auxiliaryPeriodMap S₀) i (q x) (q y) ↔
        CylAxisQuotientSqStarAdj (auxiliaryPeriodMap N₀) i (q' x) (q' y)) := by
    obtain ⟨hend, hm⟩ := hgraph ⟨x - A, hxd⟩
    let h := fun z => charge (axisDefectSupport.axisFiber i τ z)
    have hg := axisHeightGraph_of_antitone i τ hm hend
    have dots (c : Cube) (hc : IsWCube W c) (hd : σ c ≠ τ c)
        (z : Square) (hz : z ∈ nbhd2 {axisPlanePoint i c}) :
        ∀ v ∈ projectedPlaquetteTriangles (axisColumnDot i z (h z)).1, v ∈ W :=
      hcollar c hc hd _ (axisColumnDot_mem i τ h hg _ z hz)
    have he := liftFirstSupport_quotientRelations M N' P hP hM hN root i 0 (D - A) t hg
      hp hp' (x - A) (y - A)
      (by
        rintro _ (rfl | rfl)
        · exact dots _ (is_shift _ hx) hxd
        · exact dots _ (is_shift _ hy) hyd)
      (by
        rintro _ (rfl | rfl) z hz
        · exact anchoredColumn_eq i z hg hmono hcopyτ (dots _ (is_shift _ hx) hxd z hz)
        · exact anchoredColumn_eq i z hg hmono hcopyτ (dots _ (is_shift _ hy) hyd z hz))
    dsimp only at he
    simp only [sub_zero, show ∀ c : Cube, c - A - (D - A) = c - D by intro c; abel] at he
    exact he
  refine ⟨Y, hcopy, hT, hH, hI, ?_, ?_, ?_⟩
  · exact axisOwners_of_lift 0 W A D _ X.history.lower.outerSeparated X.history.lower.outerSupportsNonempty
      X.history.lower.intermediateIsPatch.symm _ Y.history.lower.outerSeparated Y.history.lower.outerSupportsNonempty
      Y.history.lower.intermediateIsPatch.symm X.history.lower.intermediatePeriodic.1 (auxiliaryReference_periodic S₀)
      (liftStage T (Or.inl rfl)) hT
      (relations 0 (auxiliaryReference_periodic S₀) (matchingSurface_periodic N')
        (antitoneIn_of_isMonotoneSurface (isMonotoneSurface_of_monotone3 (matchingSurface_monotone N')) 0)
        refCopy (fun ⟨x, hx⟩ =>
          ⟨auxiliaryReference_hasFiberEnds S₀ 0 (fun he => hx (congrFun (X.outerStep.1 he) _)),
            (auxiliaryReference_isMonotone S₀).1⟩)
        (liftFirstCollar_of_change P root 0 _ X.history.lower.outerSeparated
          X.history.lower.intermediateIsPatch
          (fun d _ hd => auxiliaryLiftFirst_outer_diagonalComponent X P hW h₃M d hd)))
  · have hlift (x : Cube) (hx : H x ≠ T x) : ∃ d : Λ, IsWCube W (x + auxiliaryPeriodMap S₀ d + A) := by
      by_cases he : T x = φ x
      · exact liftStage H (Or.inr (Or.inl rfl)) x (fun hh => hx (hh.trans he.symm))
      · exact liftStage T (Or.inl rfl) x he
    exact axisOwners_of_lift 1 W A D _ X.history.lower.innerSeparated X.history.lower.innerSupportsNonempty
      X.history.lower.finalIsPatch.symm _ Y.history.lower.innerSeparated Y.history.lower.innerSupportsNonempty
      Y.history.lower.finalIsPatch.symm X.history.lower.finalPeriodic.1 X.history.lower.intermediatePeriodic.1
      hlift hinner
      (relations 1 X.history.lower.intermediatePeriodic.1 Y.history.lower.intermediatePeriodic.1
        (antitoneIn1_of_hmsosSurface Y.history.lower.intermediateHmsos) (fun x hx => (copy x hx).1)
        (fun ⟨x, hx⟩ => ⟨(X.innerStep.2 (fun he => hx (congrFun (X.innerStep.1 he) _))).2.1,
          antitoneIn1_of_hmsosSurface X.history.lower.intermediateHmsos⟩)
        (liftFirstCollar_of_change P root 1 _ X.history.lower.innerSeparated
          X.history.lower.finalIsPatch (fun d _ hd => auxiliaryLiftFirst_inner_diagonalComponent X P hW d hd)))
  · have hlift (x : Cube) (hx : I x ≠ H x) : ∃ d : Λ, IsWCube W (x + auxiliaryPeriodMap S₀ d + A) := by
      by_cases he : H x = φ x
      · exact liftStage I (Or.inr (Or.inr rfl)) x (fun hh => hx (hh.trans he.symm))
      · exact liftStage H (Or.inr (Or.inl rfl)) x he
    exact axisOwners_of_lift 2 W A D _ X.history.verticalSeparated X.history.verticalNonempty
      X.history.interfaceIsPatch.symm _ Y.history.verticalSeparated Y.history.verticalNonempty
      Y.history.interfaceIsPatch.symm X.history.interfaceAdmissible.1 X.history.lower.finalPeriodic.1
      hlift hvert
      (relations 2 X.history.lower.finalPeriodic.1 Y.history.lower.finalPeriodic.1
        Y.history.lower.finalSos (fun x hx => (copy x hx).2)
        (fun _ => ⟨hasFiberEndsTwo_iff.mpr X.history.lower.finalPeriodic.2, X.history.lower.finalSos⟩)
        (liftFirstCollar_of_change P root 2 _ X.history.verticalSeparated
          X.history.interfaceIsPatch (fun d _ hd => auxiliaryLiftFirst_third_diagonalComponent X P hW d hd)))

end TiltedIsing.Impl.RG
