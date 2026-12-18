-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerSorting
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalSupport
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion

/-! # Transverse relations of the copied lower sorting stages -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

private theorem lowerSupport_quotientRelations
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

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- The two quotient projections give the same equality and star-adjacency
relations on anchored outer and inner changed columns of an actual block.
Both relations use the destination shift of the copied reference
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_lowerSupport_quotientRelations
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆ P.support)
    (N : PeriodicHoneycombMatching Λ) (hN : P.ContainedIn N)
    (h₃ : AuxiliarySectorVerticalActive S₀) (height : ℤ) (a b : Cube) :
    let W := P.liftComponent root
    let T := B.val.history.lower.intermediate
    let S := B.val.history.lower.finalSurface
    let φ := auxiliaryReference S₀
    let G := matchingPeriodHom (S₀).planeMatching
    let G' := matchingPeriodHom N
    let rel (i : Fin 3) (σ τ : Cube → Bool) := ∀ x y, IsWCube W x → IsWCube W y →
      σ x ≠ τ x → σ y ≠ τ y →
      let q (z : Cube) : CylAxisSquareTorus G i := QuotientAddGroup.mk (axisProjection i (z - a))
      let q' (z : Cube) : CylAxisSquareTorus G' i := QuotientAddGroup.mk (axisProjection i (z - b))
      (q x = q y ↔ q' x = q' y) ∧
      (CylAxisQuotientSqStarAdj G i (q x) (q y) ↔ CylAxisQuotientSqStarAdj G' i (q' x) (q' y))
    rel 0 T φ ∧ rel 1 S T := by
  intro W T S φ G G' rel
  let M := (S₀).planeMatching
  obtain ⟨T', _, hpT', _, _, _, _, _, _, _, _, _, _, hcols0, hcols1⟩ :=
    auxiliaryNormalizedBlock_lowerStageCopy_referenceColumns U s B P hP root hM hW N hN h₃ height
  constructor
  · intro x y hxW hyW hx hy
    have h0 : lozengeCount (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).matching 0 ≠ 0 :=
      fun h => hx (congrFun (B.val.outerStep.1 h) x)
    have hg := axisHeightGraph_of_antitone 0 φ
      (antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S₀) 0)
      (auxiliaryReference_hasFiberEnds S₀ 0 h0)
    apply lowerSupport_quotientRelations M N P hP hM hN root 0 a b _ hg
      (auxiliaryReference_periodic S₀) (matchingSurface_periodic N) x y
    · rintro c (rfl | rfl) z hz
      · exact auxiliaryNormalizedBlock_outerCollar_in_lift U s B P root hW h₃ hxW hx _
          (axisColumnDot_mem 0 φ _ hg _ z hz)
      · exact auxiliaryNormalizedBlock_outerCollar_in_lift U s B P root hW h₃ hyW hy _
          (axisColumnDot_mem 0 φ _ hg _ z hz)
    · rintro c (rfl | rfl) z hz
      · exact hcols0 _ hxW hx z hz
      · exact hcols0 _ hyW hy z hz
  · intro x y hxW hyW hx hy
    have h1 : lozengeCount (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).matching 1 ≠ 0 :=
      fun h => hx (congrFun (B.val.innerStep.1 h) x)
    have hg := axisHeightGraph_of_antitone 1 T
      (sosBudget_hmsos_antitone T B.val.history.lower.intermediateHmsos)
      (B.val.innerStep.2 h1).2.1
    apply lowerSupport_quotientRelations M N P hP hM hN root 1 a b _ hg
      B.val.history.lower.intermediatePeriodic.1 hpT' x y
    · rintro c (rfl | rfl) z hz
      · exact auxiliaryNormalizedBlock_innerCollar_in_lift U s B P root hW hxW hx _
          (axisColumnDot_mem 1 T _ hg _ z hz)
      · exact auxiliaryNormalizedBlock_innerCollar_in_lift U s B P root hW hyW hy _
          (axisColumnDot_mem 1 T _ hg _ z hz)
    · rintro c (rfl | rfl) z hz
      · exact hcols1 _ hxW hx z hz
      · exact hcols1 _ hyW hy z hz

end TiltedIsing.Impl.RG
