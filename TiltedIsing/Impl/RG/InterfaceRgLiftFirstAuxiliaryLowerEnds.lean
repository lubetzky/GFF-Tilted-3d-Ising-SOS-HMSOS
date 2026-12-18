-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryLowerSteps
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRotation
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryStageEnds
import TiltedIsing.Impl.Interface.GraphSurfacePaths
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockEnds

/-! # No-bubble tests for the lower sorting frames -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

private theorem rotated_noBubble_of_vertical_graph {i : Fin 3} (hi : i ≠ 2)
    {σ : Cube → Bool} (hmono : AntitoneIn 2 σ)
    (hvertical : HasVerticalEnds σ) (hends : HasFiberEnds i σ) :
    PlaneNoBubble (axisRotatedConfig i σ) := by
  let ρ := axisRotatedConfig i σ
  let H (z : Square) := charge (axisDefectSupport.axisFiber 2 σ z)
  have hgraph : AxisHeightGraph 2 σ H :=
    axisHeightGraph_of_antitone 2 σ hmono (hasFiberEndsTwo_iff.mpr hvertical)
  refine ⟨hasVerticalEnds_rot hends, ?_⟩
  suffices paths : ∀ c : Cube,
      (σ c = true → ∃ d, OccupiedPath ρ (axisRotateCube i c) d ∧ InOccupiedLowerTail ρ d) ∧
      (σ c = false → ∃ d, VacantPath ρ (axisRotateCube i c) d ∧ InVacantUpperTail ρ d) by
    constructor
    · intro d hd
      let c := axisUnrotateCube i d
      have he : axisRotateCube i c = d := axisRotateCube_axisUnrotateCube i d
      simpa only [he] using (paths c).1 hd
    · intro d hd
      let c := axisUnrotateCube i d
      have he : axisRotateCube i c = d := axisRotateCube_axisUnrotateCube i d
      simpa only [he] using (paths c).2 hd
  intro c
  let k₀ := cubeCoord c i
  let z₀ := c.2.2
  let x (k l : ℤ) : Cube := setCubeCoord (c.1, c.2.1, l) i k
  let h (k : ℤ) := H (squareOfCube (setCubeCoord c i k))
  let r (l : ℤ) := axisRotateCube i (c.1, c.2.1, l)
  have xheight (k l : ℤ) : σ (x k l) = decide (l < h k) := by
    have he : x k l = axisColumnCube 2 (squareOfCube (setCubeCoord c i k)) l := by
      fin_cases i <;> first | exact (hi rfl).elim | rfl
    rw [he, hgraph]
  have xself (l : ℤ) : x k₀ l = (c.1, c.2.1, l) := by
    fin_cases i <;> first | exact (hi rfl).elim | rfl
  have rspin (l : ℤ) : ρ (r l) = decide (l < h k₀) := by
    change σ (axisUnrotateCube i (axisRotateCube i (c.1, c.2.1, l))) = _
    rw [axisUnrotateCube_axisRotateCube, ← xself l, xheight]
  have rstep (l : ℤ) : TiltedIsing.StarAdj (r l) (r (l + 1)) := by
    have he : l - (l + 1) = -1 := by omega
    fin_cases i <;> norm_num [r, axisRotateCube, axisPlanePoint, cubeCoord, TiltedIsing.StarAdj, he]
  have rfiber (k l : ℤ) : ρ ((r l).1, (r l).2.1, k) = decide (l < h k) := by
    rw [← xheight]
    change σ (axisUnrotateCube i ((r l).1, (r l).2.1, k)) = σ (x k l)
    congr 1
    fin_cases i <;> rfl
  have rheight (l : ℤ) : (r l).2.2 = k₀ := by
    fin_cases i <;> first | exact (hi rfl).elim | rfl
  have center : r z₀ = axisRotateCube i c := by cases c; rfl
  have hc (b : Bool) (hb : σ c = b) : decide (z₀ < h k₀) = b :=
    (rspin z₀).symm.trans (by rw [center]; exact
      (congrArg σ (axisUnrotateCube_axisRotateCube i c)).trans hb)
  obtain ⟨⟨L, hL⟩, ⟨R, hR⟩⟩ := hends c
  have below (k : ℤ) (hk : k < L) : z₀ < h k := by
    have he := hL k hk
    change σ (x k z₀) = true at he
    rwa [xheight, decide_eq_true_eq] at he
  have above (k : ℤ) (hk : R ≤ k) : h k ≤ z₀ := by
    have he := hR k hk
    change σ (x k z₀) = false at he
    rwa [xheight, decide_eq_false_iff_not, not_lt] at he
  constructor
  · intro htrue
    obtain ⟨m, hm⟩ := ((Set.finite_Icc L k₀).image h).bddBelow
    let l := min z₀ (m - 1)
    have hl : l ≤ z₀ := min_le_left _ _
    have hh : z₀ < h k₀ := of_decide_eq_true (hc true htrue)
    have spin (w : ℤ) (hw : w ≤ z₀) : ρ (r w) = true := by
      rw [rspin, decide_eq_true_eq]
      exact lt_of_le_of_lt hw hh
    have path (w : ℤ) (hw : w ≤ z₀) : OccupiedPath ρ (r z₀) (r w) := by
      induction w, hw using Int.leInductionDown with
      | base => exact .refl
      | pred w hw ih =>
        have hs := rstep (w - 1)
        rw [sub_add_cancel] at hs
        exact ih.tail ⟨spin w hw, spin (w - 1) (by omega), interfaceCubeStarGraph.adj_symm hs⟩
    refine ⟨r l, center ▸ path l hl, ⟨(r l).1, (r l).2.1⟩, k₀ + 1, rfl, rfl, ?_, ?_⟩
    · rw [rheight]
      omega
    · intro k hk
      rw [rfiber, decide_eq_true_eq]
      by_cases hkl : k < L
      · exact hl.trans_lt (below k hkl)
      · have hkm : m ≤ h k := hm (Set.mem_image_of_mem h ⟨by omega, by omega⟩)
        have hle : l ≤ m - 1 := min_le_right _ _
        omega
  · intro hfalse
    obtain ⟨m, hm⟩ := ((Set.finite_Icc k₀ R).image h).bddAbove
    let l := max z₀ m
    have hl : z₀ ≤ l := le_max_left _ _
    have hh : h k₀ ≤ z₀ := not_lt.mp (of_decide_eq_false (hc false hfalse))
    have spin (w : ℤ) (hw : z₀ ≤ w) : ρ (r w) = false := by
      rw [rspin, decide_eq_false_iff_not, not_lt]
      exact hh.trans hw
    have path (w : ℤ) (hw : z₀ ≤ w) : VacantPath ρ (r z₀) (r w) := by
      induction w, hw using Int.leInduction with
      | base => exact .refl
      | succ w hw ih =>
        exact ih.tail ⟨spin w hw, spin (w + 1) (by omega), rstep w⟩
    refine ⟨r l, center ▸ path l hl, ⟨(r l).1, (r l).2.1⟩, k₀, rfl, rfl, ?_, ?_⟩
    · rw [rheight]
    · intro k hk
      rw [rfiber, decide_eq_false_iff_not, not_lt]
      by_cases hkr : R ≤ k
      · exact (above k hkr).trans hl
      · have hkm : h k ≤ m := hm (Set.mem_image_of_mem h ⟨hk, by omega⟩)
        exact hkm.trans (le_max_right _ _)

variable {S₀ : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S₀)
local notation "Λ" => diagonalLattice S₀.n S₀.Θ₁ S₀.Θ₂

/-- The copied lower output configurations pass the no-bubble tests in
both active lower sorting frames. Moving along the physical vertical
direction fills the finite gap to the tail of the active sorting fiber
(the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirst_lowerStageCopy_rotatedNoBubble
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (N : InterfaceMatchingSector) (hL : diagonalLattice N.n N.Θ₁ N.Θ₂ = Λ)
    (hN : P.ContainedIn (hL ▸ N.planeMatching))
    (h₃M : AuxiliarySectorVerticalActive S₀) (h₃N : AuxiliarySectorVerticalActive N)
    (height : ℤ) :
    let N' : PeriodicHoneycombMatching Λ := hL ▸ N.planeMatching
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let W := P.liftComponent root
    let T := X.history.lower.intermediate
    let S := X.history.lower.finalSurface
    let φ := auxiliaryReference S₀
    let G := matchingPeriodHom N'
    ∃ T' S' : Cube → Bool,
      CylInterface G T' ∧ CylInterface G S' ∧ IsHMSOSSurface T' ∧ IsSosInputSurface S' ∧
      (∀ c, MeetsW W c → T' (c - D) = T (c - A) ∧ S' (c - D) = S (c - A)) ∧
      AuxiliaryStageCopySupport N' W A D φ T T' ∧ AuxiliaryStageCopySupport N' W A D φ S S' ∧
      (∀ c, S' (c - D) ≠ T' (c - D) ↔
        ∃ d : Λ, let x := c - G d
          IsWCube W x ∧ S (x - A) ≠ T (x - A)) ∧
      (lozengeCount N.n N.Θ₁ N.Θ₂ N.matching 0 = 0 → T' = matchingSurface N') ∧
      (lozengeCount N.n N.Θ₁ N.Θ₂ N.matching 0 ≠ 0 →
        tetris 0 T' = matchingSurface N' ∧ PlaneNoBubble (axisRotatedConfig 0 T')) ∧
      (lozengeCount N.n N.Θ₁ N.Θ₂ N.matching 1 = 0 → S' = T') ∧
      (lozengeCount N.n N.Θ₁ N.Θ₂ N.matching 1 ≠ 0 →
        tetris 1 S' = T' ∧ HasFiberEnds 1 T' ∧ PlaneNoBubble (axisRotatedConfig 1 S')) := by
  intro N' a b A D W T S φ G
  obtain ⟨T', S', hT, hS, ht, hs, hcopy, htDiff, hsDiff, hdiff, h0, htSort, h1, hsSort⟩ :=
    auxiliaryLiftFirst_lowerStageCopy_sortingSteps X P hP root hM hW
      N hL hN h₃M h₃N height
  have cast_period {L L' : AddSubgroup HexCoord} (e : L = L')
      (M : PeriodicHoneycombMatching L) (σ : Cube → Bool) :
      CylPeriodic (matchingPeriodHom (e ▸ M)) σ → CylPeriodic (matchingPeriodHom M) σ := by
    cases e
    exact id
  have ends (σ : Cube → Bool) (hσ : CylInterface G σ) (i : Fin 3)
      (hi : lozengeCount N.n N.Θ₁ N.Θ₂ N.matching i ≠ 0) : HasFiberEnds i σ :=
    auxiliarySector_hasFiberEnds_of_cylSurface N h₃N
      ⟨cast_period hL N.planeMatching σ hσ.1, hσ.2.1⟩ i hi
  refine ⟨T', S', hT, hS, ht, hs, hcopy, htDiff, hsDiff, hdiff, h0, ?_, h1, ?_⟩
  · intro h
    exact ⟨htSort h, rotated_noBubble_of_vertical_graph (by decide : (0 : Fin 3) ≠ 2)
      (sosBudget_graph_antitone T' ht.1) hT.2.1 (ends T' hT 0 h)⟩
  · intro h
    exact ⟨(hsSort h).1, (hsSort h).2,
      rotated_noBubble_of_vertical_graph (by decide : (1 : Fin 3) ≠ 2) hs hS.2.1 (ends S' hS 1 h)⟩

/-- A cylinder stage which is a graph in the physical vertical direction
has no bubbles when read along an active horizontal sorting direction. -/
theorem auxiliaryLiftFirst_rotatedNoBubble_of_verticalGraph {i : Fin 3} (hi : i ≠ 2)
    {σ : Cube → Bool} (hmono : AntitoneIn 2 σ)
    (hvertical : HasVerticalEnds σ) (hends : HasFiberEnds i σ) :
    PlaneNoBubble (axisRotatedConfig i σ) :=
  rotated_noBubble_of_vertical_graph hi hmono hvertical hends

end TiltedIsing.Impl.RG
