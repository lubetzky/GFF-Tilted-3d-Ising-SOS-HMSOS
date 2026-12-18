-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerSorting
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryStageEnds
import TiltedIsing.Impl.Lozenge.TorusSectorIndex
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorActivity

/-! # Both lower inverse steps on the destination cylinder -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

private theorem lowerSort_global_of_changed (i : Fin 3) {σ τ : Cube → Bool}
    (hτ : AntitoneIn i τ) (hends : HasFiberEnds i τ)
    (hchanged : ∀ x y, axisProjection i x = axisProjection i y → σ y ≠ τ y →
      tetris i σ x = τ x) :
    tetris i σ = τ := by
  funext x
  by_cases h : ∃ y, axisProjection i x = axisProjection i y ∧ σ y ≠ τ y
  · obtain ⟨y, hxy, hy⟩ := h
    exact hchanged x y hxy hy
  have hf : fiber i σ x = fiber i τ x := by
    funext k
    by_contra hk
    exact h ⟨setCubeCoord x i k, by fin_cases i <;> rfl, hk⟩
  change sorted (fiber i σ x) (cubeCoord x i) = τ x
  rw [hf]
  exact congrFun (tetris_eq_self_of_antitone i τ hends hτ) x

private theorem lowerSort_eq_of_inactive (i : Fin 3) {σ τ : Cube → Bool}
    (hp : Function.Periodic τ (TiltedIsing.unitVec i))
    (hchanged : ∀ x y, axisProjection i x = axisProjection i y → σ y ≠ τ y →
      tetris i σ x = τ x) :
    σ = τ := by
  funext y
  by_contra hy
  let z := axisProjection i y
  let k := charge (fiber i σ y)
  have h (m : ℤ) : τ (axisColumnCube i z m) = decide (m < k) := by
    have hp : axisProjection i (axisColumnCube i z m) = axisProjection i y :=
      axisColumnCube_plane _ _ _
    have hs := (hchanged _ y hp hy).symm
    have geom : cubeCoord (axisColumnCube i z m) i = m := by fin_cases i <;> rfl
    have hf : fiber i σ (axisColumnCube i z m) = fiber i σ y := by
      rw [fiber_eq_sortingFiberBase (i := i) σ (axisColumnCube i z m),
        fiber_eq_sortingFiberBase (i := i) σ y]
      change fiber i σ (axisSortingFiberBase i (axisProjection i (axisColumnCube i z m))) =
        fiber i σ (axisSortingFiberBase i (axisProjection i y))
      rw [hp]
    change τ (axisColumnCube i z m) = sorted (fiber i σ (axisColumnCube i z m)) _ at hs
    rwa [geom, hf] at hs
  have hstep : axisColumnCube i z (k - 1) + TiltedIsing.unitVec i = axisColumnCube i z k := by
    rw [← axisColumnCube_succ]
    congr 1
    omega
  have he := hp (axisColumnCube i z (k - 1))
  rw [hstep, h k, h (k - 1)] at he
  simp at he

private theorem auxiliarySector_unit_period (N : InterfaceMatchingSector)
    (i : Fin 3) (h0 : lozengeCount N.n N.Θ₁ N.Θ₂ N.matching i = 0)
    {σ : Cube → Bool} (hper : CylPeriodic (auxiliaryPeriodMap N) σ) (hmono : AntitoneIn i σ) :
    Function.Periodic σ (TiltedIsing.unitVec i) := by
  apply inactiveSector_intermediate_constant N.n N.Θ₁ N.Θ₂ N.matching i h0
  · intro c hc
    have he : stepCube (c - TiltedIsing.unitVec i) i = c := by
      fin_cases i <;> simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec, Prod.sub_def]
    have h := hmono (c - TiltedIsing.unitVec i)
    rw [he, hc] at h
    cases hs : σ (c - TiltedIsing.unitVec i)
    · rw [hs] at h
      exact h rfl
    · rfl
  · intro v hv
    rw [← InterfaceMatchingSector.planeMatching_eq_positiveLift N] at hv
    obtain ⟨d, rfl⟩ := hv
    exact hper d

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- The actual copied lower graphs satisfy both destination inverse sorting
steps. In an inactive direction the destination reference is constant along
that fiber, so a changed fiber would contradict its two distinct sorted
spins (Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_lowerStageCopy_sortingSteps
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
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
    let T := B.val.history.lower.intermediate
    let S := B.val.history.lower.finalSurface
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
      (lozengeCount N.n N.Θ₁ N.Θ₂ N.matching 0 ≠ 0 → tetris 0 T' = matchingSurface N') ∧
      (lozengeCount N.n N.Θ₁ N.Θ₂ N.matching 1 = 0 → S' = T') ∧
      (lozengeCount N.n N.Θ₁ N.Θ₂ N.matching 1 ≠ 0 → tetris 1 S' = T' ∧ HasFiberEnds 1 T') := by
  intro N' a b A D W T S φ G
  obtain ⟨T', S', hT, hS, ht₁, ht₂, hs₂, hcopy, hTdiff, hSdiff, hdiff, _, _, hout, hin⟩ :=
    auxiliaryNormalizedBlock_lowerStageCopy_sorts_on_changedColumns U s B P hP root hM hW N' hN h₃M height
  have transport {L L' : AddSubgroup HexCoord} (e : L = L')
      (M : PeriodicHoneycombMatching L) :
      matchingSurface (e ▸ M) = matchingSurface M ∧
      (∀ σ, CylPeriodic (matchingPeriodHom (e ▸ M)) σ ↔ CylPeriodic (matchingPeriodHom M) σ) ∧
      (CylNoVerticalPeriod (matchingPeriodHom (e ▸ M)) ↔ CylNoVerticalPeriod (matchingPeriodHom M)) := by
    cases e
    exact ⟨rfl, fun _ => Iff.rfl, Iff.rfl⟩
  obtain ⟨he, hp, hnp⟩ := transport hL N.planeMatching
  have hno : CylNoVerticalPeriod G := hnp.mpr (cylNoVerticalPeriod_auxiliary N h₃N)
  have hrefends : HasVerticalEnds (matchingSurface N') := he.symm ▸ auxiliaryReference_hasVerticalEnds N h₃N
  have hTends := auxiliaryNormalizedBlock_stage_verticalEnds_of_copySupport U s B P hP root
    hM N' hN h₃M hno hrefends T T' (Or.inl rfl) A D hTdiff
  have hSends := auxiliaryNormalizedBlock_stage_verticalEnds_of_copySupport U s B P hP root
    hM N' hN h₃M hno hrefends S S' (Or.inr (Or.inl rfl)) A D hSdiff
  have hNorder := antitoneIn_of_isMonotoneSurface
    (isMonotoneSurface_of_monotone3 (matchingSurface_monotone N')) 0
  refine ⟨T', S', ⟨hT, planeNoBubble_of_antitone2_ends ht₂ hTends⟩,
    ⟨hS, planeNoBubble_of_antitone2_ends hs₂ hSends⟩,
    ⟨isGraphConfiguration_of_antitone2_ends ht₂ hTends,
      columnHeight_antitone_x2 T' (hasFiberEndsTwo_iff.mpr hTends) ht₁⟩,
    hs₂, hcopy, hTdiff, hSdiff, hdiff, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hper := matchingSurface_unit_period_of_count_zero N.n N.Θ₁ N.Θ₂ N.matching 0 h0
    rw [← InterfaceMatchingSector.planeMatching_eq_positiveLift N, ← he] at hper
    exact lowerSort_eq_of_inactive 0 hper hout
  · intro h0
    exact lowerSort_global_of_changed 0 hNorder (he.symm ▸ auxiliaryReference_hasFiberEnds N 0 h0) hout
  · intro h1
    exact lowerSort_eq_of_inactive 1 (auxiliarySector_unit_period N 1 h1 ((hp T').mp hT) ht₁) hin
  · intro h1
    have hends : HasFiberEnds 1 T' :=
      auxiliarySector_hasFiberEnds_of_cylSurface N h₃N ⟨(hp T').mp hT, hTends⟩ 1 h1
    exact ⟨lowerSort_global_of_changed 1 ht₁ hends hin, hends⟩

/-- The two copied lower steps apply to every history block of the actual
auxiliary marked gas on every destination matching containing its raw
tiles (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryGas_historyBlock_lowerStage_sortingSteps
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
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N₀.planeMatching root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let W := P.liftComponent root
    let T := B.val.history.lower.intermediate
    let S := B.val.history.lower.finalSurface
    let φ := auxiliaryReference S₀
    let G := matchingPeriodHom N₀.planeMatching
    ∃ T' S' : Cube → Bool,
      CylInterface G T' ∧ CylInterface G S' ∧ IsHMSOSSurface T' ∧ IsSosInputSurface S' ∧
      (∀ c, MeetsW W c → T' (c - D) = T (c - A) ∧ S' (c - D) = S (c - A)) ∧
      AuxiliaryStageCopySupport N₀.planeMatching W A D φ T T' ∧ AuxiliaryStageCopySupport N₀.planeMatching W A D φ S S' ∧
      (∀ c, S' (c - D) ≠ T' (c - D) ↔
        ∃ d : Λ, let x := c - G d
          IsWCube W x ∧ S (x - A) ≠ T (x - A)) ∧
      (lozengeCount N₀.n N₀.Θ₁ N₀.Θ₂ N₀.matching 0 = 0 → T' = matchingSurface N₀.planeMatching) ∧
      (lozengeCount N₀.n N₀.Θ₁ N₀.Θ₂ N₀.matching 0 ≠ 0 → tetris 0 T' = matchingSurface N₀.planeMatching) ∧
      (lozengeCount N₀.n N₀.Θ₁ N₀.Θ₂ N₀.matching 1 = 0 → S' = T') ∧
      (lozengeCount N₀.n N₀.Θ₁ N₀.Θ₂ N₀.matching 1 ≠ 0 → tetris 1 S' = T' ∧ HasFiberEnds 1 T') := by
  intro N₀ a b A D W T S φ G
  have hW := auxiliaryGas_historyBlock_window_subset U s t g B hB P hWin
  have h₃N : AuxiliarySectorVerticalActive N₀ :=
    auxiliaryGasPattern_verticalActive_of_block U s t h₃M g B hB N hTiles
  exact auxiliaryNormalizedBlock_lowerStageCopy_sortingSteps U s B P hP root hM hW
    N₀ rfl hN h₃M h₃N height

end TiltedIsing.Impl.RG
