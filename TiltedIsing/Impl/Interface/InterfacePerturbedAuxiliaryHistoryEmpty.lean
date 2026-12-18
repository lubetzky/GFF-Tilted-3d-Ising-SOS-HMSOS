-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistorySector
public import TiltedIsing.Impl.Tetris.SortingIteration
public import TiltedIsing.Impl.Interface.AuxiliaryFiberTransfer

/-! # The empty auxiliary history

For a monotone reference with vertical ends (the lifted matching surface of a sector with
`N_3(M) > 0`) the unchanged reference is a three-stage history over the cylinder of any period map
for which it is periodic, with zero excess and no components. This gives the lower bound
`1 ≤ F^aux_t(W)` of the source's partition-function convention (Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`], `F^+(M)` over `\mathcal X = \varnothing`, the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped ENNReal
noncomputable section
open scoped Classical

/-- Above a vacant cube of a vertically antitone configuration all cubes are vacant. -/
private theorem vacant_up_of_antitone2 {σ : Cube → Bool} (hσ : AntitoneIn 2 σ) (c : Cube)
    (hc : σ c = false) (k : ℕ) : σ (c.1, c.2.1, c.2.2 + k) = false := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    have hk := hσ (c.1, c.2.1, c.2.2 + k)
    have hstep : stepCube (c.1, c.2.1, c.2.2 + k) 2 = (c.1, c.2.1, c.2.2 + (k + 1 : ℕ)) := by
      simp [stepCube, setCubeCoord, cubeCoord]; ring
    rw [hstep] at hk
    cases h : σ (c.1, c.2.1, c.2.2 + ((k + 1 : ℕ) : ℤ))
    · rfl
    · rw [h, ih] at hk; exact absurd hk (by decide)

/-- Below an occupied cube of a vertically antitone configuration all cubes are occupied. -/
private theorem occupied_down_of_antitone2 {σ : Cube → Bool} (hσ : AntitoneIn 2 σ) (c : Cube)
    (hc : σ c = true) (k : ℕ) : σ (c.1, c.2.1, c.2.2 - k) = true := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    have hk := hσ (c.1, c.2.1, c.2.2 - (k + 1 : ℕ))
    have hstep : stepCube (c.1, c.2.1, c.2.2 - ((k + 1 : ℕ) : ℤ)) 2 =
        (c.1, c.2.1, c.2.2 - (k : ℤ)) := by
      simp [stepCube, setCubeCoord, cubeCoord]; ring
    rw [hstep, ih] at hk
    cases h : σ (c.1, c.2.1, c.2.2 - ((k + 1 : ℕ) : ℤ))
    · rw [h] at hk; exact absurd hk (by decide)
    · rfl

/-- A monotone configuration with vertical ends satisfies the plane no-bubble test: every
occupied (vacant) cube is joined by a vertical `∗`-path to the occupied lower (vacant upper) tail
of its own column. -/
theorem planeNoBubble_of_antitone2_ends {σ : Cube → Bool} (hσ : AntitoneIn 2 σ)
    (hends : HasVerticalEnds σ) : PlaneNoBubble σ := by
  refine ⟨hends, ?_, ?_⟩
  · intro c hc
    obtain ⟨⟨L, hL⟩, -⟩ := hends (c.1, c.2.1)
    set z0 : ℤ := min c.2.2 (L - 1) with hz0
    refine ⟨(c.1, c.2.1, z0), ?_, ⟨(c.1, c.2.1), L, rfl, rfl, (by show z0 < L; omega), ?_⟩⟩
    · have key : ∀ k : ℕ, OccupiedPath σ c (c.1, c.2.1, c.2.2 - k) := by
        intro k
        induction k with
        | zero => unfold OccupiedPath; simp; exact Relation.ReflTransGen.refl
        | succ k ih =>
          refine Relation.ReflTransGen.tail ih ⟨occupied_down_of_antitone2 hσ c hc k,
            occupied_down_of_antitone2 hσ c hc (k + 1), ?_⟩
          refine ⟨by simp, ?_⟩
          simp
      have hk := key (c.2.2 - z0).toNat
      have hnn : 0 ≤ c.2.2 - z0 := by omega
      rw [Int.toNat_of_nonneg hnn] at hk
      simpa using hk
    · intro z hz
      exact hL z hz
  · intro c hc
    obtain ⟨-, ⟨R, hR⟩⟩ := hends (c.1, c.2.1)
    set z0 : ℤ := max c.2.2 R with hz0
    refine ⟨(c.1, c.2.1, z0), ?_, ⟨(c.1, c.2.1), R, rfl, rfl, (by show R ≤ z0; omega), ?_⟩⟩
    · have key : ∀ k : ℕ, VacantPath σ c (c.1, c.2.1, c.2.2 + k) := by
        intro k
        induction k with
        | zero => unfold VacantPath; simp; exact Relation.ReflTransGen.refl
        | succ k ih =>
          refine Relation.ReflTransGen.tail ih ⟨vacant_up_of_antitone2 hσ c hc k,
            vacant_up_of_antitone2 hσ c hc (k + 1), ?_⟩
          refine ⟨by simp, ?_⟩
          simp
      have hk := key (z0 - c.2.2).toNat
      have hnn : 0 ≤ z0 - c.2.2 := by omega
      rw [Int.toNat_of_nonneg hnn] at hk
      simpa using hk
    · intro z hz
      exact hR z hz

/-- A vertically antitone configuration with vertical ends is a graph configuration. -/
theorem isGraphConfiguration_of_antitone2_ends {σ : Cube → Bool} (hσ : AntitoneIn 2 σ)
    (hends : HasVerticalEnds σ) : IsGraphConfiguration σ := by
  intro x z
  let ω := fiber 2 σ (x.1, x.2, 0)
  have hω : HasEnds ω := hends x
  have hanti : Antitone ω := antitone_int_of_succ_le (f := ω) (by
    intro k
    have hk := hσ (x.1, x.2, k)
    simpa [ω, AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hk)
  have heq := sorted_unique ω hω ω hω hanti rfl
  have hcol : charge ω = TiltedIsing.columnHeight σ x := by
    simpa [ω] using charge_column_eq_columnHeight σ x
  simpa [ω, fiber, setCubeCoord, sorted, hcol] using congrFun heq z

/-- A monotone surface with vertical ends is an HMSOS surface. -/
theorem isHMSOSSurface_of_monotone_ends {σ : Cube → Bool} (hσ : IsMonotoneSurface σ)
    (hends : HasVerticalEnds σ) : IsHMSOSSurface σ :=
  ⟨isGraphConfiguration_of_antitone2_ends hσ.2.2 hends,
    columnHeight_antitone_x2 σ (fun c => hends (c.1, c.2.1)) hσ.2.1⟩

variable {Λ : Type} [AddCommGroup Λ] (P : Λ →+ Cube)

/-- The unchanged reference as a three-stage history on the cylinder of `P`. -/
def cylEmptyHistory (φ : Cube → Bool) (hφ : IsMonotoneSurface φ) (hper : CylPeriodic P φ)
    (hends : HasVerticalEnds φ) : CylCompleteHistory P φ hφ := by
  have hsep₀ : CylAxisDefectFamilySeparated (P := P) (i := 0) (φ := φ) ∅ := by
    simp [CylAxisDefectFamilySeparated]
  have hsep₁ : CylAxisDefectFamilySeparated (P := P) (i := 1) (φ := φ) ∅ := by
    simp [CylAxisDefectFamilySeparated]
  have hsep₂ : CylAxisDefectFamilySeparated (P := P) (i := 2) (φ := φ) ∅ := by
    simp [CylAxisDefectFamilySeparated]
  have hpatch : ∀ (i : Fin 3) (hs : CylAxisDefectFamilySeparated (P := P) (i := i) (φ := φ) ∅),
      φ = combineCylAxisDefectFamily P i φ ∅ hs := by
    intro i hs
    funext c
    simp [combineCylAxisDefectFamily]
  exact {
    lower := {
      outerDefects := ∅
      outerSupportsNonempty := by simp
      outerSeparated := hsep₀
      intermediate := φ
      intermediatePeriodic := ⟨hper, hends⟩
      intermediateHmsos := isHMSOSSurface_of_monotone_ends hφ hends
      intermediateIsPatch := hpatch 0 hsep₀
      outerTetris := Or.inr rfl
      innerDefects := ∅
      innerSupportsNonempty := by simp
      innerSeparated := hsep₁
      finalSurface := φ
      finalPeriodic := ⟨hper, hends⟩
      finalSos := hφ.2.2
      finalIsPatch := hpatch 1 hsep₁
      innerTetris := Or.inr rfl }
    verticalDefects := ∅
    verticalNonempty := by simp
    verticalSeparated := hsep₂
    interface := φ
    interfaceAdmissible := ⟨hper, planeNoBubble_of_antitone2_ends hφ.2.2 hends⟩
    interfaceIsPatch := hpatch 2 hsep₂
    verticalTetris := by
      exact tetris_eq_self_of_antitone 2 φ (fun c => hends (c.1, c.2.1)) hφ.2.2 }

/-- The empty history has zero excess. -/
theorem cylEmptyHistory_excess (φ : Cube → Bool) (hφ : IsMonotoneSurface φ)
    (hper : CylPeriodic P φ) (hends : HasVerticalEnds φ) :
    (cylEmptyHistory P φ hφ hper hends).excess = 0 := by
  simp [cylEmptyHistory, CylCompleteHistory.excess]

/-- The empty history has no base components, so its expanded footprints lie in every window. -/
theorem cylEmptyHistory_expandedFootprintsIn (φ : Cube → Bool) (hφ : IsMonotoneSurface φ)
    (hper : CylPeriodic P φ) (hends : HasVerticalEnds φ) (W : Set (CylOrientedFace P)) :
    (cylEmptyHistory P φ hφ hper hends).ExpandedFootprintsIn W := by
  intro C
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h v =>
    rcases v with v | v
    · induction v using SimpleGraph.ConnectedComponent.ind with
      | h d =>
        rcases d with d | d <;> exact (Finset.notMem_empty _ d.2).elim
    · exact (Finset.notMem_empty _ v.2).elim

/-- Sectors with `N_3(M) > 0`: the lifted matching surface has vertical ends. -/
theorem auxiliaryReference_hasVerticalEnds (S : InterfaceMatchingSector)
    (h : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) :
    HasVerticalEnds (auxiliaryReference S) := by
  have hends : HasFiberEnds 2 (matchingSurface S.planeMatching) := by
    rw [InterfaceMatchingSector.planeMatching_eq_positiveLift S]
    exact matchingSurface_hasFiberEnds_of_count_pos S.n S.Θ₁ S.Θ₂ S.matching 2 h
  exact fun x => hends (x.1, x.2, 0)

theorem antitoneIn_of_isMonotoneSurface {σ : Cube → Bool} (h : IsMonotoneSurface σ)
    (i : Fin 3) : AntitoneIn i σ := by
  fin_cases i
  exacts [h.1, h.2.1, h.2.2]

/-- In an active direction the lifted matching surface has fibre ends. -/
theorem auxiliaryReference_hasFiberEnds (S : InterfaceMatchingSector) (i : Fin 3)
    (h : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching i ≠ 0) :
    HasFiberEnds i (auxiliaryReference S) := by
  have h' : HasFiberEnds i (matchingSurface S.planeMatching) := by
    rw [InterfaceMatchingSector.planeMatching_eq_positiveLift S]
    exact matchingSurface_hasFiberEnds_of_count_pos S.n S.Θ₁ S.Θ₂ S.matching i
      (Nat.pos_of_ne_zero h)
  exact h'

/-- Sorting fixes the matching surface in an active direction. -/
theorem auxiliaryReference_tetris_self (S : InterfaceMatchingSector) (i : Fin 3)
    (h : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching i ≠ 0) :
    tetris i (auxiliaryReference S) = auxiliaryReference S :=
  tetris_eq_self_of_antitone i _ (auxiliaryReference_hasFiberEnds S i h)
    (antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S) i)

/-- The unchanged reference is an auxiliary history over a sector with `N_3(M) > 0`
(the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`], `\mathcal X=\varnothing`, `\mathcal I_{M,\varnothing}=M`). -/
def auxiliaryEmptyHistory (S : InterfaceMatchingSector)
    (h : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) : AuxiliaryInterfaceHistory S where
  history := cylEmptyHistory (auxiliaryPeriodMap S) (auxiliaryReference S)
    (auxiliaryReference_isMonotone S) (auxiliaryReference_periodic S)
    (auxiliaryReference_hasVerticalEnds S h)
  outerStep := ⟨fun _ => rfl, fun h0 => ⟨auxiliaryReference_tetris_self S 0 h0,
    fun d hd => (Finset.notMem_empty _ hd).elim⟩⟩
  innerStep := ⟨fun _ => rfl, fun h1 => ⟨auxiliaryReference_tetris_self S 1 h1,
    auxiliaryReference_hasFiberEnds S 1 h1, fun d hd => (Finset.notMem_empty _ hd).elim⟩⟩
  verticalIdentityOfInactive := fun _ => rfl

/-- The empty auxiliary history has zero excess. -/
theorem auxiliaryEmptyHistory_excess (S : InterfaceMatchingSector)
    (h : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) :
    (auxiliaryEmptyHistory S h).history.excess = 0 :=
  cylEmptyHistory_excess _ _ _ (auxiliaryReference_periodic S)
    (auxiliaryReference_hasVerticalEnds S h)

/-- The auxiliary history sum is at least one in every sector, for every window: the empty history
contributes `e^{0} = 1`. -/
theorem one_le_auxiliaryHistorySum (S : InterfaceMatchingSector) (t : ℝ)
    (W : Set (CylOrientedFace (auxiliaryPeriodMap S))) : 1 ≤ auxiliaryHistorySum S t W := by
  unfold auxiliaryHistorySum
  split_ifs with h
  · refine le_trans ?_ (ENNReal.le_tsum
      (⟨auxiliaryEmptyHistory S h, cylEmptyHistory_expandedFootprintsIn _ _ _
        (auxiliaryReference_periodic S) (auxiliaryReference_hasVerticalEnds S h) W⟩ :
        {X : AuxiliaryInterfaceHistory S // X.history.ExpandedFootprintsIn W}))
    simp [auxiliaryEmptyHistory_excess S h]
  · exact le_rfl

end
end TiltedIsing.Impl.Interface
end
