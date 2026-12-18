-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.TwoStepHistory
public import TiltedIsing.Impl.Sos.InnerFootprint
public import TiltedIsing.Impl.Lozenge.Footprint

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge

/-- A face label records its oriented location and the spin on each side. This lets the same
geometric location with opposite side data represent a removed and an added face
(Definition 3.14 [`def:history-footprint`]). -/
structure HistoryFace where
  base : Cube
  axis : Fin 3
  lowerSpin : Bool
  upperSpin : Bool
  deriving DecidableEq

/-- The oriented plaquette labels in a configuration, including either side ordering across a
geometric face (Definition 3.14 [`def:history-footprint`]). -/
def historyFaces (σ : Cube → Bool) : Set HistoryFace :=
  {q | σ q.base = q.lowerSpin ∧
    σ (q.base + TiltedIsing.unitVec q.axis) = q.upperSpin ∧
    q.lowerSpin ≠ q.upperSpin}

/-- The label of a positively oriented surface plaquette. -/
def historyFaceOfSurfacePlaquette {σ : Cube → Bool} (q : SurfacePlaquette σ) : HistoryFace :=
  ⟨q.1.1, q.1.2, true, false⟩

/-- A positively oriented surface plaquette gives its oriented side-data label. -/
theorem historyFaceOfSurfacePlaquette_mem {σ : Cube → Bool}
    (q : SurfacePlaquette σ) : historyFaceOfSurfacePlaquette q ∈ historyFaces σ := by
  rcases q.2 with ⟨hlower, hupper⟩
  change σ q.1.1 = true ∧
    σ (q.1.1 + TiltedIsing.unitVec q.1.2) = false ∧ true ≠ false
  exact ⟨hlower, hupper, by decide⟩

/-- Convert the reference footprint on the relabeled T₁ sorting plane back to common lift
coordinates. The relabeling sends `(x₁,x₂,x₃)` to `(x₂,x₃,x₁)`; its plaquette axes map
cyclically with it (Definition 3.14 [`def:history-footprint`]). -/
def historyFaceOfT1SurfacePlaquette {φ : Cube → Bool}
    (q : SurfacePlaquette (t1SortingRelabel φ)) : HistoryFace :=
  let c := q.1.1
  let i := q.1.2
  ⟨(c.2.2, c.1, c.2.1),
    (match i with
    | 0 => 1
    | 1 => 2
    | 2 => 0), true, false⟩

/-- Relabeling a reference plaquette back to the common lift preserves its face label. -/
theorem historyFaceOfT1SurfacePlaquette_mem {φ : Cube → Bool}
    (q : SurfacePlaquette (t1SortingRelabel φ)) :
    historyFaceOfT1SurfacePlaquette q ∈ historyFaces φ := by
  rcases q with ⟨⟨c, i⟩, hq⟩
  fin_cases i
  · have hq' : IsSurfacePlaquette φ (c.2.2, c.1, c.2.1) 1 := by
      simpa [IsSurfacePlaquette, t1SortingRelabel, TiltedIsing.unitVec] using hq
    rcases hq' with ⟨hlower, hupper⟩
    change φ (c.2.2, c.1, c.2.1) = true ∧
      φ ((c.2.2, c.1, c.2.1) + TiltedIsing.unitVec 1) = false ∧ true ≠ false
    exact ⟨hlower, hupper, by decide⟩
  · have hq' : IsSurfacePlaquette φ (c.2.2, c.1, c.2.1) 2 := by
      simpa [IsSurfacePlaquette, t1SortingRelabel, TiltedIsing.unitVec] using hq
    rcases hq' with ⟨hlower, hupper⟩
    change φ (c.2.2, c.1, c.2.1) = true ∧
      φ ((c.2.2, c.1, c.2.1) + TiltedIsing.unitVec 2) = false ∧ true ≠ false
    exact ⟨hlower, hupper, by decide⟩
  · have hq' : IsSurfacePlaquette φ (c.2.2, c.1, c.2.1) 0 := by
      simpa [IsSurfacePlaquette, t1SortingRelabel, TiltedIsing.unitVec] using hq
    rcases hq' with ⟨hlower, hupper⟩
    change φ (c.2.2, c.1, c.2.1) = true ∧
      φ ((c.2.2, c.1, c.2.1) + TiltedIsing.unitVec 0) = false ∧ true ≠ false
    exact ⟨hlower, hupper, by decide⟩

/-- Map the outer reference footprint to the common oriented-face carrier. -/
def historyT1FaceImage {φ : Cube → Bool}
    (P : Set (SurfacePlaquette (t1SortingRelabel φ))) : Set HistoryFace :=
  historyFaceOfT1SurfacePlaquette '' P

/-- Every outer footprint label is a reference face. -/
theorem historyT1FaceImage_subset_reference {φ : Cube → Bool}
    (P : Set (SurfacePlaquette (t1SortingRelabel φ))) :
    historyT1FaceImage P ⊆ historyFaces φ := by
  rintro q ⟨r, _, rfl⟩
  exact historyFaceOfT1SurfacePlaquette_mem r

/-- The subtype-valued labels of an intermediate surface footprint. -/
def historyFaceImageIn {σ : Cube → Bool} (P : Set (SurfacePlaquette σ)) :
    Set {q : HistoryFace // q ∈ historyFaces σ} :=
  (fun q => ⟨historyFaceOfSurfacePlaquette q, by
    exact historyFaceOfSurfacePlaquette_mem q⟩) '' P

/-- A source history with the finite carrier witness made explicit in the periodic API. -/
abbrev HistoryTwoStep (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (φ : Cube → Bool)
    (hφCarrier : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hφMonotone : IsMonotoneSurface φ) :=
  twoStepHistory n Θ₁ Θ₂ ⟨φ, ⟨M, hφCarrier⟩⟩ hφMonotone

/-- An outer defect selected from the unordered, nonempty-support family. -/
abbrev OuterHistoryDefect {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {φ : Cube → Bool}
    {hφCarrier : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M}
    {hφMonotone : IsMonotoneSurface φ}
    (h : HistoryTwoStep n Θ₁ Θ₂ M φ hφCarrier hφMonotone) :=
  {d : AxisTorusDefect n Θ₁ Θ₂ 0 φ // d ∈ h.outerDefects}

/-- An inner defect selected from the unordered, nonempty-support family. -/
abbrev InnerHistoryDefect {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {φ : Cube → Bool}
    {hφCarrier : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M}
    {hφMonotone : IsMonotoneSurface φ}
    (h : HistoryTwoStep n Θ₁ Θ₂ M φ hφCarrier hφMonotone) :=
  {d : AxisTorusDefect n Θ₁ Θ₂ 1 h.intermediate // d ∈ h.innerDefects}

/-- The faces removed by one outer defect, compared with its reference configuration. -/
def historyRemovedFaces {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {φ : Cube → Bool}
    {hφCarrier : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M}
    {hφMonotone : IsMonotoneSurface φ}
    (h : HistoryTwoStep n Θ₁ Θ₂ M φ hφCarrier hφMonotone)
    (α : OuterHistoryDefect h) : Set HistoryFace :=
  historyFaces φ \ historyFaces (α.1).configuration

/-- The faces added by one outer defect, compared with its reference configuration. -/
def historyAddedFaces {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {φ : Cube → Bool}
    {hφCarrier : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M}
    {hφMonotone : IsMonotoneSurface φ}
    (h : HistoryTwoStep n Θ₁ Θ₂ M φ hφCarrier hφMonotone)
    (α : OuterHistoryDefect h) : Set HistoryFace :=
  historyFaces (α.1).configuration \ historyFaces φ

/-- The subtype-valued labels of an intermediate surface footprint. -/
abbrev IntermediateHistoryFace {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {φ : Cube → Bool}
    {hφCarrier : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M}
    {hφMonotone : IsMonotoneSurface φ}
    (h : HistoryTwoStep n Θ₁ Θ₂ M φ hφCarrier hφMonotone) :=
  {q : HistoryFace // q ∈ historyFaces h.intermediate}

private theorem history_changedCube_has_outerOwner {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {φ : Cube → Bool} {hφCarrier : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M}
    {hφMonotone : IsMonotoneSurface φ}
    (h : HistoryTwoStep n Θ₁ Θ₂ M φ hφCarrier hφMonotone)
    (c : Cube) (hchange : h.intermediate c ≠ φ c) :
    ∃ α : OuterHistoryDefect h,
      (QuotientAddGroup.mk (axisPlanePoint 0 c) : AxisSquareTorus n Θ₁ Θ₂ 0) ∈
        (α.1).support := by
  classical
  let q : AxisSquareTorus n Θ₁ Θ₂ 0 := QuotientAddGroup.mk (axisPlanePoint 0 c)
  by_contra hnone
  apply hchange
  rw [h.intermediateIsPatch]
  simp only [combineAxisDefectFamily]
  have hnone' : ¬ ∃ d ∈ h.outerDefects, q ∈ d.support := by
    rintro ⟨d, hd, hq⟩
    exact hnone ⟨⟨d, hd⟩, hq⟩
  simp [q, hnone']

private theorem history_outerCombine_eq_defect {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {φ : Cube → Bool} {hφCarrier : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M}
    {hφMonotone : IsMonotoneSurface φ}
    (h : HistoryTwoStep n Θ₁ Θ₂ M φ hφCarrier hφMonotone)
    (α : OuterHistoryDefect h) (c : Cube)
    (hc : (QuotientAddGroup.mk (axisPlanePoint 0 c) :
      AxisSquareTorus n Θ₁ Θ₂ 0) ∈ (α.1).support) :
    combineAxisDefectFamily n Θ₁ Θ₂ 0 φ h.outerDefects h.outerSeparated c =
      (α.1).configuration c := by
  classical
  let q : AxisSquareTorus n Θ₁ Θ₂ 0 := QuotientAddGroup.mk (axisPlanePoint 0 c)
  have hUnique : ∃! d, d ∈ h.outerDefects ∧ q ∈ d.support := by
    refine ⟨α.1, ⟨α.2, hc⟩, ?_⟩
    intro e he
    by_contra hde
    exact (h.outerSeparated α.1 α.2 e he.1 (Ne.symm hde) q hc q he.2) (Or.inl rfl)
  have hchoose : Classical.choose hUnique = α.1 :=
    ((Classical.choose_spec hUnique).2 α.1 ⟨α.2, hc⟩).symm
  unfold combineAxisDefectFamily
  dsimp only
  split_ifs with hq
  · change (Classical.choose hUnique).configuration c = (α.1).configuration c
    rw [hchoose]
  · exact (hq ⟨α.1, α.2, hc⟩).elim

private theorem history_intermediate_eq_reference_of_no_outerOwner
    {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {φ : Cube → Bool}
    {hφCarrier : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M}
    {hφMonotone : IsMonotoneSurface φ}
    (h : HistoryTwoStep n Θ₁ Θ₂ M φ hφCarrier hφMonotone)
    (c : Cube)
    (hc : ∀ α : OuterHistoryDefect h,
      (QuotientAddGroup.mk (axisPlanePoint 0 c) : AxisSquareTorus n Θ₁ Θ₂ 0) ∉
        (α.1).support) :
    h.intermediate c = φ c := by
  classical
  have hnone : ¬ ∃ α : OuterHistoryDefect h,
      (QuotientAddGroup.mk (axisPlanePoint 0 c) : AxisSquareTorus n Θ₁ Θ₂ 0) ∈
        (α.1).support := by
    intro hex
    rcases hex with ⟨α, hα⟩
    exact hc α hα
  have hnone' : ¬ ∃ d ∈ h.outerDefects,
      (QuotientAddGroup.mk (axisPlanePoint 0 c) : AxisSquareTorus n Θ₁ Θ₂ 0) ∈ d.support := by
    rintro ⟨d, hd, hq⟩
    exact hnone ⟨⟨d, hd⟩, hq⟩
  rw [h.intermediateIsPatch]
  unfold combineAxisDefectFamily
  dsimp only
  split_ifs with hq
  · exact (hnone' hq).elim
  · rfl

private theorem history_outerDefect_eq_reference_of_no_outerOwner
    {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {φ : Cube → Bool}
    {hφCarrier : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M}
    {hφMonotone : IsMonotoneSurface φ}
    (h : HistoryTwoStep n Θ₁ Θ₂ M φ hφCarrier hφMonotone)
    (α : OuterHistoryDefect h) (c : Cube)
    (hc : (QuotientAddGroup.mk (axisPlanePoint 0 c) :
      AxisSquareTorus n Θ₁ Θ₂ 0) ∉ (α.1).support) :
    (α.1).configuration c = φ c := by
  let p := axisPlanePoint 0 c
  have hnot : p ∉ axisDefectSupport 0 (α.1).configuration φ := by
    rw [(α.1).supportLiftEq]
    simpa [p, axisSupportLift] using hc
  have hfiber : axisDefectSupport.axisFiber 0
      (α.1).configuration p = axisDefectSupport.axisFiber 0 φ p := by
    by_contra hne
    exact hnot hne
  have heval := congrArg (fun f : ℤ → Bool => f c.1) hfiber
  simpa [p, axisPlanePoint, axisDefectSupport, axisDefectSupport.axisFiber,
    axisDefectSupport.axisFiberBase,
    fiber, setCubeCoord] using heval

private theorem history_cubeDiff_implies_outerSupport {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {φ : Cube → Bool} {hφCarrier : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M}
    {hφMonotone : IsMonotoneSurface φ}
    (h : HistoryTwoStep n Θ₁ Θ₂ M φ hφCarrier hφMonotone)
    (α : OuterHistoryDefect h) (c : Cube)
    (hc : (α.1).configuration c ≠ φ c) :
    (QuotientAddGroup.mk (axisPlanePoint 0 c) : AxisSquareTorus n Θ₁ Θ₂ 0) ∈
      (α.1).support := by
  let p := axisPlanePoint 0 c
  have hdiff : p ∈ axisDefectSupport 0 (α.1).configuration φ := by
    change axisDefectSupport.axisFiber 0 (α.1).configuration p ≠
      axisDefectSupport.axisFiber 0 φ p
    intro heq
    apply hc
    have heval := congrArg (fun f : ℤ → Bool => f c.1) heq
    simpa [p, axisPlanePoint, axisDefectSupport.axisFiber,
      axisDefectSupport.axisFiberBase, fiber, setCubeCoord] using heval
  have hdiff' : p ∈ axisSupportLift 0 (α.1).support := by
    rw [← (α.1).supportLiftEq]
    exact hdiff
  simpa [p, axisSupportLift] using hdiff'

private theorem history_sqStarAdj_symm {x y : Square} (hxy : SqStarAdj x y) :
    SqStarAdj y x := by
  have h₁ : Int.natAbs (y.1 - x.1) = Int.natAbs (x.1 - y.1) := by
    rw [show y.1 - x.1 = -(x.1 - y.1) by omega, Int.natAbs_neg]
  have h₂ : Int.natAbs (y.2 - x.2) = Int.natAbs (x.2 - y.2) := by
    rw [show y.2 - x.2 = -(x.2 - y.2) by omega, Int.natAbs_neg]
  unfold SqStarAdj at hxy ⊢
  exact ⟨hxy.1.symm, by rw [h₁, h₂]; exact hxy.2⟩

private theorem history_sqStarAdj_xStep (x y : ℤ) : SqStarAdj (x, y) (x + 1, y) := by
  constructor
  · intro heq
    have hfirst := congrArg Prod.fst heq
    omega
  ·
    rw [show x - (x + 1) = -1 by omega, show y - y = 0 by omega]
    simp

private theorem history_sqStarAdj_yStep (x y : ℤ) : SqStarAdj (x, y) (x, y + 1) := by
  constructor
  · intro heq
    have hsecond := congrArg Prod.snd heq
    omega
  ·
    rw [show x - x = 0 by omega, show y - (y + 1) = -1 by omega]
    simp

private theorem history_outerEndpoint_related {n Θ₁ Θ₂ : ℕ+}
    (c : Cube) (i : Fin 3) :
    let d := c + TiltedIsing.unitVec i
    let p := axisPlanePoint 0 c
    let r := axisPlanePoint 0 d
    (QuotientAddGroup.mk p : AxisSquareTorus n Θ₁ Θ₂ 0) =
        (QuotientAddGroup.mk r : AxisSquareTorus n Θ₁ Θ₂ 0) ∨
      AxisQuotientSqStarAdj (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) 0
        (QuotientAddGroup.mk p) (QuotientAddGroup.mk r) := by
  fin_cases i
  · left
    simp [axisPlanePoint, TiltedIsing.unitVec]
  · right
    refine ⟨axisPlanePoint 0 c, axisPlanePoint 0 (c + TiltedIsing.unitVec 1), rfl, rfl, ?_⟩
    simpa [axisPlanePoint, TiltedIsing.unitVec] using
      history_sqStarAdj_xStep c.2.1 c.2.2
  · right
    refine ⟨axisPlanePoint 0 c, axisPlanePoint 0 (c + TiltedIsing.unitVec 2), rfl, rfl, ?_⟩
    simpa [axisPlanePoint, TiltedIsing.unitVec] using
      history_sqStarAdj_yStep c.2.1 c.2.2

private theorem history_outerEndpoint_related_symm {n Θ₁ Θ₂ : ℕ+}
    {p r : AxisSquareTorus n Θ₁ Θ₂ 0}
    (hpr : p = r ∨ AxisQuotientSqStarAdj 0 p r) :
    r = p ∨ AxisQuotientSqStarAdj 0 r p := by
  rcases hpr with heq | hadj
  · exact Or.inl heq.symm
  · rcases hadj with ⟨x, y, hx, hy, hxy⟩
    exact Or.inr ⟨y, x, hy, hx, history_sqStarAdj_symm hxy⟩

private theorem history_outerOwners_same {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {φ : Cube → Bool} {hφCarrier : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M}
    {hφMonotone : IsMonotoneSurface φ}
    (h : HistoryTwoStep n Θ₁ Θ₂ M φ hφCarrier hφMonotone)
    {α β : OuterHistoryDefect h} {p r : AxisSquareTorus n Θ₁ Θ₂ 0}
    (hα : p ∈ (α.1).support) (hβ : r ∈ (β.1).support)
    (hpr : p = r ∨ AxisQuotientSqStarAdj 0 p r) : α = β := by
  by_contra hne
  have hne' : α.1 ≠ β.1 := by
    intro heq
    apply hne
    exact Subtype.ext heq
  have hsep := h.outerSeparated α.1 α.2 β.1 β.2 hne' p hα r hβ
  exact (hsep hpr).elim

private theorem history_addedFace_has_unique_outerOwner {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {φ : Cube → Bool} {hφCarrier : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M}
    {hφMonotone : IsMonotoneSurface φ}
    (h : HistoryTwoStep n Θ₁ Θ₂ M φ hφCarrier hφMonotone)
    (q : HistoryFace) (hqnot : q ∉ historyFaces φ)
    {α β : OuterHistoryDefect h}
    (hα : q ∈ historyAddedFaces h α) (hβ : q ∈ historyAddedFaces h β) : α = β := by
  have hfaceα : q ∈ historyFaces (α.1).configuration := hα.1
  have hfaceβ : q ∈ historyFaces (β.1).configuration := hβ.1
  have hside : φ q.base ≠ q.lowerSpin ∨
      φ (q.base + TiltedIsing.unitVec q.axis) ≠ q.upperSpin := by
    by_cases hlower : φ q.base = q.lowerSpin
    · by_cases hupper : φ (q.base + TiltedIsing.unitVec q.axis) = q.upperSpin
      · apply False.elim (hqnot ?_)
        change φ q.base = q.lowerSpin ∧
          φ (q.base + TiltedIsing.unitVec q.axis) = q.upperSpin ∧
          q.lowerSpin ≠ q.upperSpin
        exact ⟨hlower, hupper, hfaceα.2.2⟩
      · exact Or.inr (fun heq => hupper heq)
    · exact Or.inl (fun heq => hlower heq)
  rcases hside with hlower | hupper
  · have hdiffα : (α.1).configuration q.base ≠ φ q.base := by
      rw [hfaceα.1]
      exact hlower.symm
    have hdiffβ : (β.1).configuration q.base ≠ φ q.base := by
      rw [hfaceβ.1]
      exact hlower.symm
    have hsα := history_cubeDiff_implies_outerSupport h α q.base hdiffα
    have hsβ := history_cubeDiff_implies_outerSupport h β q.base hdiffβ
    exact history_outerOwners_same h hsα hsβ (Or.inl rfl)
  · let d := q.base + TiltedIsing.unitVec q.axis
    have hdiffα : (α.1).configuration d ≠ φ d := by
      rw [hfaceα.2.1]
      exact hupper.symm
    have hdiffβ : (β.1).configuration d ≠ φ d := by
      rw [hfaceβ.2.1]
      exact hupper.symm
    have hsα := history_cubeDiff_implies_outerSupport h α d hdiffα
    have hsβ := history_cubeDiff_implies_outerSupport h β d hdiffβ
    exact history_outerOwners_same h hsα hsβ (Or.inl rfl)

/-- Every nonreference face of the intermediate surface is added by an outer defect. -/
theorem history_intermediateFace_has_added_owner {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {φ : Cube → Bool} {hφCarrier : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M}
    {hφMonotone : IsMonotoneSurface φ}
    (h : HistoryTwoStep n Θ₁ Θ₂ M φ hφCarrier hφMonotone)
    (q : IntermediateHistoryFace h) (hqnot : q.1 ∉ historyFaces φ) :
    ∃ α : OuterHistoryDefect h, q.1 ∈ historyAddedFaces h α := by
  let c := q.1.base
  let d := c + TiltedIsing.unitVec q.1.axis
  have hqH := q.2
  have hside : φ c ≠ q.1.lowerSpin ∨ φ d ≠ q.1.upperSpin := by
    by_cases hlower : φ c = q.1.lowerSpin
    · by_cases hupper : φ d = q.1.upperSpin
      · apply False.elim (hqnot ?_)
        change φ c = q.1.lowerSpin ∧ φ d = q.1.upperSpin ∧
          q.1.lowerSpin ≠ q.1.upperSpin
        exact ⟨hlower, hupper, hqH.2.2⟩
      · exact Or.inr (fun heq => hupper heq)
    · exact Or.inl (fun heq => hlower heq)
  have hcMatch (α : OuterHistoryDefect h)
      (hα : (QuotientAddGroup.mk (axisPlanePoint 0 c) :
        AxisSquareTorus n Θ₁ Θ₂ 0) ∈ (α.1).support) :
      h.intermediate c = (α.1).configuration c := by
    calc
      h.intermediate c = combineAxisDefectFamily n Θ₁ Θ₂ 0 φ
          h.outerDefects h.outerSeparated c := congrFun h.intermediateIsPatch c
      _ = (α.1).configuration c := history_outerCombine_eq_defect h α c hα
  have hdMatch_of_support (α : OuterHistoryDefect h)
      (hd : (QuotientAddGroup.mk (axisPlanePoint 0 d) :
        AxisSquareTorus n Θ₁ Θ₂ 0) ∈ (α.1).support) :
      h.intermediate d = (α.1).configuration d := by
    calc
      h.intermediate d = combineAxisDefectFamily n Θ₁ Θ₂ 0 φ
          h.outerDefects h.outerSeparated d := congrFun h.intermediateIsPatch d
      _ = (α.1).configuration d := history_outerCombine_eq_defect h α d hd
  rcases hside with hlower | hupper
  · have hchange : h.intermediate c ≠ φ c := by
      intro heq
      apply hlower
      calc
        φ c = h.intermediate c := heq.symm
        _ = q.1.lowerSpin := hqH.1
    obtain ⟨α, hα⟩ := history_changedCube_has_outerOwner h c hchange
    have hαc := hcMatch α hα
    have hαd : (α.1).configuration d = h.intermediate d := by
      by_cases hchanged : h.intermediate d ≠ φ d
      · obtain ⟨β, hβ⟩ := history_changedCube_has_outerOwner h d hchanged
        have hrel := history_outerEndpoint_related (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) c q.1.axis
        have hsame := history_outerOwners_same h hα hβ hrel
        subst β
        exact (hdMatch_of_support α hβ).symm
      · have hHref : h.intermediate d = φ d := by exact not_ne_iff.mp hchanged
        by_cases hαdSupport : (QuotientAddGroup.mk (axisPlanePoint 0 d) :
            AxisSquareTorus n Θ₁ Θ₂ 0) ∈ (α.1).support
        · exact (hdMatch_of_support α hαdSupport).symm
        · calc
            (α.1).configuration d = φ d :=
              history_outerDefect_eq_reference_of_no_outerOwner h α d hαdSupport
            _ = h.intermediate d := hHref.symm
    have hface : q.1 ∈ historyFaces (α.1).configuration := by
      change (α.1).configuration c = q.1.lowerSpin ∧
        (α.1).configuration d = q.1.upperSpin ∧
        q.1.lowerSpin ≠ q.1.upperSpin
      exact ⟨hαc.symm.trans hqH.1, hαd.trans hqH.2.1, hqH.2.2⟩
    exact ⟨α, ⟨hface, hqnot⟩⟩

  · have hchange : h.intermediate d ≠ φ d := by
      intro heq
      apply hupper
      calc
        φ d = h.intermediate d := heq.symm
        _ = q.1.upperSpin := hqH.2.1
    obtain ⟨α, hα⟩ := history_changedCube_has_outerOwner h d hchange
    have hαd := hdMatch_of_support α hα
    have hαc : (α.1).configuration c = h.intermediate c := by
      by_cases hchanged : h.intermediate c ≠ φ c
      · obtain ⟨β, hβ⟩ := history_changedCube_has_outerOwner h c hchanged
        have hrel := history_outerEndpoint_related (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) c q.1.axis
        have hrel' := history_outerEndpoint_related_symm hrel
        have hsame := history_outerOwners_same h hα hβ hrel'
        subst β
        exact (hcMatch α hβ).symm
      · have hHref : h.intermediate c = φ c := by exact not_ne_iff.mp hchanged
        by_cases hαcSupport : (QuotientAddGroup.mk (axisPlanePoint 0 c) :
            AxisSquareTorus n Θ₁ Θ₂ 0) ∈ (α.1).support
        · exact (hcMatch α hαcSupport).symm
        · calc
            (α.1).configuration c = φ c :=
              history_outerDefect_eq_reference_of_no_outerOwner h α c hαcSupport
            _ = h.intermediate c := hHref.symm
    have hface : q.1 ∈ historyFaces (α.1).configuration := by
      change (α.1).configuration c = q.1.lowerSpin ∧
        (α.1).configuration d = q.1.upperSpin ∧
        q.1.lowerSpin ≠ q.1.upperSpin
      exact ⟨hαc.trans hqH.1, hαd.symm.trans hqH.2.1, hqH.2.2⟩
    exact ⟨α, ⟨hface, hqnot⟩⟩

/-- The added-face owner of a nonreference intermediate face is unique, as required for the
source carrier `C_H(q)` (Definition 3.14 [`def:history-footprint`]). -/
theorem history_intermediateFace_addedOwner_unique {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    {φ : Cube → Bool} {hφCarrier : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M}
    {hφMonotone : IsMonotoneSurface φ}
    (h : HistoryTwoStep n Θ₁ Θ₂ M φ hφCarrier hφMonotone)
    (q : IntermediateHistoryFace h) (hqnot : q.1 ∉ historyFaces φ) :
    ∃! α : OuterHistoryDefect h, q.1 ∈ historyAddedFaces h α := by
  obtain ⟨α, hα⟩ := history_intermediateFace_has_added_owner h q hqnot
  refine ⟨α, hα, ?_⟩
  intro β hβ
  exact history_addedFace_has_unique_outerOwner h q.1 hqnot hβ hα

/-- The carried footprints and overlap components of a source two-step history
(Definition 3.14 [`def:history-footprint`]). -/
structure HistoryFootprintData {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {φ : Cube → Bool}
    {hφCarrier : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M}
    {hφMonotone : IsMonotoneSurface φ}
    (h : HistoryTwoStep n Θ₁ Θ₂ M φ hφCarrier hφMonotone) where
  outerFootprint : OuterHistoryDefect h → Set HistoryFace
  outerFootprintOnReference : ∀ α, outerFootprint α ⊆ historyFaces φ
  removedFaces : OuterHistoryDefect h → Set HistoryFace
  addedFaces : OuterHistoryDefect h → Set HistoryFace
  faceCarrier : IntermediateHistoryFace h → Set HistoryFace
  innerFootprint : InnerHistoryDefect h → Set (IntermediateHistoryFace h)
  carriedFootprint : InnerHistoryDefect h → Set HistoryFace
  assignedFootprint : Sum (OuterHistoryDefect h) (InnerHistoryDefect h) → Set HistoryFace
  overlapAdjacent : Sum (OuterHistoryDefect h) (InnerHistoryDefect h) →
    Sum (OuterHistoryDefect h) (InnerHistoryDefect h) → Prop
  componentFootprint : Sum (OuterHistoryDefect h) (InnerHistoryDefect h) → Set HistoryFace

/-- Define outer reference footprints, removed/added sets, carriers, transported inner
footprints, assigned footprints, overlap components, and component unions. Outer supports use
the T₁ sorting quotient, while inner supports use the distinct x₂ sorting quotient.
For a nonreference intermediate face, the owner among the added-face sets is proved to exist and
be unique (Definition 3.14 [`def:history-footprint`]). -/
noncomputable def historyFootprint {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {φ : Cube → Bool}
    {hφCarrier : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M}
    {hφMonotone : IsMonotoneSurface φ}
    (h : HistoryTwoStep n Θ₁ Θ₂ M φ hφCarrier hφMonotone) : HistoryFootprintData h := by
  classical
  let outerP (α : OuterHistoryDefect h) : Set HistoryFace :=
    historyT1FaceImage (outerReferenceFootprintPlaquettes φ n Θ₁ Θ₂
      (α.1).support)
  let innerP (γ : InnerHistoryDefect h) : Set (IntermediateHistoryFace h) :=
    historyFaceImageIn (innerHmsosFootprintPlaquettes h.intermediate
      (γ.1).support)
  let carrier (q : IntermediateHistoryFace h) : Set HistoryFace :=
    if hqref : q.1 ∈ historyFaces φ then {q.1}
    else outerP (Classical.choose
      (history_intermediateFace_has_added_owner h q hqref))
  let carried (γ : InnerHistoryDefect h) : Set HistoryFace :=
    ⋃ q ∈ innerP γ, carrier q
  let assigned : Sum (OuterHistoryDefect h) (InnerHistoryDefect h) → Set HistoryFace := fun d =>
    match d with
    | Sum.inl α => outerP α
    | Sum.inr γ => carried γ
  let adj (d e : Sum (OuterHistoryDefect h) (InnerHistoryDefect h)) : Prop :=
    (∃ q, q ∈ historyFaces φ ∧ assigned d q ∧ assigned e q) ∨
      (∃ q, q ∈ historyFaces φ ∧ assigned e q ∧ assigned d q)
  let comp (d : Sum (OuterHistoryDefect h) (InnerHistoryDefect h)) : Set HistoryFace :=
    ⋃ e, if Relation.ReflTransGen adj d e then assigned e else ∅
  exact ⟨outerP, (by
      intro α
      exact historyT1FaceImage_subset_reference
        (outerReferenceFootprintPlaquettes φ n Θ₁ Θ₂ (α.1).support)),
    historyRemovedFaces h, historyAddedFaces h,
    carrier, innerP, carried, assigned, adj, comp⟩

/-!
## `def:history-footprint`

```lean
noncomputable def historyFootprint {n Θ₁ Θ₂ : ℕ+} {M: ℕ} {φ : Cube → Bool}
 {hφCarrier: φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M}
 {hφMonotone: IsMonotoneSurface φ}
 (h: HistoryTwoStep n Θ₁ Θ₂ M φ hφCarrier hφMonotone): HistoryFootprintData h
```

* Two-step history and intermediate surface: `h` and `h.intermediate`.
* Outer defect footprints and removed/added faces: `outerFootprint`, `removedFaces`,
 `addedFaces`; outer faces are reference faces by `outerFootprintOnReference`.
* Face carrier `C_H(q)`: `faceCarrier`, with uniqueness of a creating outer defect supplied by
 `history_intermediateFace_addedOwner_unique` when `q` is not a reference face.
* Inner footprint and carried footprint: `innerFootprint`, `carriedFootprint`.
* Defect assignment, overlap adjacency, component footprint: `assignedFootprint`,
 `overlapAdjacent`, and `componentFootprint`.
* Outer supports use the direction-0 quotient and inner supports the distinct direction-1
 quotient, as required.
* The source component-union projections and carrier well-definedness consequences remain
 separate graph nodes; this declaration defines the data only.

```text
'TiltedIsing.Impl.Sos.historyFootprint' depends on axioms:
 [propext, Classical.choice, Quot.sound]
```
-/

end TiltedIsing.Impl.Sos

end
