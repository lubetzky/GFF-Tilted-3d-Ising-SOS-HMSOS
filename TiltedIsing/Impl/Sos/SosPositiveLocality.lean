-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosPositiveGrouping
public import TiltedIsing.Impl.Sos.RestrictedHistoryFactorization

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The singleton family of an axis defect is separated. -/
theorem sosPositiveLocality_singletonSeparated {i : Fin 3}
    {τ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i τ) :
    AxisDefectFamilySeparated ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ)) := by
  intro a ha b hb hab q hq r hr
  have ha' : a = d := Finset.mem_singleton.mp ha
  have hb' : b = d := Finset.mem_singleton.mp hb
  subst a
  subst b
  exact (hab rfl).elim

/-- On a supported fiber, repatching one defect over a new reference keeps exactly the old
configuration. This is the common-lift transport used when the pattern determines the local
reference columns (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_rebase_fiber_on_support {i : Fin 3}
    {τ τ' : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i τ) (c : Cube)
    (hc : (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i) ∈
      d.support) :
    fiber i (rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
      (sosPositiveLocality_singletonSeparated d) τ') c = fiber i d.configuration c := by
  funext z
  let c' := setCubeCoord c i z
  have hplane : axisPlanePoint i c' = axisPlanePoint i c := by
    fin_cases i <;> rfl
  have hc' : axisPlanePoint i c' ∈ axisSupportLift i d.support := by
    change (QuotientAddGroup.mk (axisPlanePoint i c') : AxisSquareTorus n Θ₁ Θ₂ i) ∈ d.support
    simpa [c', hplane] using hc
  exact rebaseAxisDefectPatch_eq_on_support ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
    (sosPositiveLocality_singletonSeparated d) τ' d (by simp) c' hc'

/-- Outside the defect support, repatching one defect uses the new reference on the whole
sorting fiber. -/
theorem sosPositiveLocality_rebase_fiber_off_support {i : Fin 3}
    {τ τ' : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i τ) (c : Cube)
    (hc : (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i) ∉
      d.support) :
    fiber i (rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
      (sosPositiveLocality_singletonSeparated d) τ') c = fiber i τ' c := by
  funext z
  let c' := setCubeCoord c i z
  have hplane : axisPlanePoint i c' = axisPlanePoint i c := by
    fin_cases i <;> rfl
  have hc' : (QuotientAddGroup.mk (axisPlanePoint i c') : AxisSquareTorus n Θ₁ Θ₂ i) ∉
      d.support := by
    simpa [c', hplane] using hc
  have hlift : axisPlanePoint i c' ∉ axisSupportLift i d.support := by
    simpa [axisSupportLift] using hc'
  have hnone : ¬ ∃ e ∈ ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ)),
      axisPlanePoint i c' ∈ axisSupportLift i e.support := by
    rintro ⟨e, he, hes⟩
    have he' : e = d := Finset.mem_singleton.mp he
    subst e
    exact hlift hes
  change (if ∃ e ∈ ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ)),
      axisPlanePoint i c' ∈ axisSupportLift i e.support then
      combineAxisDefectFamily n Θ₁ Θ₂ i τ {d}
        (sosPositiveLocality_singletonSeparated d) c' else τ' c') = τ' c'
  exact if_neg hnone

/-- A locally rebased state agrees pointwise with the old defect on support. -/
theorem sosPositiveLocality_rebase_value_on_support {i : Fin 3}
    {τ τ' : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i τ) (c : Cube)
    (hc : (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i) ∈
      d.support) :
    rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
      (sosPositiveLocality_singletonSeparated d) τ' c = d.configuration c :=
  rebaseAxisDefectPatch_eq_on_support ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
    (sosPositiveLocality_singletonSeparated d) τ' d (by simp) c
    (by simpa [axisSupportLift] using hc)

/-- A locally rebased state uses the new reference at every cube outside the support. -/
theorem sosPositiveLocality_rebase_value_off_support {i : Fin 3}
    {τ τ' : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i τ) (c : Cube)
    (hc : (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i) ∉
      d.support) :
    rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
      (sosPositiveLocality_singletonSeparated d) τ' c = τ' c := by
  have hfiber := sosPositiveLocality_rebase_fiber_off_support
    (τ := τ) (τ' := τ') d c hc
  have hval := congrFun hfiber (cubeCoord c i)
  have hcoord : setCubeCoord c i (cubeCoord c i) = c := by
    fin_cases i <;> rfl
  simpa [fiber, hcoord] using hval

/-- A positive step in either transverse coordinate is star-adjacent after projection to the
direction-zero sorting plane. -/
theorem sosPositiveLocality_axisZeroStep_adj (c : Cube) (j : Fin 3)
    (hj : j = 1 ∨ j = 2) :
    SqStarAdj (axisPlanePoint 0 c) (axisPlanePoint 0 (stepCube c j)) := by
  fin_cases j <;>
    simp_all [SqStarAdj, axisPlanePoint, stepCube, setCubeCoord, cubeCoord, Prod.ext_iff] <;>
    omega

/-- Local agreement on the two-square neighborhood preserves each transverse monotonicity of an
outer defect after repatching it on a new HMSOS reference
(Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_rebase_outerAntitone
    {τ τ' : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ 0 τ)
    (j : Fin 3) (hj : j = 1 ∨ j = 2)
    (hd : AntitoneIn j d.configuration) (hτ' : AntitoneIn j τ')
    (hlocal : ∀ c : Cube,
      axisPlanePoint 0 c ∈ nbhd2 (axisSupportLift 0 d.support) → τ' c = τ c) :
    AntitoneIn j
      (rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 0 τ))
        (sosPositiveLocality_singletonSeparated d) τ') := by
  let F : Finset (AxisTorusDefect n Θ₁ Θ₂ 0 τ) := {d}
  let hF := sosPositiveLocality_singletonSeparated d
  let cfg := rebaseAxisDefectPatch F hF τ'
  intro c
  let q : AxisSquareTorus n Θ₁ Θ₂ 0 := QuotientAddGroup.mk (axisPlanePoint 0 c)
  let r : AxisSquareTorus n Θ₁ Θ₂ 0 :=
    QuotientAddGroup.mk (axisPlanePoint 0 (stepCube c j))
  have hadj := sosPositiveLocality_axisZeroStep_adj c j hj
  have hcfgOn (x : Cube) (hx : (QuotientAddGroup.mk
      (axisPlanePoint 0 x) : AxisSquareTorus n Θ₁ Θ₂ 0) ∈ d.support) :
      cfg x = d.configuration x := by
    exact sosPositiveLocality_rebase_value_on_support d x hx
  have hcfgOff (x : Cube) (hx : (QuotientAddGroup.mk
      (axisPlanePoint 0 x) : AxisSquareTorus n Θ₁ Θ₂ 0) ∉ d.support) :
      cfg x = τ' x := by
    exact sosPositiveLocality_rebase_value_off_support d x hx
  change cfg (stepCube c j) ≤ cfg c
  by_cases hq : q ∈ d.support
  · have hp : axisPlanePoint 0 c ∈ axisSupportLift 0 d.support := by
      simpa [q, axisSupportLift] using hq
    by_cases hr : r ∈ d.support
    · calc
        cfg (stepCube c j) = d.configuration (stepCube c j) := hcfgOn _ hr
        _ ≤ d.configuration c := hd c
        _ = cfg c := (hcfgOn c hq).symm
    · have hneighbor : axisPlanePoint 0 (stepCube c j) ∈
          nbhd2 (axisSupportLift 0 d.support) :=
        carried_mem_nbhd2_of_adjacent hp hadj
      have hτstep := hlocal (stepCube c j) hneighbor
      have hdstep : d.configuration (stepCube c j) = τ (stepCube c j) :=
        axisTorusDefect_eq_off_support d (stepCube c j) (by
          simpa [r, axisSupportLift] using hr)
      calc
        cfg (stepCube c j) = τ' (stepCube c j) := hcfgOff _ hr
        _ = τ (stepCube c j) := hτstep
        _ = d.configuration (stepCube c j) := hdstep.symm
        _ ≤ d.configuration c := hd c
        _ = cfg c := (hcfgOn c hq).symm
  · have hqLift : axisPlanePoint 0 c ∉ axisSupportLift 0 d.support := by
      simpa [q, axisSupportLift] using hq
    by_cases hr : r ∈ d.support
    · have hrLift : axisPlanePoint 0 (stepCube c j) ∈ axisSupportLift 0 d.support := by
        simpa [r, axisSupportLift] using hr
      have hneighbor : axisPlanePoint 0 c ∈
          nbhd2 (axisSupportLift 0 d.support) :=
        carried_mem_nbhd2_of_adjacent hrLift (sqStarGraph.adj_symm hadj)
      have hτc := hlocal c hneighbor
      have hdc : d.configuration c = τ c :=
        axisTorusDefect_eq_off_support d c hqLift
      calc
        cfg (stepCube c j) = d.configuration (stepCube c j) := hcfgOn _ hr
        _ ≤ d.configuration c := hd c
        _ = τ c := hdc
        _ = τ' c := hτc.symm
        _ = cfg c := (hcfgOff c hq).symm
    · calc
        cfg (stepCube c j) = τ' (stepCube c j) := hcfgOff _ hr
        _ ≤ τ' c := hτ' c
        _ = cfg c := (hcfgOff c hq).symm

/-- A rebased admissible outer state retains the graph condition because it remains periodic and
antitone in the vertical direction; its height monotonicity follows from antitonicity in x₂. -/
theorem sosPositiveLocality_rebase_outerHmsos
    {τ : PeriodicTorusSurface n Θ₁ Θ₂}
    (τ' : PeriodicTorusSurface n Θ₁ Θ₂) (hτ' : IsMonotoneSurface τ'.1)
    (d : AxisTorusDefect n Θ₁ Θ₂ 0 τ.1) (hd : IsHMSOSSurface d.configuration)
    (hlocal : ∀ c : Cube,
      axisPlanePoint 0 c ∈ nbhd2 (axisSupportLift 0 d.support) → τ'.1 c = τ.1 c) :
    IsHMSOSSurface
      (rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 0 τ.1))
        (sosPositiveLocality_singletonSeparated d) τ'.1) := by
  let cfg := rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 0 τ.1))
    (sosPositiveLocality_singletonSeparated d) τ'.1
  have hperiodic := rebaseAxisDefectPatch_periodic
    ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 0 τ.1))
    (sosPositiveLocality_singletonSeparated d) τ'
  have hends : HasFiberEnds 2 cfg :=
    hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ hperiodic.choose cfg hperiodic.choose_spec 2
  have hanti1 : AntitoneIn 1 cfg := by
    exact sosPositiveLocality_rebase_outerAntitone d 1 (Or.inl rfl)
      (carriedHmsos_antitoneIn1 d.configuration hd) hτ'.2.1 hlocal
  have hanti2 : AntitoneIn 2 cfg := by
    exact sosPositiveLocality_rebase_outerAntitone d 2 (Or.inr rfl)
      (carriedHmsos_antitoneIn2 d.configuration hd) hτ'.2.2 hlocal
  have hgraph : IsGraphConfiguration cfg := by
    intro x z
    let ω := fiber 2 cfg (x.1, x.2, 0)
    have hω : HasEnds ω := hends (x.1, x.2, 0)
    have hωanti : Antitone ω := antitone_int_of_succ_le (f := ω) (by
      intro k
      have hk := hanti2 (x.1, x.2, k)
      simpa [ω, AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hk)
    have heq := sorted_unique ω hω ω hω hωanti rfl
    have hcol : charge ω = TiltedIsing.columnHeight cfg x := by
      simpa [ω] using charge_column_eq_columnHeight cfg x
    simpa [ω, fiber, setCubeCoord, sorted, hcol] using congrFun heq z
  exact ⟨hgraph, columnHeight_antitone_x2 cfg hends hanti1⟩

/-- Repatching a single defect whose reference agrees on every supported column preserves its
Tetris image. The new exterior may differ arbitrarily off the support
(Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_rebase_tetrisImage {i : Fin 3}
    {τ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i τ)
    (τ' : PeriodicTorusSurface n Θ₁ Θ₂)
    (hfix : tetris i τ'.1 = τ'.1)
    (hloc : ∀ c : Cube,
      (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i) ∈ d.support →
        τ c = τ'.1 c) :
    tetris i (rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
      (sosPositiveLocality_singletonSeparated d) τ'.1) = τ'.1 := by
  let F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ) := {d}
  let hF := sosPositiveLocality_singletonSeparated d
  let cfg := rebaseAxisDefectPatch F hF τ'.1
  have hperiodic := rebaseAxisDefectPatch_periodic F hF τ'
  have hcfgEnds : HasFiberEnds i cfg :=
    hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ hperiodic.choose cfg hperiodic.choose_spec i
  have hdEnds : HasFiberEnds i d.configuration :=
    hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ d.periodicBubbleFree.choose d.configuration
      d.periodicBubbleFree.choose_spec.1 i
  have hτEnds : HasFiberEnds i τ'.1 :=
    hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ τ'.property.choose τ'.1
      τ'.property.choose_spec i
  funext c
  let q : AxisSquareTorus n Θ₁ Θ₂ i := QuotientAddGroup.mk (axisPlanePoint i c)
  by_cases hq : q ∈ d.support
  · calc
      tetris i cfg c = tetris i d.configuration c := by
        rw [tetris_apply i cfg hcfgEnds c, tetris_apply i d.configuration hdEnds c,
          sosPositiveLocality_rebase_fiber_on_support d c hq]
      _ = τ c := congrFun d.tetrisImage c
      _ = τ'.1 c := hloc c hq
  · calc
      tetris i cfg c = tetris i τ'.1 c := by
        rw [tetris_apply i cfg hcfgEnds c, tetris_apply i τ'.1 hτEnds c,
          sosPositiveLocality_rebase_fiber_off_support d c hq]
      _ = τ'.1 c := congrFun hfix c

/-- Repatching a single defect whose reference agrees on the supported fibers preserves its
quotient support exactly. This proves both the local-configuration and support clauses of the
defect transport; admissibility remains the per-defect monotonicity obligation
(Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_rebase_support {i : Fin 3}
    {τ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i τ)
    (τ' : Cube → Bool)
    (hloc : ∀ c : Cube,
      (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i) ∈ d.support →
        τ c = τ' c) :
    axisDefectSupport i
        (rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
          (sosPositiveLocality_singletonSeparated d) τ') τ' =
      axisSupportLift i d.support := by
  ext x
  change fiber i
      (rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
        (sosPositiveLocality_singletonSeparated d) τ')
      (axisDefectSupport.axisFiberBase i x) ≠
    fiber i τ' (axisDefectSupport.axisFiberBase i x) ↔
      x ∈ axisSupportLift i d.support
  let c := axisDefectSupport.axisFiberBase i x
  have hplane : axisPlanePoint i c = x := by
    fin_cases i <;> rfl
  have hlocFiber : (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ i) ∈ d.support →
      fiber i τ' c = fiber i τ c := by
    intro hx
    funext z
    have hz : τ' (setCubeCoord c i z) = τ (setCubeCoord c i z) := by
      apply (hloc (setCubeCoord c i z) ?_).symm
      have hplaneZ : axisPlanePoint i (setCubeCoord c i z) = x := by
        calc
          axisPlanePoint i (setCubeCoord c i z) = axisPlanePoint i c := by
            fin_cases i <;> rfl
          _ = x := hplane
      simpa [hplaneZ] using hx
    exact hz
  have hcfgFiber : (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ i) ∈ d.support →
      fiber i (rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
        (sosPositiveLocality_singletonSeparated d) τ') c = fiber i d.configuration c := by
    intro hx
    exact sosPositiveLocality_rebase_fiber_on_support d c (by simpa [hplane] using hx)
  by_cases hx : (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ i) ∈ d.support
  · rw [hcfgFiber hx, hlocFiber hx]
    rw [← d.supportLiftEq]
    rfl
  · have hcfgFiber' : fiber i
        (rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
          (sosPositiveLocality_singletonSeparated d) τ') c = fiber i τ' c := by
      exact sosPositiveLocality_rebase_fiber_off_support d c (by simpa [hplane] using hx)
    rw [hcfgFiber']
    simp [axisSupportLift, c, hx]

/-- Package a locally rebased outer state as a quotient defect. The source-pattern argument
supplies agreement on the support neighborhood; the Tetris image and quotient support are
preserved by the preceding transport lemmas (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
noncomputable def sosPositiveLocality_rebaseOuterDefect
    {τ : PeriodicTorusSurface n Θ₁ Θ₂}
    (τ' : PeriodicTorusSurface n Θ₁ Θ₂) (hτ' : IsMonotoneSurface τ'.1)
    (d : AxisTorusDefect n Θ₁ Θ₂ 0 τ.1) (hd : IsHMSOSSurface d.configuration)
    (hlocal : ∀ c : Cube,
      axisPlanePoint 0 c ∈ nbhd2 (axisSupportLift 0 d.support) → τ'.1 c = τ.1 c) :
    AxisTorusDefect n Θ₁ Θ₂ 0 τ'.1 := by
  let cfg := rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 0 τ.1))
    (sosPositiveLocality_singletonSeparated d) τ'.1
  let hperiodic := rebaseAxisDefectPatch_periodic
    ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 0 τ.1))
    (sosPositiveLocality_singletonSeparated d) τ'
  have hanti2 : AntitoneIn 2 cfg := by
    exact sosPositiveLocality_rebase_outerAntitone d 2 (Or.inr rfl)
      (carriedHmsos_antitoneIn2 d.configuration hd) hτ'.2.2 hlocal
  have hfix : tetris 0 τ'.1 = τ'.1 :=
    tetris_eq_self_of_antitone 0 τ'.1
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ τ'.property.choose τ'.1
        τ'.property.choose_spec 0) hτ'.1
  have hlocalSupport : ∀ c : Cube,
      (QuotientAddGroup.mk (axisPlanePoint 0 c) : AxisSquareTorus n Θ₁ Θ₂ 0) ∈ d.support →
        τ.1 c = τ'.1 c := by
    intro c hc
    have hmem : axisPlanePoint 0 c ∈ axisSupportLift 0 d.support := by
      simpa [axisSupportLift] using hc
    have hnbhd := Interface.mem_nbhd2_of_sqStarDist_le
      (a := axisPlanePoint 0 c) (x := axisPlanePoint 0 c) hmem (by
        simp [sqStarDist_eq_supDist])
    exact (hlocal c hnbhd).symm
  refine ⟨cfg, d.support, ?_, ?_, ?_, d.connected⟩
  · exact ⟨hperiodic.choose, hperiodic.choose_spec,
      sosAntitoneIn2_isBubbleFree hperiodic.choose cfg hanti2⟩
  · simpa [cfg] using sosPositiveLocality_rebase_tetrisImage d τ' hfix hlocalSupport
  · simpa [cfg] using sosPositiveLocality_rebase_support d τ'.1 hlocalSupport

/-- Package a locally rebased state as a quotient defect. The source-pattern argument supplies
the local reference agreement and the isolated admissibility test; the support, Tetris image,
and connectedness data are then preserved by the preceding lemmas
(Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
noncomputable def sosPositiveLocality_rebaseDefect {i : Fin 3}
    {τ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i τ)
    (τ' : PeriodicTorusSurface n Θ₁ Θ₂)
    (hfix : tetris i τ'.1 = τ'.1)
    (hloc : ∀ c : Cube,
      (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i) ∈ d.support →
        τ c = τ'.1 c)
    (hadm : ∃ M : ℕ,
      (rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
        (sosPositiveLocality_singletonSeparated d) τ'.1) ∈
          TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
        TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M
          (rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
            (sosPositiveLocality_singletonSeparated d) τ'.1)) :
    AxisTorusDefect n Θ₁ Θ₂ i τ'.1 := by
  let cfg := rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
    (sosPositiveLocality_singletonSeparated d) τ'.1
  refine ⟨cfg, d.support, ?_, ?_, ?_, d.connected⟩
  · simpa [cfg] using hadm
  · simpa [cfg] using sosPositiveLocality_rebase_tetrisImage d τ' hfix hloc
  · simpa [cfg] using sosPositiveLocality_rebase_support d τ'.1 hloc

/-- A rebased isolated defect has the same frozen Ising excess when the reference agrees on every
bond incident to its support. This is the energy clause needed to preserve the one-component
Boltzmann weight (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_rebase_energy {i : Fin 3}
    {τ : PeriodicTorusSurface n Θ₁ Θ₂} (d : AxisTorusDefect n Θ₁ Θ₂ i τ.1)
    (τ' : PeriodicTorusSurface n Θ₁ Θ₂)
    (href : ∀ b : Bond,
      (axisPlanePoint i b.1 ∈ axisSupportLift i d.support ∨
        axisPlanePoint i (b.1 + TiltedIsing.unitVec b.2) ∈ axisSupportLift i d.support) →
      τ'.1 b.1 = τ.1 b.1 ∧
        τ'.1 (b.1 + TiltedIsing.unitVec b.2) = τ.1 (b.1 + TiltedIsing.unitVec b.2)) :
    (TiltedIsing.isingEnergy n
      (rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ.1))
        (sosPositiveLocality_singletonSeparated d) τ'.1) : ℤ) -
        TiltedIsing.isingEnergy n τ'.1 =
      (TiltedIsing.isingEnergy n d.configuration : ℤ) - TiltedIsing.isingEnergy n τ.1 := by
  have henergy := rebaseAxisDefectPatch_energy_of_reference_eq τ τ'
    ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ.1))
    (sosPositiveLocality_singletonSeparated d)
    (by
      intro e he b hb
      have he' : e = d := Finset.mem_singleton.mp he
      subst e
      exact href b hb)
  simpa using henergy

/-- Repatching a defect to a locally agreeing reference and then back recovers its original
configuration. This is the inverse law for the support-preserving defect transport
(Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_rebase_roundtrip {i : Fin 3}
    {τ : PeriodicTorusSurface n Θ₁ Θ₂} (d : AxisTorusDefect n Θ₁ Θ₂ i τ.1)
    (τ' : PeriodicTorusSurface n Θ₁ Θ₂)
    (hfix : tetris i τ'.1 = τ'.1)
    (hloc : ∀ c : Cube,
      (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i) ∈ d.support →
        τ.1 c = τ'.1 c)
    (hadm : ∃ M : ℕ,
      (rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ.1))
        (sosPositiveLocality_singletonSeparated d) τ'.1) ∈
          TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
        TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M
          (rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ.1))
            (sosPositiveLocality_singletonSeparated d) τ'.1)) :
    rebaseAxisDefectPatch
      ({sosPositiveLocality_rebaseDefect d τ' hfix hloc hadm} :
        Finset (AxisTorusDefect n Θ₁ Θ₂ i τ'.1))
      (sosPositiveLocality_singletonSeparated
        (sosPositiveLocality_rebaseDefect d τ' hfix hloc hadm)) τ.1 = d.configuration := by
  let e := sosPositiveLocality_rebaseDefect d τ' hfix hloc hadm
  have hsep := sosPositiveLocality_singletonSeparated e
  funext c
  let q : AxisSquareTorus n Θ₁ Θ₂ i := QuotientAddGroup.mk (axisPlanePoint i c)
  by_cases hq : q ∈ d.support
  · have hq' : axisPlanePoint i c ∈ axisSupportLift i e.support := by
      simpa [e, sosPositiveLocality_rebaseDefect, axisSupportLift] using hq
    calc
      rebaseAxisDefectPatch ({e} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ'.1)) hsep τ.1 c =
          e.configuration c :=
        rebaseAxisDefectPatch_eq_on_support {e} hsep τ.1 e (by simp) c hq'
      _ = d.configuration c := by
        change rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ.1))
          (sosPositiveLocality_singletonSeparated d) τ'.1 c = d.configuration c
        exact rebaseAxisDefectPatch_eq_on_support {d}
          (sosPositiveLocality_singletonSeparated d) τ'.1 d (by simp) c
          (by simpa [axisSupportLift] using hq)
  · have hq' : (QuotientAddGroup.mk (axisPlanePoint i c) :
        AxisSquareTorus n Θ₁ Θ₂ i) ∉ e.support := by
      simpa [e, sosPositiveLocality_rebaseDefect] using hq
    have hback : rebaseAxisDefectPatch ({e} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ'.1))
        hsep τ.1 c = τ.1 c := by
      have hfiber := sosPositiveLocality_rebase_fiber_off_support
        (τ := τ'.1) (τ' := τ.1) e c hq'
      have hval := congrFun hfiber (cubeCoord c i)
      have hcoord : setCubeCoord c i (cubeCoord c i) = c := by
        fin_cases i <;> rfl
      simpa [fiber, hcoord] using hval
    have hsource : d.configuration c = τ.1 c :=
      axisTorusDefect_eq_off_support d c (by simpa [axisSupportLift] using hq)
    exact hback.trans hsource.symm

/-- A nonempty two-step history consisting of one connected component of the defect-overlap graph
(Proposition 3.19 [`prop:sos-positive-expansion`]). The component field covers every defect, so the carrier
contains exactly the source's one-component histories. -/
structure SosSingleComponentHistory (n Θ₁ Θ₂ : ℕ+)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) where
  history : twoStepHistory n Θ₁ Θ₂ φ hφ
  component : (historyOverlapGraph history).ConnectedComponent
  allDefectsInComponent : ∀ d : HistoryDefect history, d ∈ component.supp

/-- The carried reference footprint of a one-component history, as the union of the assigned
outer and inner defect footprints on the common oriented lift (Definition 3.14 [`def:history-footprint`]; Proposition 3.19 [`prop:sos-positive-expansion`]). -/
def sosSingleComponentFootprint {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ) : Set OrientedReferenceFace :=
  Interface.historyFootprint X.history X.component

/-- A common reference-dot patch fixes the complete sorting columns in its footprint window.
The dot in each column records the graph height; the graph property then determines every spin
on that column (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_referenceEq_of_commonFacePatch
    {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1)
    (N : Set Square) (P : Set OrientedReferenceFace)
    (hpatch : axisReferenceFootprint 0 φ.1 N ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    ∀ c : Cube, axisPlanePoint 0 c ∈ N → φ.1 c = ψ.1 c := by
  let a : Square → ℤ := fun v => charge (axisDefectSupport.axisFiber 0 φ.1 v)
  let b : Square → ℤ := fun v => charge (axisDefectSupport.axisFiber 0 ψ.1 v)
  have hendsφ : HasFiberEnds 0 φ.1 :=
    hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ φ.property.choose φ.1
      φ.property.choose_spec 0
  have hendsψ : HasFiberEnds 0 ψ.1 :=
    hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ ψ.property.choose ψ.1
      ψ.property.choose_spec 0
  have hgraphφ : AxisHeightGraph 0 φ.1 a := by
    simpa [a] using axisHeightGraph_of_antitone 0 φ.1 hφ.1 hendsφ
  have hgraphψ : AxisHeightGraph 0 ψ.1 b := by
    simpa [b] using axisHeightGraph_of_antitone 0 ψ.1 hψ.1 hendsψ
  intro c hc
  let v := axisPlanePoint 0 c
  have hdotφ : axisColumnDot 0 v (a v) ∈ axisReferenceFootprint 0 φ.1 N :=
    axisColumnDot_mem 0 φ.1 a hgraphφ N v hc
  have hdotψ : axisColumnDot 0 v (a v) ∈ orientedReferenceFaces ψ.1 :=
    hψP (hpatch hdotφ)
  have hheight : a v = b v :=
    (axisColumnDot_mem_iff 0 ψ.1 b hgraphψ v (a v)).mp hdotψ
  have hcoord : axisColumnCube 0 v (cubeCoord c 0) = c := by
    simp [v, axisColumnCube, axisDefectSupport.axisFiberBase, axisPlanePoint,
      cubeCoord, setCubeCoord]
  calc
    φ.1 c = φ.1 (axisColumnCube 0 v (cubeCoord c 0)) := by rw [hcoord]
    _ = decide (cubeCoord c 0 < a v) := hgraphφ v (cubeCoord c 0)
    _ = decide (cubeCoord c 0 < b v) := by rw [hheight]
    _ = ψ.1 (axisColumnCube 0 v (cubeCoord c 0)) :=
      (hgraphψ v (cubeCoord c 0)).symm
    _ = ψ.1 c := by rw [hcoord]

/-- Every outer defect in a one-component history sees the same local reference columns as a
second tiling that contains the component pattern. The outer footprint is one of the assigned
faces in the component footprint (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_outerReferenceEq_of_componentPattern
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (a : HistoryOuterDefect X.history) :
    ∀ c : Cube,
      axisPlanePoint 0 c ∈ nbhd2 (axisSupportLift 0 a.val.support) →
        φ.1 c = ψ.1 c := by
  have ha : Sum.inl a ∈ X.component.supp := X.allDefectsInComponent (Sum.inl a)
  have hcomponent :
      (historyOverlapGraph X.history).connectedComponentMk (Sum.inl a) = X.component :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff X.component (Sum.inl a)).mp ha
  have hassigned :=
    Interface.historyAssignedFootprint_subset_component X.history (Sum.inl a)
  have hassigned' :
      historyAssignedFootprint X.history (Sum.inl a) ⊆
        Interface.historyFootprint X.history X.component := by
    simpa [hcomponent] using hassigned
  have hpatch' : axisReferenceFootprint 0 φ.1
      (nbhd2 (axisSupportLift 0 a.val.support)) ⊆
        sosSingleComponentFootprint X := by
    simpa [historyOuterFootprint, historyAssignedFootprint,
      sosSingleComponentFootprint] using hassigned'
  have hpatch : axisReferenceFootprint 0 φ.1
      (nbhd2 (axisSupportLift 0 a.val.support)) ⊆ P := by
    rw [← hfoot]
    exact hpatch'
  exact sosPositiveLocality_referenceEq_of_commonFacePatch φ ψ hφ hψ _ P hpatch hψP

/-- Transport each outer defect of a one-component history to a second monotone reference
containing its footprint pattern. The map keeps the quotient support and rebuilds the state by
patching its local configuration onto the new reference (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
noncomputable def sosPositiveLocality_outerDefectTransport
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    HistoryOuterDefect X.history → AxisTorusDefect n Θ₁ Θ₂ 0 ψ.1 := by
  intro a
  exact sosPositiveLocality_rebaseOuterDefect ψ hψ a.val
    ((twoStepHistory_perDefectAdmissible X.history).1 a.val a.property)
    (fun c hc =>
      (sosPositiveLocality_outerReferenceEq_of_componentPattern
        (hφ := hφ) (hψ := hψ) X P hfoot hψP a c hc).symm)

/-- The outer defect transport retains supports exactly. -/
@[simp] theorem sosPositiveLocality_outerDefectTransport_support
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (a : HistoryOuterDefect X.history) :
    (sosPositiveLocality_outerDefectTransport (hφ := hφ) (hψ := hψ)
      X P hfoot hψP a).support = a.val.support := by
  simp [sosPositiveLocality_outerDefectTransport,
    sosPositiveLocality_rebaseOuterDefect]

/-- The outer defect transport is injective: unchanged nonempty supports identify the original
member of the separated family (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_outerDefectTransport_injective
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    Function.Injective (sosPositiveLocality_outerDefectTransport
      (hφ := hφ) (hψ := hψ) X P hfoot hψP) := by
  intro a b hab
  apply Subtype.ext
  by_contra hne
  have hs : a.val.support = b.val.support := by
    have h := congrArg
      (fun e : AxisTorusDefect n Θ₁ Θ₂ 0 ψ.1 => e.support) hab
    rw [sosPositiveLocality_outerDefectTransport_support (hφ := hφ) (hψ := hψ)
      X P hfoot hψP a,
      sosPositiveLocality_outerDefectTransport_support (hφ := hφ) (hψ := hψ)
        X P hfoot hψP b] at h
    exact h
  obtain ⟨q, hq⟩ := X.history.outerSupportsNonempty a.val a.property
  have hq' : q ∈ b.val.support := by rw [← hs]; exact hq
  exact X.history.outerSeparated a.val a.property b.val b.property
    hne q hq q hq' (Or.inl rfl)

/-- The isolated excess of each transported outer defect agrees with its original value. A bond
touching the support has both endpoints in the radius-two window, where the common pattern fixes
the reference columns (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_outerDefectTransport_excess
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (a : HistoryOuterDefect X.history) :
    axisTorusDefectExcess
        (sosPositiveLocality_outerDefectTransport (hφ := hφ) (hψ := hψ)
          X P hfoot hψP a) =
      axisTorusDefectExcess a.val := by
  have hlocal := sosPositiveLocality_outerReferenceEq_of_componentPattern
    (hφ := hφ) (hψ := hψ) X P hfoot hψP a
  have href : ∀ b : Bond,
      (axisPlanePoint 0 b.1 ∈ axisSupportLift 0 a.val.support ∨
        axisPlanePoint 0 (b.1 + TiltedIsing.unitVec b.2) ∈
          axisSupportLift 0 a.val.support) →
      ψ.1 b.1 = φ.1 b.1 ∧
        ψ.1 (b.1 + TiltedIsing.unitVec b.2) =
          φ.1 (b.1 + TiltedIsing.unitVec b.2) := by
    intro b hb
    let D := axisSupportLift 0 a.val.support
    let x := axisPlanePoint 0 b.1
    let y := axisPlanePoint 0 (b.1 + TiltedIsing.unitVec b.2)
    have hxy := Interface.axisBondColumns_related 0 b
    have hselfN {p : Square} (hp : p ∈ D) : p ∈ nbhd2 D := by
      exact Interface.mem_nbhd2_of_sqStarDist_le
        (a := p) (x := p) hp (by simp [sqStarDist_eq_supDist])
    have hxN : x ∈ nbhd2 D := by
      rcases hb with hx | hy
      · exact hselfN (by simpa [x] using hx)
      · rcases hxy with hxy | hxy
        · have hyD : y ∈ D := by simpa [D, y] using hy
          have hxD : axisPlanePoint 0 b.1 ∈ D := by
            rw [hxy]
            simpa [y] using hyD
          have hxD' : x ∈ D := by simpa [x] using hxD
          exact hselfN hxD'
        · simpa [x, y] using carried_mem_nbhd2_of_adjacent hy
            (sqStarGraph.adj_symm hxy)
    have hyN : y ∈ nbhd2 D := by
      rcases hb with hx | hy
      · rcases hxy with hxy | hxy
        · have hxD : x ∈ D := by simpa [D, x] using hx
          have hyD : axisPlanePoint 0 (b.1 + TiltedIsing.unitVec b.2) ∈ D := by
            rw [← hxy]
            simpa [x] using hxD
          have hyD' : y ∈ D := by simpa [y] using hyD
          exact hselfN hyD'
        · simpa [x, y] using carried_mem_nbhd2_of_adjacent hx hxy
      · exact hselfN (by simpa [y] using hy)
    have heq₀ := hlocal b.1 (by simpa [D, x] using hxN)
    have heq₁ := hlocal (b.1 + TiltedIsing.unitVec b.2) (by simpa [D, y] using hyN)
    exact ⟨heq₀.symm, heq₁.symm⟩
  have henergy := sosPositiveLocality_rebase_energy a.val ψ href
  have henergyR :
      (TiltedIsing.isingEnergy n
        (rebaseAxisDefectPatch ({a.val} : Finset (AxisTorusDefect n Θ₁ Θ₂ 0 φ.1))
          (sosPositiveLocality_singletonSeparated a.val) ψ.1) : ℝ) -
          TiltedIsing.isingEnergy n ψ.1 =
        (TiltedIsing.isingEnergy n a.val.configuration : ℝ) -
          TiltedIsing.isingEnergy n φ.1 := by
    exact_mod_cast henergy
  have hcast :
      (axisTorusDefectExcess
        (sosPositiveLocality_outerDefectTransport (hφ := hφ) (hψ := hψ)
          X P hfoot hψP a) : ℝ) = (axisTorusDefectExcess a.val : ℝ) := by
    rw [axisTorusDefectExcess_eq,
      axisTorusDefectExcess_eq a.val]
    simpa [sosPositiveLocality_outerDefectTransport,
      sosPositiveLocality_rebaseOuterDefect] using henergyR
  exact_mod_cast hcast

/-- The finite transported outer family consists of the re-based versions of precisely the
outer defects in the selected component history (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
noncomputable def sosPositiveLocality_outerDefectFamily
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    Finset (AxisTorusDefect n Θ₁ Θ₂ 0 ψ.1) :=
  Finset.univ.image (sosPositiveLocality_outerDefectTransport
    (hφ := hφ) (hψ := hψ) X P hfoot hψP)

/-- The transported outer family is separated because each re-base keeps its quotient support
and the original family was separated. -/
theorem sosPositiveLocality_outerDefectFamily_separated
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    AxisDefectFamilySeparated
      (sosPositiveLocality_outerDefectFamily (hφ := hφ) (hψ := hψ)
        X P hfoot hψP) := by
  intro d hd e he hne q hq r hr htouch
  rcases Finset.mem_image.mp hd with ⟨a, -, rfl⟩
  rcases Finset.mem_image.mp he with ⟨b, -, rfl⟩
  have hab : a ≠ b := by
    intro hab
    subst b
    exact hne rfl
  have hq' : q ∈ a.val.support := by
    simpa using hq
  have hr' : r ∈ b.val.support := by
    simpa using hr
  have hab' : a.val ≠ b.val := by
    intro he
    apply hab
    exact Subtype.ext he
  exact X.history.outerSeparated a.val a.property b.val b.property hab' q hq' r hr' htouch

/-- Every member of the transported outer family still has nonempty support. -/
theorem sosPositiveLocality_outerDefectFamily_supportsNonempty
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    ∀ d ∈ sosPositiveLocality_outerDefectFamily (hφ := hφ) (hψ := hψ)
        X P hfoot hψP, d.support.Nonempty := by
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨a, -, rfl⟩
  exact X.history.outerSupportsNonempty a.val a.property

/-- Patch the transported outer defects over the new reference; this is the candidate intermediate
surface for the component-history correspondence (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
noncomputable def sosPositiveLocality_outerIntermediate
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) : Cube → Bool :=
  combineAxisDefectFamily n Θ₁ Θ₂ 0 ψ.1
    (sosPositiveLocality_outerDefectFamily (hφ := hφ) (hψ := hψ)
      X P hfoot hψP)
    (sosPositiveLocality_outerDefectFamily_separated (hφ := hφ) (hψ := hψ)
      X P hfoot hψP)

/-- The re-based outer patch is periodic because it is the canonical patch of a finite periodic
defect family. -/
theorem sosPositiveLocality_outerIntermediate_periodic
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    ∃ M : ℕ, sosPositiveLocality_outerIntermediate (hφ := hφ) (hψ := hψ)
      X P hfoot hψP ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  let F := sosPositiveLocality_outerDefectFamily (hφ := hφ) (hψ := hψ)
    X P hfoot hψP
  let hF := sosPositiveLocality_outerDefectFamily_separated
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  have hp := rebaseAxisDefectPatch_periodic F hF ψ
  have hpatch : rebaseAxisDefectPatch F hF ψ.1 =
      sosPositiveLocality_outerIntermediate (hφ := hφ) (hψ := hψ)
        X P hfoot hψP := by
    funext c
    exact rebaseAxisDefectPatch_eq_of_reference_eq F hF ψ.1 c rfl
  rw [← hpatch]
  exact hp

/-- The transported outer patch still maps to the new monotone reference under `tetris 0`. -/
theorem sosPositiveLocality_outerIntermediate_tetrisImage
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    tetris 0 (sosPositiveLocality_outerIntermediate (hφ := hφ) (hψ := hψ)
      X P hfoot hψP) = ψ.1 := by
  apply combineAxisDefectFamily_tetrisImage 0 ψ
    (sosPositiveLocality_outerDefectFamily (hφ := hφ) (hψ := hψ)
      X P hfoot hψP)
    (sosPositiveLocality_outerDefectFamily_separated (hφ := hφ) (hψ := hψ)
      X P hfoot hψP)
  · exact tetris_eq_self_of_antitone 0 ψ.1
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ ψ.property.choose ψ.1
        ψ.property.choose_spec 0) hψ.1
  · intro d hd
    rcases Finset.mem_image.mp hd with ⟨a, -, rfl⟩
    exact (sosPositiveLocality_outerDefectTransport
      (hφ := hφ) (hψ := hψ) X P hfoot hψP a).tetrisImage

/-- The candidate intermediate assembled from all re-based outer defects is HMSOS. The local
monotonicity tests transport defectwise, and separation passes them to the patch. -/
theorem sosPositiveLocality_outerIntermediate_hmsos
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    IsHMSOSSurface (sosPositiveLocality_outerIntermediate (hφ := hφ) (hψ := hψ)
      X P hfoot hψP) := by
  let F := sosPositiveLocality_outerDefectFamily (hφ := hφ) (hψ := hψ)
    X P hfoot hψP
  let hF := sosPositiveLocality_outerDefectFamily_separated
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  let H := sosPositiveLocality_outerIntermediate (hφ := hφ) (hψ := hψ)
    X P hfoot hψP
  have hperiodic := sosPositiveLocality_outerIntermediate_periodic
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  have hanti₁ : AntitoneIn 1 H :=
    sosCombineAxisDefectFamily_antitone_of_local (i := 0) (j := 1) (by decide)
      ψ F hF H rfl hψ.2.1 (by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨a, -, rfl⟩
        exact carriedHmsos_antitoneIn1
          (sosPositiveLocality_outerDefectTransport
            (hφ := hφ) (hψ := hψ) X P hfoot hψP a).configuration
          (sosPositiveLocality_rebase_outerHmsos ψ hψ a.val
            ((twoStepHistory_perDefectAdmissible X.history).1 a.val a.property)
            (fun c hc => (sosPositiveLocality_outerReferenceEq_of_componentPattern
              (hφ := hφ) (hψ := hψ) X P hfoot hψP a c hc).symm)))
  have hanti₂ : AntitoneIn 2 H :=
    sosCombineAxisDefectFamily_antitone_of_local (i := 0) (j := 2) (by decide)
      ψ F hF H rfl hψ.2.2 (by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨a, -, rfl⟩
        exact carriedHmsos_antitoneIn2
          (sosPositiveLocality_outerDefectTransport
            (hφ := hφ) (hψ := hψ) X P hfoot hψP a).configuration
          (sosPositiveLocality_rebase_outerHmsos ψ hψ a.val
            ((twoStepHistory_perDefectAdmissible X.history).1 a.val a.property)
            (fun c hc => (sosPositiveLocality_outerReferenceEq_of_componentPattern
              (hφ := hφ) (hψ := hψ) X P hfoot hψP a c hc).symm)))
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ hperiodic.choose H
    hperiodic.choose_spec 2
  have hgraph : IsGraphConfiguration H := by
    intro x z
    let ω := fiber 2 H (x.1, x.2, 0)
    have hω : HasEnds ω := hends (x.1, x.2, 0)
    have hωanti : Antitone ω := antitone_int_of_succ_le (f := ω) (by
      intro k
      have hk := hanti₂ (x.1, x.2, k)
      simpa [ω, AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hk)
    have heq := sorted_unique ω hω ω hω hωanti rfl
    have hcol : charge ω = TiltedIsing.columnHeight H x := by
      simpa [ω] using charge_column_eq_columnHeight H x
    simpa [ω, fiber, setCubeCoord, sorted, hcol] using congrFun heq z
  exact ⟨hgraph, columnHeight_antitone_x2 H hends hanti₁⟩

/-- At a cube where the two original references agree, the two intermediate patches agree.
On an outer support both patches use the same defect configuration; away from all supports they
use the references themselves (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_outerIntermediate_eq_of_referenceEq
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (c : Cube) (href : φ.1 c = ψ.1 c) :
    sosPositiveLocality_outerIntermediate (hφ := hφ) (hψ := hψ)
      X P hfoot hψP c = X.history.intermediate c := by
  let Fnew := sosPositiveLocality_outerDefectFamily (hφ := hφ) (hψ := hψ)
    X P hfoot hψP
  let hFnew := sosPositiveLocality_outerDefectFamily_separated
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  let q : AxisSquareTorus n Θ₁ Θ₂ 0 :=
    QuotientAddGroup.mk (axisPlanePoint 0 c)
  change combineAxisDefectFamily n Θ₁ Θ₂ 0 ψ.1 Fnew hFnew c =
    X.history.intermediate c
  rw [X.history.intermediateIsPatch]
  by_cases hs : ∃ a : HistoryOuterDefect X.history, q ∈ a.val.support
  · obtain ⟨a, haq⟩ := hs
    have hplane : axisPlanePoint 0 c ∈ axisSupportLift 0 a.val.support := by
      simpa [q, axisSupportLift] using haq
    let b := sosPositiveLocality_outerDefectTransport
      (hφ := hφ) (hψ := hψ) X P hfoot hψP a
    have hbmem : b ∈ Fnew := by
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    have hbq : q ∈ b.support := by
      rw [sosPositiveLocality_outerDefectTransport_support
        (hφ := hφ) (hψ := hψ) X P hfoot hψP a]
      exact haq
    have hbplane : axisPlanePoint 0 c ∈ axisSupportLift 0 b.support := by
      simpa [q, axisSupportLift] using hbq
    have hnew := combineAxisDefectFamily_eq_on_support Fnew hFnew b hbmem c hbplane
    have hold := combineAxisDefectFamily_eq_on_support X.history.outerDefects
      X.history.outerSeparated a.val a.property c hplane
    have hcfg : b.configuration c = a.val.configuration c := by
      change rebaseAxisDefectPatch ({a.val} :
          Finset (AxisTorusDefect n Θ₁ Θ₂ 0 φ.1))
          (sosPositiveLocality_singletonSeparated a.val) ψ.1 c =
        a.val.configuration c
      exact sosPositiveLocality_rebase_value_on_support a.val c haq
    calc
      combineAxisDefectFamily n Θ₁ Θ₂ 0 ψ.1 Fnew hFnew c = b.configuration c := hnew
      _ = a.val.configuration c := hcfg
      _ = combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1
          X.history.outerDefects X.history.outerSeparated c := hold.symm
  · have holdOff : combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1
        X.history.outerDefects X.history.outerSeparated c = φ.1 c := by
      apply combineAxisDefectFamily_eq_off_support
      intro d hd hmem
      apply hs ⟨⟨d, hd⟩, ?_⟩
      change (QuotientAddGroup.mk (axisPlanePoint 0 c) :
        AxisSquareTorus n Θ₁ Θ₂ 0) ∈ d.support
      simpa [q, axisSupportLift] using hmem
    have hnewOff : combineAxisDefectFamily n Θ₁ Θ₂ 0 ψ.1 Fnew hFnew c = ψ.1 c := by
      apply combineAxisDefectFamily_eq_off_support Fnew hFnew c
      intro d hd hmem
      rcases Finset.mem_image.mp hd with ⟨a, -, rfl⟩
      apply hs ⟨a, ?_⟩
      have hq : q ∈ (sosPositiveLocality_outerDefectTransport
          (hφ := hφ) (hψ := hψ) X P hfoot hψP a).support := by
        change (QuotientAddGroup.mk (axisPlanePoint 0 c) :
          AxisSquareTorus n Θ₁ Θ₂ 0) ∈ _
        simpa [axisSupportLift] using hmem
      rw [sosPositiveLocality_outerDefectTransport_support
        (hφ := hφ) (hψ := hψ) X P hfoot hψP a] at hq
      exact hq
    calc
      combineAxisDefectFamily n Θ₁ Θ₂ 0 ψ.1 Fnew hFnew c = ψ.1 c := hnewOff
      _ = φ.1 c := href.symm
      _ = combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1
          X.history.outerDefects X.history.outerSeparated c := holdOff.symm

/-- The transported outer family packaged as the first layer of a two-step history over `ψ`.
Its support, separation, intermediate surface, and Tetris image are the clauses of the source
outer-layer carrier (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
noncomputable def sosPositiveLocality_outerLayer
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) : SosOuterHistoryLayer ψ hψ :=
  ⟨sosPositiveLocality_outerDefectFamily (hφ := hφ) (hψ := hψ)
      X P hfoot hψP,
    sosPositiveLocality_outerDefectFamily_supportsNonempty
      (hφ := hφ) (hψ := hψ) X P hfoot hψP,
    sosPositiveLocality_outerDefectFamily_separated
      (hφ := hφ) (hψ := hψ) X P hfoot hψP,
    sosPositiveLocality_outerIntermediate (hφ := hφ) (hψ := hψ)
      X P hfoot hψP,
    sosPositiveLocality_outerIntermediate_periodic
      (hφ := hφ) (hψ := hψ) X P hfoot hψP,
    sosPositiveLocality_outerIntermediate_hmsos
      (hφ := hφ) (hψ := hψ) X P hfoot hψP,
    rfl,
    sosPositiveLocality_outerIntermediate_tetrisImage
      (hφ := hφ) (hψ := hψ) X P hfoot hψP⟩

/-- The one-component SOS coefficient on a fixed torus reference. The index is the actual
carrier of histories with one connected defect-overlap component; the summand keeps precisely
those whose carried footprint is `P` and assigns the source weight
`e^{-t(E₁+E₂)}` (Proposition 3.19 [`prop:sos-positive-expansion`]). The common oriented lift retains the
inherited period identifications. -/
noncomputable def sosPositiveLocalCoefficient {n Θ₁ Θ₂ : ℕ+}
    (t : ℝ) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (P : Set OrientedReferenceFace) : ENNReal :=
  ∑' X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ,
    if sosSingleComponentFootprint X = P then
      sosPositiveHistoryWeight t X.history else 0

/-- A common component-history equivalence preserving the carried footprint and the source
weight transports the full one-component coefficient. This is the reindexing step needed by
`st:sos-positive-locality`; it leaves construction of that equivalence as a separate task. -/
theorem sosPositiveLocalCoefficient_eq_of_componentEquiv
    {n Θ₁ Θ₂ : ℕ+} (t : ℝ)
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (P : Set OrientedReferenceFace)
    (e : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ ≃
      SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ)
    (hfoot : ∀ X, sosSingleComponentFootprint (e X) =
      sosSingleComponentFootprint X)
    (hweight : ∀ X, sosPositiveHistoryWeight t (e X).history =
      sosPositiveHistoryWeight t X.history) :
    sosPositiveLocalCoefficient t φ hφ P = sosPositiveLocalCoefficient t ψ hψ P := by
  classical
  unfold sosPositiveLocalCoefficient
  calc
    _ = ∑' X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ,
          if sosSingleComponentFootprint (e X) = P then
            sosPositiveHistoryWeight t (e X).history else 0 := by
      apply tsum_congr
      intro X
      simp [hfoot X, hweight X]
    _ = ∑' Y : SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ,
          if sosSingleComponentFootprint Y = P then
            sosPositiveHistoryWeight t Y.history else 0 :=
      Equiv.tsum_eq e (fun Y =>
        if sosSingleComponentFootprint Y = P then
          sosPositiveHistoryWeight t Y.history else 0)

/-- A carrier equivalence that preserves the component excess also preserves the source
Boltzmann weight, so the one-component coefficient can be reindexed using the energy statement
alone. This is the coefficient-level reduction for `st:sos-positive-locality`; the geometric
construction of the equivalence from a common connected pattern remains separate
(Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocalCoefficient_eq_of_componentEquiv_excess
    {n Θ₁ Θ₂ : ℕ+} (t : ℝ)
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (P : Set OrientedReferenceFace)
    (e : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ ≃
      SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ)
    (hfoot : ∀ X, sosSingleComponentFootprint (e X) =
      sosSingleComponentFootprint X)
    (hexcess : ∀ X, (e X).history.excess = X.history.excess) :
    sosPositiveLocalCoefficient t φ hφ P = sosPositiveLocalCoefficient t ψ hψ P := by
  apply sosPositiveLocalCoefficient_eq_of_componentEquiv t P e hfoot
  intro X
  unfold sosPositiveHistoryWeight
  rw [hexcess X]

/-- In a one-component history, the component excess is exactly its full two-stage excess.
This identifies the summand in `c^SOS_t(P)` with the component weight used by the hard-core
grouping (§3.2.3 [`sec:sos-positive-expansion`]). -/
theorem sosSingleComponentHistory_excess_eq_component
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ) :
    X.history.excess = sosComponentTotalExcess X.history X.component := by
  classical
  let G := historyOverlapGraph X.history
  have hcomp (d : HistoryDefect X.history)
      (C : G.ConnectedComponent) (hd : d ∈ C.supp) :
      C = X.component := by
    have hC : G.connectedComponentMk d = C := by
      simpa [G] using hd
    have hX : G.connectedComponentMk d = X.component := by
      simpa [G] using X.allDefectsInComponent d
    exact hC.symm.trans hX
  have hzero (C : G.ConnectedComponent) (hC : C ≠ X.component) :
      sosComponentTotalExcess X.history C = 0 := by
    have hnot (d : HistoryDefect X.history) : d ∉ C.supp := by
      intro hd
      exact hC (hcomp d C hd)
    simp [sosComponentTotalExcess, sosComponentExcess, hnot]
  have hsum :
      (∑ C : G.ConnectedComponent, sosComponentTotalExcess X.history C) =
        sosComponentTotalExcess X.history X.component := by
    rw [Finset.sum_eq_single X.component]
    · intro C hC hne
      simpa [G] using hzero C hne
    · simp
  calc
    X.history.excess =
        ∑ C : G.ConnectedComponent, sosComponentTotalExcess X.history C :=
      (sosPositiveHistory_excess_eq_sum_componentExcess X.history).symm
    _ = sosComponentTotalExcess X.history X.component := hsum

/-- The source weight of a one-component history is the Boltzmann weight of its allocated
component excess (§3.2.3 [`sec:sos-positive-expansion`]). -/
theorem sosSingleComponentHistory_weight_eq_component
    (t : ℝ) (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ) :
    sosPositiveHistoryWeight t X.history =
      sosPositiveCarriedComponentWeight t X.history X.component := by
  unfold sosPositiveHistoryWeight sosPositiveCarriedComponentWeight
  rw [sosSingleComponentHistory_excess_eq_component X]

/-- Nonnegativity is immediate from the `ENNReal` carrier; finiteness for large `t` is the
separate estimate in `prop:sos-positive-expansion`. -/
theorem sosPositiveLocalCoefficient_nonneg {n Θ₁ Θ₂ : ℕ+}
    (t : ℝ) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (P : Set OrientedReferenceFace) :
    0 ≤ sosPositiveLocalCoefficient t φ hφ P := bot_le

/-!
## Fixed-reference SOS component coefficient

Lean definition, verbatim:

```lean
noncomputable def sosPositiveLocalCoefficient {n Θ₁ Θ₂ : ℕ+}
    (t : ℝ) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (P : Set OrientedReferenceFace) : ENNReal
```

* Reference and monotonicity hypothesis: `φ` and `hφ` fix a periodic monotone reference.
* Inverse temperature: `t : ℝ`.
* Pattern: `P` is a set of oriented reference faces on the common lift; this carrier preserves
  the inherited torus period identifications.
* Histories in the coefficient: `SosSingleComponentHistory` consists of an actual two-step
  history, one graph component, and a proof that every defect lies in that component; it encodes
  exactly a nonempty history with one component.
* Footprint filter: the summand is retained exactly when
  `sosSingleComponentFootprint X = P`.
* Weight: `sosPositiveHistoryWeight t X.history` is the source two-stage Boltzmann weight.
* Output: the coefficient is the nonnegative extended-real sum over precisely those one-component
  histories; the large-`t` finiteness bound is not asserted by this definition.
-/

/-!
## Conditional locality reindexing helper

Lean statement, verbatim:

```lean
theorem sosPositiveLocalCoefficient_eq_of_componentEquiv
    {n Θ₁ Θ₂ : ℕ+} (t : ℝ)
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (P : Set OrientedReferenceFace)
    (e : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ ≃
      SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ)
    (hfoot : ∀ X, sosSingleComponentFootprint (e X) =
      sosSingleComponentFootprint X)
    (hweight : ∀ X, sosPositiveHistoryWeight t (e X).history =
      sosPositiveHistoryWeight t X.history) :
    sosPositiveLocalCoefficient t φ hφ P = sosPositiveLocalCoefficient t ψ hψ P
```

* Fixed common torus periods and inverse temperature: `n`, `Θ₁`, `Θ₂`, and `t`.
* Two monotone references: `φ hφ` and `ψ hψ`.
* Pattern: `P` is the common oriented face set.
* Candidate-history correspondence: `e` is an equivalence between the actual one-component
  history carriers.
* Footprint preservation: `hfoot` preserves the entire carried pattern, including period offsets.
* Weight preservation: `hweight` preserves the full two-step Boltzmann weight.
* Conclusion: the coefficient sums agree by reindexing the nonnegative series.
* This is a helper, not `st:sos-positive-locality`; the geometric equivalence and its preservation
  fields are inputs to it, not proved by it.
-/

/-!
## Excess-preserving locality reindexing helper

Lean statement, verbatim:

```lean
theorem sosPositiveLocalCoefficient_eq_of_componentEquiv_excess
    {n Θ₁ Θ₂ : ℕ+} (t : ℝ)
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (P : Set OrientedReferenceFace)
    (e : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ ≃
      SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ)
    (hfoot : ∀ X, sosSingleComponentFootprint (e X) =
      sosSingleComponentFootprint X)
    (hexcess : ∀ X, (e X).history.excess = X.history.excess) :
    sosPositiveLocalCoefficient t φ hφ P = sosPositiveLocalCoefficient t ψ hψ P
```

* Fixed periods, inverse temperature, and references: `n`, `Θ₁`, `Θ₂`, `t`, `φ`, `ψ`, `hφ`,
  and `hψ`.
* Common component pattern: `P` is the same oriented reference-face set on both lifts.
* Candidate correspondence: `e` is an equivalence of the one-component history carriers.
* Footprint clause: `hfoot` preserves the carried reference pattern including its period IDs.
* Weight clause: `hexcess` preserves the total two-step excess; the Boltzmann equality follows
  by unfolding `sosPositiveHistoryWeight`.
* Conclusion: the two one-component coefficient sums agree by the already proved reindexing
  lemma.
* This remains a helper. The source node has no carrier-equivalence or excess-preservation
  premise; those are the geometric proof obligations at Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`].
-/

/-!
## One-component excess and weight

### `sosSingleComponentHistory_excess_eq_component`

Lean statement, verbatim:

```lean
theorem sosSingleComponentHistory_excess_eq_component
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ) :
    X.history.excess = sosComponentTotalExcess X.history X.component
```

* Fixed monotone periodic reference: implicit `φ` and `hφ`.
* One-component history: `X` has an actual two-step history and a component containing every
  outer and inner defect.
* Conclusion: the total history excess equals the source component excess allocation.
* Proof: every other overlap component contains no defect, so its allocated excess is zero; the
  total excess sum over components then reduces to `X.component`.

### `sosSingleComponentHistory_weight_eq_component`

Lean statement, verbatim:

```lean
theorem sosSingleComponentHistory_weight_eq_component
    (t : ℝ) (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ) :
    sosPositiveHistoryWeight t X.history =
      sosPositiveCarriedComponentWeight t X.history X.component
```

* Inverse temperature and one-component history: `t` and `X`.
* Conclusion: the history summand is the Boltzmann weight of its allocated component excess.
* This identifies the source summand; it does not supply the tiling-independent locality map or
  the full component-collection expansion.
-/

end
end TiltedIsing.Impl.Sos

end
