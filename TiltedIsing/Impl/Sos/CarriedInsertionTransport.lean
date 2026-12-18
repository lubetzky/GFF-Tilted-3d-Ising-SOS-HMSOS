-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.IsolatedPatchEnergy
public import TiltedIsing.Impl.Sos.TwoStepHistoryAdmissibility
public import TiltedIsing.Impl.Tetris.SortingIteration
public import TiltedIsing.Impl.Interface.HistoryFootprintWellDefined

/-! # Rebase one carried inner defect to the joint intermediate

The source insertion argument first transports each component's inner state from its own
intermediate to the joint intermediate (§3.2.1 [`sec:sos-histories`]). This module
builds that transported `AxisTorusDefect` from the exact local-reference agreement needed on
its two-square neighborhood. Deriving that agreement from pairwise disjoint *whole* carried
footprints is the remaining family-level step.
-/

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open Set
open scoped Classical

theorem sosCarriedSingletonSeparated {n Θ₁ Θ₂ : ℕ+} {τ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ 1 τ) :
    AxisDefectFamilySeparated ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 τ)) := by
  intro a ha b hb hne q hq r hr
  have ha' : a = d := Finset.mem_singleton.mp ha
  have hb' : b = d := Finset.mem_singleton.mp hb
  subst a
  subst b
  exact (hne rfl).elim

theorem sosCarried_rebase_eq_joint_of_not_support {n Θ₁ Θ₂ : ℕ+}
    {τ τ' : Cube → Bool} {d : AxisTorusDefect n Θ₁ Θ₂ 1 τ} {c : Cube}
    (hc : axisPlanePoint 1 c ∉ axisSupportLift 1 d.support) :
    rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 τ))
      (sosCarriedSingletonSeparated d) τ' c = τ' c := by
  unfold rebaseAxisDefectPatch
  have hn : ¬ ∃ e ∈ ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 τ)),
      axisPlanePoint 1 c ∈ axisSupportLift 1 e.support := by
    rintro ⟨e, he, hmem⟩
    have : e = d := Finset.mem_singleton.mp he
    subst e
    exact hc hmem
  change (if ∃ e ∈ ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 τ)),
      axisPlanePoint 1 c ∈ axisSupportLift 1 e.support then _ else τ' c) = τ' c
  rw [if_neg hn]

theorem sosCarried_rebase_eq_defect_on_support {n Θ₁ Θ₂ : ℕ+}
    {τ τ' : Cube → Bool} {d : AxisTorusDefect n Θ₁ Θ₂ 1 τ} {c : Cube}
    (hc : axisPlanePoint 1 c ∈ axisSupportLift 1 d.support) :
    rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 τ))
      (sosCarriedSingletonSeparated d) τ' c = d.configuration c := by
  exact rebaseAxisDefectPatch_eq_on_support ({d} : Finset _)
    (sosCarriedSingletonSeparated d) τ' d (by simp) c hc

theorem sosCarried_rebase_support_eq {n Θ₁ Θ₂ : ℕ+}
    {τ τ' : Cube → Bool} {d : AxisTorusDefect n Θ₁ Θ₂ 1 τ}
    (hlocal : ∀ c : Cube,
      axisPlanePoint 1 c ∈ nbhd2 (axisSupportLift 1 d.support) → τ' c = τ c) :
    axisDefectSupport 1
        (rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 τ))
          (sosCarriedSingletonSeparated d) τ') τ' =
      axisSupportLift 1 d.support := by
  ext x
  change axisDefectSupport.axisFiber 1
        (rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 τ))
          (sosCarriedSingletonSeparated d) τ') x ≠
      axisDefectSupport.axisFiber 1 τ' x ↔
        axisPlanePoint 1 (axisDefectSupport.axisFiberBase 1 x) ∈ axisSupportLift 1 d.support
  by_cases hq : axisPlanePoint 1 (axisDefectSupport.axisFiberBase 1 x) ∈ axisSupportLift 1 d.support
  · have hlocal' (c : Cube)
        (hc : axisPlanePoint 1 c = axisPlanePoint 1 (axisDefectSupport.axisFiberBase 1 x)) :
        τ' c = τ c := by
      apply hlocal c
      rw [hc]
      exact mem_nbhd2_of_sqStarDist_le hq (by simp [sqStarDist_eq_supDist])
    have hfiber (c : Cube)
        (hc : axisPlanePoint 1 c = axisPlanePoint 1 (axisDefectSupport.axisFiberBase 1 x)) :
        rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 τ))
          (sosCarriedSingletonSeparated d) τ' c = d.configuration c := by
      apply sosCarried_rebase_eq_defect_on_support
      rw [hc]
      exact hq
    have hleft :
        axisDefectSupport.axisFiber 1
          (rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 τ))
            (sosCarriedSingletonSeparated d) τ') x =
          axisDefectSupport.axisFiber 1 d.configuration x := by
      funext z
      let c := setCubeCoord (axisDefectSupport.axisFiberBase 1 x) 1 z
      have hc : axisPlanePoint 1 c = axisPlanePoint 1 (axisDefectSupport.axisFiberBase 1 x) := by
        simp [c, axisPlanePoint, setCubeCoord, cubeCoord]
      exact hfiber c hc
    have hright :
        axisDefectSupport.axisFiber 1 τ' x =
          axisDefectSupport.axisFiber 1 τ x := by
      funext z
      let c := setCubeCoord (axisDefectSupport.axisFiberBase 1 x) 1 z
      have hc : axisPlanePoint 1 c = axisPlanePoint 1 (axisDefectSupport.axisFiberBase 1 x) := by
        simp [c, axisPlanePoint, setCubeCoord, cubeCoord]
      exact hlocal' c hc
    rw [hleft, hright, ← d.supportLiftEq]
    rfl
  · have hfiber :
        axisDefectSupport.axisFiber 1
          (rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 τ))
            (sosCarriedSingletonSeparated d) τ')
            x =
          axisDefectSupport.axisFiber 1 τ' x := by
      funext z
      let c := setCubeCoord (axisDefectSupport.axisFiberBase 1 x) 1 z
      have hc : axisPlanePoint 1 c ∉ axisSupportLift 1 d.support := by
        intro hm
        apply hq
        simpa [c, axisPlanePoint, setCubeCoord, cubeCoord] using hm
      exact sosCarried_rebase_eq_joint_of_not_support hc
    rw [hfiber]
    simp [hq]

theorem sosCarried_rebase_tetrisImage {n Θ₁ Θ₂ : ℕ+}
    {τ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ 1 τ)
    (τ' : PeriodicTorusSurface n Θ₁ Θ₂)
    (hlocal : ∀ c : Cube,
      axisPlanePoint 1 c ∈ nbhd2 (axisSupportLift 1 d.support) → τ'.1 c = τ c)
    (hτ'fixed : tetris 1 τ'.1 = τ'.1) :
    tetris 1
        (rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 τ))
          (sosCarriedSingletonSeparated d) τ'.1) = τ'.1 := by
  have hσperiodic := rebaseAxisDefectPatch_periodic ({d} : Finset _)
    (sosCarriedSingletonSeparated d) τ'
  let σ := rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 τ))
    (sosCarriedSingletonSeparated d) τ'.1
  have hσends : HasFiberEnds 1 σ :=
    hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ hσperiodic.choose σ hσperiodic.choose_spec 1
  have hτends : HasFiberEnds 1 τ'.1 :=
    hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ τ'.property.choose τ'.1
      τ'.property.choose_spec 1
  funext c
  let q : AxisSquareTorus n Θ₁ Θ₂ 1 := QuotientAddGroup.mk (axisPlanePoint 1 c)
  by_cases hq : q ∈ d.support
  · have hlocalc : τ'.1 c = τ c := by
      apply hlocal c
      exact mem_nbhd2_of_sqStarDist_le
        (show axisPlanePoint 1 c ∈ axisSupportLift 1 d.support from hq)
        (by simp [sqStarDist_eq_supDist])
    have hfiber : fiber 1 σ c = fiber 1 d.configuration c := by
      funext z
      let c' := setCubeCoord c 1 z
      have hplane : axisPlanePoint 1 c' = axisPlanePoint 1 c := by
        simp [c', axisPlanePoint, setCubeCoord, cubeCoord]
      have hsupport : axisPlanePoint 1 c' ∈ axisSupportLift 1 d.support := by
        change (QuotientAddGroup.mk (axisPlanePoint 1 c') :
          AxisSquareTorus n Θ₁ Θ₂ 1) ∈ d.support
        rw [hplane]
        exact hq
      change σ c' = d.configuration c'
      rw [show σ = rebaseAxisDefectPatch ({d} : Finset _) (sosCarriedSingletonSeparated d) τ'.1
        from rfl]
      exact sosCarried_rebase_eq_defect_on_support hsupport
    calc
      tetris 1 σ c = decide (cubeCoord c 1 < charge (fiber 1 σ c)) :=
        tetris_apply 1 σ hσends c
      _ = decide (cubeCoord c 1 < charge (fiber 1 d.configuration c)) := by rw [hfiber]
      _ = tetris 1 d.configuration c := (tetris_apply 1 d.configuration
        (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ d.periodicBubbleFree.choose
          d.configuration d.periodicBubbleFree.choose_spec.1 1) c).symm
      _ = τ c := congrFun d.tetrisImage c
      _ = τ'.1 c := hlocalc.symm
      _ = τ'.1 c := by rfl
  · have hfiber : fiber 1 σ c = fiber 1 τ'.1 c := by
      funext z
      let c' := setCubeCoord c 1 z
      have hplane : axisPlanePoint 1 c' = axisPlanePoint 1 c := by
        simp [c', axisPlanePoint, setCubeCoord, cubeCoord]
      have hnot : axisPlanePoint 1 c' ∉ axisSupportLift 1 d.support := by
        intro hm
        apply hq
        change (QuotientAddGroup.mk (axisPlanePoint 1 c') :
          AxisSquareTorus n Θ₁ Θ₂ 1) ∈ d.support at hm
        change (QuotientAddGroup.mk (axisPlanePoint 1 c) :
          AxisSquareTorus n Θ₁ Θ₂ 1) ∈ d.support
        rw [← hplane]
        exact hm
      change σ c' = τ'.1 c'
      rw [show σ = rebaseAxisDefectPatch ({d} : Finset _) (sosCarriedSingletonSeparated d) τ'.1
        from rfl]
      exact sosCarried_rebase_eq_joint_of_not_support hnot
    calc
      tetris 1 σ c = decide (cubeCoord c 1 < charge (fiber 1 σ c)) :=
        tetris_apply 1 σ hσends c
      _ = decide (cubeCoord c 1 < charge (fiber 1 τ'.1 c)) := by rw [hfiber]
      _ = tetris 1 τ'.1 c := (tetris_apply 1 τ'.1 hτends c).symm
      _ = τ'.1 c := congrFun hτ'fixed c

/-- Re-anchor an isolated inner state to a new periodic intermediate surface, preserving its
support and Tetris image when the references agree on the source two-square neighborhood
(§3.2.1 [`sec:sos-histories`]). -/
noncomputable def sosCarriedTransportInnerDefect_of_localAgreement_and_bubbleFree
    {n Θ₁ Θ₂ : ℕ+}
    {τ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ 1 τ)
    (τ' : PeriodicTorusSurface n Θ₁ Θ₂)
    (hlocal : ∀ c : Cube,
      axisPlanePoint 1 c ∈ nbhd2 (axisSupportLift 1 d.support) → τ'.1 c = τ c)
    (hτ'fixed : tetris 1 τ'.1 = τ'.1)
    (hBubble : ∀ M : ℕ,
      rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 τ))
        (sosCarriedSingletonSeparated d) τ'.1 ∈
          TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M →
        TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M
          (rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 τ))
            (sosCarriedSingletonSeparated d) τ'.1)) :
    AxisTorusDefect n Θ₁ Θ₂ 1 τ'.1 where
  configuration := rebaseAxisDefectPatch ({d} : Finset _) (sosCarriedSingletonSeparated d) τ'.1
  support := d.support
  periodicBubbleFree := by
    obtain ⟨M, hM⟩ := rebaseAxisDefectPatch_periodic ({d} : Finset _)
      (sosCarriedSingletonSeparated d) τ'
    exact ⟨M, hM, hBubble M hM⟩
  tetrisImage := sosCarried_rebase_tetrisImage d τ' hlocal hτ'fixed
  supportLiftEq := by
    rw [sosCarried_rebase_support_eq hlocal]
  connected := d.connected

end TiltedIsing.Impl.Sos

end
