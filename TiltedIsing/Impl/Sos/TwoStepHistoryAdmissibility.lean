-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.TwoStepHistory

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris

/-- The per-defect admissibility conditions in the source definition of a two-step history:
each isolated outer defect is HMSOS and each isolated inner defect is SOS
(Definition 3.13 [`def:two-step-history`]). -/
def TwoStepHistoryPerDefectAdmissible {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφMonotone : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφMonotone) : Prop :=
  (∀ d ∈ h.outerDefects, IsHMSOSSurface d.configuration) ∧
    (∀ d ∈ h.innerDefects, IsSosInputSurface d.configuration)

private def axisHistoryPoint {n Θ₁ Θ₂ : ℕ+} (i : Fin 3)
    (c : Cube) : AxisSquareTorus n Θ₁ Θ₂ i :=
  QuotientAddGroup.mk (axisPlanePoint i c)

private theorem axisPlanePoint_step_sqStarAdj {i j : Fin 3} (hij : i ≠ j)
    (c : Cube) : SqStarAdj (axisPlanePoint i c) (axisPlanePoint i (stepCube c j)) := by
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    simp only [SqStarAdj, axisPlanePoint, stepCube, setCubeCoord, cubeCoord]
    constructor
    · intro heq
      injection heq with h₁ h₂
      all_goals omega
    · norm_num

private theorem combineAxisDefectFamily_eq_defect
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (D : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hD : AxisDefectFamilySeparated D) {d : AxisTorusDefect n Θ₁ Θ₂ i φ}
    (hd : d ∈ D) {c : Cube} (hc : axisHistoryPoint i c ∈ d.support) :
    combineAxisDefectFamily n Θ₁ Θ₂ i φ D hD c = d.configuration c := by
  classical
  let q : AxisSquareTorus n Θ₁ Θ₂ i := QuotientAddGroup.mk (axisPlanePoint i c)
  have h : ∃ e, e ∈ D ∧ q ∈ e.support := ⟨d, hd, by simpa [q, axisHistoryPoint] using hc⟩
  let e : AxisTorusDefect n Θ₁ Θ₂ i φ := Classical.choose h
  have he : e ∈ D ∧ q ∈ e.support := Classical.choose_spec h
  have hUnique : ∃! f, f ∈ D ∧ q ∈ f.support := by
    rcases h with ⟨f, hf, hqf⟩
    refine ⟨f, ⟨hf, hqf⟩, ?_⟩
    intro g hg
    by_contra hne
    exact (hD f hf g hg.1 (Ne.symm hne) q hqf q hg.2 (Or.inl rfl))
  have heq : e = d := by
    by_contra hne
    exact (hD e he.1 d hd hne q he.2 q (by simpa [q, axisHistoryPoint] using hc)
      (Or.inl rfl))
  have hchoose : Classical.choose hUnique = d := by
    calc
      Classical.choose hUnique = e := ((Classical.choose_spec hUnique).2 e he).symm
      _ = d := heq
  unfold combineAxisDefectFamily
  rw [dif_pos h]
  change (Classical.choose hUnique).configuration c = d.configuration c
  exact congrArg (fun x : AxisTorusDefect n Θ₁ Θ₂ i φ => x.configuration c) hchoose

private theorem axisDefect_eq_reference_of_not_support
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ) {c : Cube}
    (hc : axisHistoryPoint i c ∉ d.support) : d.configuration c = φ c := by
  have hnot : axisPlanePoint i c ∉ axisDefectSupport i d.configuration φ := by
    intro hmem
    apply hc
    rw [d.supportLiftEq] at hmem
    simpa [axisSupportLift, axisHistoryPoint] using hmem
  by_contra hne
  have hdiff : axisPlanePoint i c ∈ axisDefectSupport i d.configuration φ := by
    fin_cases i
    · change fiber 0 d.configuration (0, c.2.1, c.2.2) ≠
        fiber 0 φ (0, c.2.1, c.2.2)
      intro heq
      have heval := congrFun heq c.1
      exact hne (by simpa [fiber, setCubeCoord] using heval)
    · change fiber 1 d.configuration (c.1, 0, c.2.2) ≠
        fiber 1 φ (c.1, 0, c.2.2)
      intro heq
      have heval := congrFun heq c.2.1
      exact hne (by simpa [fiber, setCubeCoord] using heval)
    · change fiber 2 d.configuration (c.1, c.2.1, 0) ≠
        fiber 2 φ (c.1, c.2.1, 0)
      intro heq
      have heval := congrFun heq c.2.2
      exact hne (by simpa [fiber, setCubeCoord] using heval)
  exact hnot hdiff

private theorem axisDefect_eq_combined_on_support
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (D : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hD : AxisDefectFamilySeparated D) {d : AxisTorusDefect n Θ₁ Θ₂ i φ}
    (hd : d ∈ D) (H : Cube → Bool)
    (hH : H = combineAxisDefectFamily n Θ₁ Θ₂ i φ D hD)
    {c : Cube} (hc : axisHistoryPoint i c ∈ d.support) :
    d.configuration c = H c := by
  rw [hH, combineAxisDefectFamily_eq_defect D hD hd hc]

private theorem combineAxisDefectFamily_eq_reference_of_no_support
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (D : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hD : AxisDefectFamilySeparated D) {c : Cube}
    (hc : ∀ d ∈ D, axisHistoryPoint i c ∉ d.support) :
    combineAxisDefectFamily n Θ₁ Θ₂ i φ D hD c = φ c := by
  classical
  have he : ¬ ∃ d, d ∈ D ∧
      (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i) ∈ d.support := by
    rintro ⟨d, hd, hq⟩
    apply hc d hd
    simpa [axisHistoryPoint] using hq
  unfold combineAxisDefectFamily
  simp only [dif_neg he]

private theorem axisDefectFamily_antitone_iff
    {n Θ₁ Θ₂ : ℕ+} {i j : Fin 3} (hij : i ≠ j)
    {φ : Cube → Bool} (D : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hD : AxisDefectFamilySeparated D) (H : Cube → Bool)
    (hH : H = combineAxisDefectFamily n Θ₁ Θ₂ i φ D hD)
    (hφ : AntitoneIn j φ) :
    AntitoneIn j H ↔ ∀ d ∈ D, AntitoneIn j d.configuration := by
  classical
  constructor
  · intro hHmono d hd c
    let q : AxisSquareTorus n Θ₁ Θ₂ i := axisHistoryPoint i c
    let r : AxisSquareTorus n Θ₁ Θ₂ i := axisHistoryPoint i (stepCube c j)
    by_cases hq : q ∈ d.support
    · by_cases hr : r ∈ d.support
      · rw [axisDefect_eq_combined_on_support D hD hd H hH hq,
          axisDefect_eq_combined_on_support D hD hd H hH hr]
        exact hHmono c
      · have hno : ∀ e ∈ D, r ∉ e.support := by
          intro e he hre
          by_cases hne : e = d
          · subst e
            exact hr hre
          · have hadj : AxisQuotientSqStarAdj i q r := by
              refine ⟨axisPlanePoint i c, axisPlanePoint i (stepCube c j), rfl, rfl,
                axisPlanePoint_step_sqStarAdj hij c⟩
            exact (hD d hd e he (Ne.symm hne) q hq r hre (Or.inr hadj)).elim
        have hcomb := combineAxisDefectFamily_eq_reference_of_no_support D hD hno
        have hdstep := axisDefect_eq_reference_of_not_support d hr
        have hdc := axisDefect_eq_combined_on_support D hD hd H hH hq
        have hHstep : H (stepCube c j) = φ (stepCube c j) := by
          rw [hH, hcomb]
        calc
          d.configuration (stepCube c j) = H (stepCube c j) := by
            rw [hdstep, hHstep]
          _ ≤ H c := hHmono c
          _ = d.configuration c := hdc.symm
    · by_cases hr : r ∈ d.support
      · have hno : ∀ e ∈ D, q ∉ e.support := by
          intro e he hqe
          by_cases hne : e = d
          · subst e
            exact hq hqe
          · have hadj : AxisQuotientSqStarAdj i q r := by
              refine ⟨axisPlanePoint i c, axisPlanePoint i (stepCube c j), rfl, rfl,
                axisPlanePoint_step_sqStarAdj hij c⟩
            exact (hD e he d hd hne q hqe r hr (Or.inr hadj)).elim
        have hcomb := combineAxisDefectFamily_eq_reference_of_no_support D hD hno
        have hdc := axisDefect_eq_reference_of_not_support d hq
        have hdstep := axisDefect_eq_combined_on_support D hD hd H hH hr
        have hHc : H c = φ c := by rw [hH, hcomb]
        calc
          d.configuration (stepCube c j) = H (stepCube c j) := hdstep
          _ ≤ H c := hHmono c
          _ = d.configuration c := by rw [hHc, hdc]
      · rw [axisDefect_eq_reference_of_not_support d hq,
          axisDefect_eq_reference_of_not_support d hr]
        exact hφ c
  · intro hlocal c
    rw [hH]
    let q : AxisSquareTorus n Θ₁ Θ₂ i := axisHistoryPoint i c
    let r : AxisSquareTorus n Θ₁ Θ₂ i := axisHistoryPoint i (stepCube c j)
    by_cases hq : ∃ d ∈ D, q ∈ d.support
    · rcases hq with ⟨d, hd, hqd⟩
      by_cases hr : ∃ e ∈ D, r ∈ e.support
      · rcases hr with ⟨e, he, hre⟩
        have hde : d = e := by
          by_contra hne
          have hadj : AxisQuotientSqStarAdj i q r := by
            refine ⟨axisPlanePoint i c, axisPlanePoint i (stepCube c j), rfl, rfl,
              axisPlanePoint_step_sqStarAdj hij c⟩
          exact (hD d hd e he hne q hqd r hre (Or.inr hadj)).elim
        subst e
        rw [combineAxisDefectFamily_eq_defect D hD hd hqd,
          combineAxisDefectFamily_eq_defect D hD hd hre]
        exact hlocal d hd c
      · have hno : ∀ e ∈ D, r ∉ e.support := by
          intro e he hre
          exact hr ⟨e, he, hre⟩
        have hstep := axisDefect_eq_reference_of_not_support d (hno d hd)
        have hc := combineAxisDefectFamily_eq_defect D hD hd hqd
        have hr' := combineAxisDefectFamily_eq_reference_of_no_support D hD hno
        calc
          combineAxisDefectFamily n Θ₁ Θ₂ i φ D hD (stepCube c j) =
              d.configuration (stepCube c j) := by rw [hr', hstep.symm]
          _ ≤ d.configuration c := hlocal d hd c
          _ = combineAxisDefectFamily n Θ₁ Θ₂ i φ D hD c := hc.symm
    · by_cases hr : ∃ e ∈ D, r ∈ e.support
      · rcases hr with ⟨e, he, hre⟩
        have hno : ∀ d ∈ D, q ∉ d.support := by
          intro d hd hqd
          exact hq ⟨d, hd, hqd⟩
        have hc := combineAxisDefectFamily_eq_reference_of_no_support D hD hno
        have hr' := combineAxisDefectFamily_eq_defect D hD he hre
        have hdeq := axisDefect_eq_reference_of_not_support e (hno e he)
        calc
          combineAxisDefectFamily n Θ₁ Θ₂ i φ D hD (stepCube c j) =
              e.configuration (stepCube c j) := hr'
          _ ≤ e.configuration c := hlocal e he c
          _ = φ c := hdeq
          _ = combineAxisDefectFamily n Θ₁ Θ₂ i φ D hD c := hc.symm
      · have hnoq : ∀ d ∈ D, q ∉ d.support := by
          intro d hd hqd
          exact hq ⟨d, hd, hqd⟩
        have hnor : ∀ d ∈ D, r ∉ d.support := by
          intro d hd hrd
          exact hr ⟨d, hd, hrd⟩
        rw [combineAxisDefectFamily_eq_reference_of_no_support D hD hnoq,
          combineAxisDefectFamily_eq_reference_of_no_support D hD hnor]
        exact hφ c

private theorem graph_antitoneIn2 (σ : Cube → Bool)
    (hσ : IsGraphConfiguration σ) : AntitoneIn 2 σ := by
  intro c
  change σ (c.1, c.2.1, c.2.2 + 1) ≤ σ c
  rw [hσ (c.1, c.2.1) (c.2.2 + 1), hσ (c.1, c.2.1) c.2.2]
  by_cases hz : c.2.2 + 1 < TiltedIsing.columnHeight σ (c.1, c.2.1)
  · have hz' : c.2.2 < TiltedIsing.columnHeight σ (c.1, c.2.1) := by omega
    simp [stepCube, setCubeCoord, cubeCoord, hz, hz']
  · simp [stepCube, setCubeCoord, cubeCoord, hz]

private theorem graph_of_antitoneIn2 (σ : Cube → Bool)
    (hends : HasFiberEnds 2 σ) (hmono : AntitoneIn 2 σ) : IsGraphConfiguration σ := by
  intro x z
  let ω := fiber 2 σ (x.1, x.2, 0)
  have hω : HasEnds ω := hends (x.1, x.2, 0)
  have hωanti : Antitone ω := antitone_int_of_succ_le (f := ω) (by
    intro k
    have hk := hmono (x.1, x.2, k)
    simpa [ω, AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hk)
  have heq := sorted_unique ω hω ω hω hωanti rfl
  have hcol : charge ω = TiltedIsing.columnHeight σ x := by
    simpa [ω] using charge_column_eq_columnHeight σ x
  simpa [ω, fiber, setCubeCoord, sorted, hcol] using congrFun heq z

private theorem hmsos_antitoneIn1 (σ : Cube → Bool)
    (hσ : IsHMSOSSurface σ) : AntitoneIn 1 σ := by
  intro c
  have hh := hσ.2 c.1 c.2.1
  change σ (c.1, c.2.1 + 1, c.2.2) ≤ σ c
  rw [hσ.1 (c.1, c.2.1 + 1) c.2.2,
    hσ.1 (c.1, c.2.1) c.2.2]
  by_cases hz : c.2.2 < TiltedIsing.columnHeight σ (c.1, c.2.1 + 1)
  · have hz' : c.2.2 < TiltedIsing.columnHeight σ (c.1, c.2.1) := lt_of_lt_of_le hz hh
    simp [stepCube, setCubeCoord, cubeCoord, hz, hz']
  · simp [stepCube, setCubeCoord, cubeCoord, hz]

private theorem hmsos_of_antitoneIn1_2 {n Θ₁ Θ₂ : ℕ+} (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hmono₁ : AntitoneIn 1 σ) (hmono₂ : AntitoneIn 2 σ) : IsHMSOSSurface σ := by
  refine ⟨graph_of_antitoneIn2 σ
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ hσ 2) hmono₂, ?_⟩
  exact columnHeight_antitone_x2 σ
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M σ hσ 2) hmono₁

private theorem hmsos_antitoneIn2 (σ : Cube → Bool)
    (hσ : IsHMSOSSurface σ) : AntitoneIn 2 σ := graph_antitoneIn2 σ hσ.1

/-- The combined monotonicity constraints of a two-step history are equivalent to admissibility
of each isolated defect. The extraction direction is the axis-specific deletion argument of
clause (ii) of `lem:polymer-factorization`; the reverse direction is its local insertion argument
for neighboring columns (Lemma 2.11 [`lem:polymer-factorization`]; Definition 3.13 [`def:two-step-history`]).

* `φ` is the monotone reference configuration on its finite periodic carrier.
* `outerDefects` and `outerSeparated` are the x₁-defect family and its pairwise support condition.
* `H`, `hHperiodic`, and `hHpatch` specify the finite intermediate configuration formed by the
  outer family.
* `innerDefects` and `innerSeparated` are the x₂-defect family over that intermediate
  configuration and its separate pairwise support condition.
* `S` and `hSIsPatch` specify the final configuration formed by the inner family.
* The left side requires the combined intermediate configuration to be HMSOS and the combined
  final configuration to be SOS.
* The right side requires each isolated outer defect configuration to be HMSOS and each isolated
  inner defect configuration to be SOS.
-/
theorem twoStepHistory_perDefectAdmissibility_iff {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφMonotone : IsMonotoneSurface φ.1)
    (outerDefects : Finset (AxisTorusDefect n Θ₁ Θ₂ 0 φ.1))
    (outerSeparated : AxisDefectFamilySeparated outerDefects)
    (H : Cube → Bool) (hHperiodic : ∃ M, H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hHpatch : H = combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1 outerDefects outerSeparated)
    (innerDefects : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 H))
    (innerSeparated : AxisDefectFamilySeparated innerDefects)
    (S : Cube → Bool)
    (hSIsPatch : S = combineAxisDefectFamily n Θ₁ Θ₂ 1 H innerDefects innerSeparated) :
    (IsHMSOSSurface H ∧ IsSosInputSurface S) ↔
      (∀ d ∈ outerDefects, IsHMSOSSurface d.configuration) ∧
        (∀ d ∈ innerDefects, IsSosInputSurface d.configuration) := by
  classical
  constructor
  · rintro ⟨hHmsos, hSos⟩
    constructor
    · have hφanti1 := hφMonotone.2.1
      have hHanti1 := hmsos_antitoneIn1 H hHmsos
      have hHanti2 := hmsos_antitoneIn2 H hHmsos
      have houter1 := (axisDefectFamily_antitone_iff (i := 0) (j := 1) (by decide)
        outerDefects outerSeparated H hHpatch hφanti1).1 hHanti1
      have houter2 := (axisDefectFamily_antitone_iff (i := 0) (j := 2) (by decide)
        outerDefects outerSeparated H hHpatch hφMonotone.2.2).1
        hHanti2
      intro d hd
      obtain ⟨M, hdCarrier, _⟩ := d.periodicBubbleFree
      exact hmsos_of_antitoneIn1_2 M d.configuration hdCarrier
        (houter1 d hd) (houter2 d hd)
    · have hHanti2 := graph_antitoneIn2 H hHmsos.1
      have hinner := (axisDefectFamily_antitone_iff (i := 1) (j := 2) (by decide)
        innerDefects innerSeparated S hSIsPatch hHanti2).1 hSos
      exact hinner
  · intro hlocal
    have hφanti1 := hφMonotone.2.1
    have hφanti2 := hφMonotone.2.2
    have houter1local : ∀ d ∈ outerDefects, AntitoneIn 1 d.configuration := by
      intro d hd
      exact hmsos_antitoneIn1 d.configuration (hlocal.1 d hd)
    have houter2local : ∀ d ∈ outerDefects, AntitoneIn 2 d.configuration := by
      intro d hd
      exact hmsos_antitoneIn2 d.configuration (hlocal.1 d hd)
    have hHanti1 := (axisDefectFamily_antitone_iff (i := 0) (j := 1) (by decide)
      outerDefects outerSeparated H hHpatch hφanti1).2
      houter1local
    have hHanti2 := (axisDefectFamily_antitone_iff (i := 0) (j := 2) (by decide)
      outerDefects outerSeparated H hHpatch hφanti2).2
      houter2local
    have hHmsos : IsHMSOSSurface H := by
      exact hmsos_of_antitoneIn1_2 (Classical.choose hHperiodic)
        H (Classical.choose_spec hHperiodic) hHanti1 hHanti2
    have hHanti2' := graph_antitoneIn2 H hHmsos.1
    have hinner2local : ∀ d ∈ innerDefects, AntitoneIn 2 d.configuration :=
      hlocal.2
    have hSanti := (axisDefectFamily_antitone_iff (i := 1) (j := 2) (by decide)
      innerDefects innerSeparated S hSIsPatch hHanti2').2 hinner2local
    exact ⟨hHmsos, hSanti⟩

/-- Every retained two-step history therefore satisfies the isolated-defect formulation of
admissibility (Definition 3.13 [`def:two-step-history`]). -/
theorem twoStepHistory_perDefectAdmissible {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφMonotone : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφMonotone) :
    TwoStepHistoryPerDefectAdmissible h := by
  exact (twoStepHistory_perDefectAdmissibility_iff φ hφMonotone
    h.outerDefects h.outerSeparated h.intermediate h.intermediatePeriodic
    h.intermediateIsPatch h.innerDefects h.innerSeparated h.finalSurface
    h.finalIsPatch).1 ⟨h.intermediateHmsos, h.finalSos⟩

end TiltedIsing.Impl.Sos

end
