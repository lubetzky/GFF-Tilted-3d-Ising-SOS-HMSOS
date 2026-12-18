-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityPlanarFiberEquiv

/-! # HMSOS constraints in embedded support charts

The two additional transverse monotonicities in Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]; the proof of Lemma 4.10 [`lem:periodic-locality`] are local tests on neighboring covering cubes. Both tests
are retained in the planar–periodic state equivalence.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem collar_of_star (S : Finset Square) {x y : Square}
    (hx : x ∈ S) (hxy : y = x ∨ SqStarAdj y x) : y ∈ nbhd1 (S : Set Square) := by
  change sInf ((fun v => (sqStarDist y v : WithTop ℕ)) '' (S : Set Square)) ≤ 1
  apply (sInf_le (Set.mem_image_of_mem _ hx)).trans
  have hd : sqStarDist y x ≤ 1 := by
    rw [sqStarDist_eq_supDist]
    rcases hxy with rfl | hxy
    · simp
    · rw [hxy.2]
  exact_mod_cast hd

private theorem step_collar (S : Finset Square) (c : Cube) (i : Fin 3)
    (hc : squareOfCube c ∈ S ∨ squareOfCube (stepCube c i) ∈ S) :
    squareOfCube c ∈ nbhd1 (S : Set Square) ∧
      squareOfCube (stepCube c i) ∈ nbhd1 (S : Set Square) := by
  have hp := squareOfCube_step c i
  have hp' : squareOfCube c = squareOfCube (stepCube c i) ∨
      SqStarAdj (squareOfCube c) (squareOfCube (stepCube c i)) := by
    rcases hp with hp | hp
    · exact Or.inl hp.symm
    · exact Or.inr (show sqStarGraph.Adj _ _ from hp).symm
  rcases hc with hc | hc
  · exact ⟨support_mem_nbhd1 S hc, collar_of_star S hc hp⟩
  · exact ⟨collar_of_star S hc hp', support_mem_nbhd1 S hc⟩

/-- A periodic configuration inherits each coordinate monotonicity from
its finite support chart and the unchanged reference exterior. -/
theorem quotientPeriodic_antitone_of_chart (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (S : Finset Square)
    (σ τ : Cube → Bool) (hper : IsQuotientPeriodicConfig Q τ)
    (hagree : ∀ c, squareOfCube c ∈ nbhd1 (S : Set Square) → τ c = σ c)
    (hout : ∀ c, QuotientAddGroup.mk (s := Q.periods) (squareOfCube c) ∉
      (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square) → τ c = sosSpin h.val c)
    (i : Fin 3) (hσ : AntitoneIn i σ) (hbase : AntitoneIn i (sosSpin h.val)) :
    AntitoneIn i τ := by
  intro c
  by_cases hinside : ∃ q : Cube, (q = c ∨ q = stepCube c i) ∧
      QuotientAddGroup.mk (s := Q.periods) (squareOfCube q) ∈
        (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square)
  · obtain ⟨q, hq, y, hy, he⟩ := hinside
    have hp : squareOfCube q-y ∈ Q.periods :=
      QuotientAddGroup.eq_iff_sub_mem.mp he.symm
    let p : Q.periods := ⟨squareOfCube q-y, hp⟩
    let d : Cube := (c.1-p.val.1, c.2.1-p.val.2, c.2.2-Q.heightOffset p)
    have hd : quotientTranslateCube Q p d = c := by
      dsimp [quotientTranslateCube, d]
      ext <;> simp
    have hstep : quotientTranslateCube Q p (stepCube d i) = stepCube c i := by
      rw [← hd]
      fin_cases i <;> ext <;>
        simp [quotientTranslateCube, stepCube, setCubeCoord, cubeCoord] <;> ring
    have hdS : squareOfCube d ∈ S ∨ squareOfCube (stepCube d i) ∈ S := by
      rcases hq with rfl | rfl
      · left
        simpa [d, p, squareOfCube] using hy
      · right
        have hcoord : squareOfCube (stepCube d i) = y := by
          fin_cases i <;> ext <;>
            simp [d, p, squareOfCube, stepCube, setCubeCoord, cubeCoord] <;> ring
        rwa [hcoord]
    have hn := step_collar S d i hdS
    have h1 : τ c = σ d := (hd ▸ hper p d).trans (hagree d hn.1)
    have h2 : τ (stepCube c i) = σ (stepCube d i) :=
      (hstep ▸ hper p (stepCube d i)).trans (hagree _ hn.2)
    rw [h1, h2]
    exact hσ d
  · have hc : QuotientAddGroup.mk (s := Q.periods) (squareOfCube c) ∉
        (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square) :=
      fun hm => hinside ⟨c, Or.inl rfl, hm⟩
    have hs : QuotientAddGroup.mk (s := Q.periods) (squareOfCube (stepCube c i)) ∉
        (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square) :=
      fun hm => hinside ⟨stepCube c i, Or.inr rfl, hm⟩
    rw [hout c hc, hout _ hs]
    exact hbase c

/-- Periodization preserves both source HMSOS tests. -/
theorem planarPeriodicExtension_hmsos (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (S : Finset Square) (hS : EmbeddedSupportChart Q S)
    (σ : Cube → Bool) (hs : PlaneDiffSupport σ h.val = (S : Set Square))
    (hσ : HMSOSLocalMonotonicity σ) (hbase : HMSOSLocalMonotonicity (sosSpin h.val)) :
    HMSOSLocalMonotonicity (planarPeriodicExtension Q h S σ) := by
  have hp := planarPeriodicExtension_periodic Q h S σ
  have ha := planarPeriodicExtension_agrees Q h S hS σ hs
  have ho : ∀ c, QuotientAddGroup.mk (s := Q.periods) (squareOfCube c) ∉
      (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square) →
        planarPeriodicExtension Q h S σ c = sosSpin h.val c := by
    intro c hc
    exact dif_neg hc
  exact ⟨quotientPeriodic_antitone_of_chart Q h S σ _ hp ha ho 0 hσ.1 hbase.1,
    quotientPeriodic_antitone_of_chart Q h S σ _ hp ha ho 1 hσ.2 hbase.2⟩

/-- The embedded state correspondence restricts to the actual HMSOS fiber
states, retaining both local monotonicities in each direction. -/
def quotientPlanarHmsosFiberEquiv (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (S : Finset Square) (hS : EmbeddedSupportChart Q S)
    (hbase : HMSOSLocalMonotonicity (sosSpin h.val)) :
    {s : QuotientOneStepFiber Q h // quotientFiberDefectSupport Q h s =
      (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square) ∧
        HMSOSLocalMonotonicity s.val} ≃
    {σ : Cube → Bool // IsAdmissiblePreimage σ h.val ∧
      PlaneDiffSupport σ h.val = (S : Set Square) ∧ HMSOSLocalMonotonicity σ} where
  toFun s := ⟨replaceDefectExterior h.val S s.val.val,
    quotientFiber_planarIsolation_admissible Q h S hS s.val s.property.1,
    (defectSupport_eq_planeDiffSupport _ _
      (quotientFiber_planarIsolation_admissible Q h S hS s.val s.property.1)).symm.trans
        (quotientFiber_planarIsolation_support Q h S hS s.val s.property.1),
    quotientFiber_planarIsolation_hmsos Q h S hS s.val s.property.1 hbase s.property.2⟩
  invFun σ := ⟨planarPeriodicFiber Q h S hS σ.val σ.property.1 σ.property.2.1,
    planarPeriodicFiber_support Q h S hS σ.val σ.property.1 σ.property.2.1,
    planarPeriodicExtension_hmsos Q h S hS σ.val σ.property.2.1 σ.property.2.2 hbase⟩
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    exact planarPeriodicExtension_isolation Q h S s.val s.property.1
  right_inv σ := by
    apply Subtype.ext
    exact planarIsolation_extension Q h S hS σ.val σ.property.2.1

end
end TiltedIsing.Impl.RG

