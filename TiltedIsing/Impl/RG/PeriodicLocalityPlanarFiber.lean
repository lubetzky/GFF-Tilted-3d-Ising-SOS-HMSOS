-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityPlanarPaths

/-! # Genuine periodic states from embedded planar modifications

See the proof of Lemma 4.10 [`lem:periodic-locality`]: repeating a planar defect on an embedded support chart
preserves the full no-bubble condition and the charge in every column.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Every extended column is a height translate of one supported column,
or the unchanged graph column. -/
theorem planarPeriodicExtension_column (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (S : Finset Square) (σ : Cube → Bool) (x : Square) :
    column (planarPeriodicExtension Q h S σ) x =
      if hx : QuotientAddGroup.mk (s := Q.periods) x ∈
          (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square) then
        let y := supportChartRepresentative Q S ⟨_, hx⟩
        fun z => column σ y (z+h.val y-h.val x)
      else column (sosSpin h.val) x := by
  by_cases hx : QuotientAddGroup.mk (s := Q.periods) x ∈
      (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square)
  · funext z
    simp [column, fiber, setCubeCoord, planarPeriodicExtension, squareOfCube, hx]
  · funext z
    simp [column, fiber, setCubeCoord, planarPeriodicExtension, squareOfCube, hx]

/-- Relative-height replication preserves vertical ends. -/
theorem planarPeriodicExtension_ends (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (S : Finset Square) (σ : Cube → Bool)
    (hσ : HasVerticalEnds σ) : HasVerticalEnds (planarPeriodicExtension Q h S σ) := by
  intro x
  rw [planarPeriodicExtension_column]
  split_ifs with hx
  · let y := supportChartRepresentative Q S ⟨_, hx⟩
    change HasEnds (fun z => column σ y (z+h.val y-h.val x))
    obtain ⟨⟨L, hL⟩, ⟨R, hR⟩⟩ := hσ y
    refine ⟨⟨L-h.val y+h.val x, ?_⟩, ⟨R-h.val y+h.val x, ?_⟩⟩
    · intro z hz
      exact hL _ (by omega)
    · intro z hz
      exact hR _ (by omega)
  · exact sosSpin_hasVerticalEnds h.val x

/-- All prescribed charges are preserved by relative-height replication. -/
theorem planarPeriodicExtension_charge (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (S : Finset Square) (σ : Cube → Bool)
    (hσ : HasVerticalEnds σ) (hcharge : ∀ x, charge (column σ x) = h.val x) :
    ∀ x, charge (column (planarPeriodicExtension Q h S σ) x) = h.val x := by
  intro x
  rw [planarPeriodicExtension_column]
  split_ifs with hx
  · let y := supportChartRepresentative Q S ⟨_, hx⟩
    change charge (fun z => column σ y (z+h.val y-h.val x)) = h.val x
    have he : (fun z => column σ y (z+h.val y-h.val x)) =
        (fun z => column σ y (z-(h.val x-h.val y))) := by
      funext z
      congr 1
      omega
    rw [he, charge_shift _ (hσ y), hcharge]
    omega
  · exact charge_graphColumn (h.val x)

private theorem tail_of_column_eq (σ τ : Cube → Bool) (b : Bool) (x : Cube)
    (heq : ∀ z, σ (x.1, x.2.1, z) = τ (x.1, x.2.1, z)) :
    footprintPhaseTail σ b x → footprintPhaseTail τ b x := by
  cases b <;> simp only [footprintPhaseTail, Bool.false_eq_true, ite_false, ite_true]
  · rintro ⟨v, R, hx, hy, hz, ht⟩
    refine ⟨v, R, hx, hy, hz, ?_⟩
    intro z hz
    have he := heq z
    rw [hx, hy] at he
    exact he.symm.trans (ht z hz)
  · rintro ⟨v, L, hx, hy, hz, ht⟩
    refine ⟨v, L, hx, hy, hz, ?_⟩
    intro z hz
    have he := heq z
    rw [hx, hy] at he
    exact he.symm.trans (ht z hz)

/-- Repetition of an embedded finite modification preserves no-bubble.
Paths stay in a translated support until first exit; there they reach an
unchanged graph column. They are not allowed to jump between copies. -/
theorem planarPeriodicExtension_noBubble (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (S : Finset Square) (hS : EmbeddedSupportChart Q S)
    (σ : Cube → Bool) (hσ : PlaneNoBubble σ)
    (hs : PlaneDiffSupport σ h.val = (S : Set Square)) :
    PlaneNoBubble (planarPeriodicExtension Q h S σ) := by
  let τ := planarPeriodicExtension Q h S σ
  have hper : IsQuotientPeriodicConfig Q τ := planarPeriodicExtension_periodic Q h S σ
  have hagree := planarPeriodicExtension_agrees Q h S hS σ hs
  have hout : ∀ c, squareOfCube c ∉ S → σ c = sosSpin h.val c := by
    intro c hc
    apply eq_sosSpin_of_not_mem_diffSupport
    rwa [hs]
  have paths (b : Bool) (c : Cube) (hc : τ c = b) :
      ∃ d, footprintPhasePath τ b c d ∧ footprintPhaseTail τ b d := by
    by_cases hx : QuotientAddGroup.mk (s := Q.periods) (squareOfCube c) ∈
        (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square)
    · obtain ⟨y, hy, he⟩ := hx
      have hp : squareOfCube c-y ∈ Q.periods :=
        QuotientAddGroup.eq_iff_sub_mem.mp he.symm
      let p : Q.periods := ⟨squareOfCube c-y, hp⟩
      let d : Cube := (y.1, y.2, c.2.2-Q.heightOffset p)
      have hd : quotientTranslateCube Q p d = c := by
        dsimp [quotientTranslateCube, p, d, squareOfCube]
        ext <;> simp
      have hdS : squareOfCube d ∈ S := hy
      have hdc : τ d = b := (hper p d).symm.trans (hd ▸ hc)
      have hσd : σ d = b := (hagree d (support_mem_nbhd1 S hdS)).symm.trans hdc
      have hpath : ∃ e, footprintPhasePath σ b d e ∧ footprintPhaseTail σ b e := by
        cases b
        · exact hσ.2.2 d hσd
        · exact hσ.2.1 d hσd
      obtain ⟨e, hde, he⟩ := planarChart_phasePath_transfer σ τ h.val S hout
        (fun c hc => (hagree c hc).symm) b d hdS hpath
      refine ⟨quotientTranslateCube Q p e, ?_, quotientPeriodic_phaseTail_translate Q τ hper p b he⟩
      simpa only [hd] using quotientPeriodic_phasePath_translate Q τ hper p b hde
    · have hgraph : τ c = sosSpin h.val c := by
        exact dif_neg hx
      have htail : footprintPhaseTail (sosSpin h.val) b c := by
        have hh : sosSpin h.val c = b := hgraph.symm.trans hc
        cases b
        · exact sosSpin_vacantTail h.val hh
        · exact sosSpin_occupiedTail h.val hh
      refine ⟨c, .refl, tail_of_column_eq (sosSpin h.val) τ b c ?_ htail⟩
      intro z
      change sosSpin h.val (c.1, c.2.1, z) =
        planarPeriodicExtension Q h S σ (c.1, c.2.1, z)
      unfold planarPeriodicExtension
      have hx' : QuotientAddGroup.mk (s := Q.periods)
          (squareOfCube (c.1, c.2.1, z)) ∉
          (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square) := hx
      rw [dif_neg hx']
  exact ⟨planarPeriodicExtension_ends Q h S σ hσ.1, paths true, paths false⟩

/-- A finite planar preimage extends to an actual quotient one-step state. -/
def planarPeriodicFiber (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (S : Finset Square) (hS : EmbeddedSupportChart Q S)
    (σ : Cube → Bool) (hσ : IsAdmissiblePreimage σ h.val)
    (hs : PlaneDiffSupport σ h.val = (S : Set Square)) : QuotientOneStepFiber Q h :=
  ⟨planarPeriodicExtension Q h S σ, planarPeriodicExtension_periodic Q h S σ,
    planarPeriodicExtension_noBubble Q h S hS σ
      ((admissibleOneStep_iff_planeNoBubble σ).mp hσ.1).1 hs,
    planarPeriodicExtension_charge Q h S σ hσ.1.1 hσ.2⟩

end
end TiltedIsing.Impl.RG

