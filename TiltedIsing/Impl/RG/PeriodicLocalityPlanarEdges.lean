-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityPlanarHmsos

/-! # Direction-labelled incident edges of an embedded support

See the proof of Lemma 4.10 [`lem:periodic-locality`]: an embedded support identifies planar incident edges
with quotient edge orbits, retaining direction labels in the energy sum.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Axis of a lexicographically oriented square edge. It is used only
on the existing `incidentEdges` carrier. -/
def planarIncidentAxis (e : Square × Square) : Fin 2 :=
  if e.1.1 = e.2.1 then 1 else 0

/-- Canonical planar edges have positive unit direction. -/
theorem planarIncident_direction (S : Finset Square) {e : Square × Square}
    (he : e ∈ incidentEdges (S : Set Square) (by simp)) :
    e.2 = e.1 + quotientDirectionVector (planarIncidentAxis e) := by
  obtain ⟨hadj, _, hlex⟩ := (mem_incidentEdges_iff S e).mp he
  have hnat : ((e.1.1-e.2.1).natAbs : ℤ) + ((e.1.2-e.2.2).natAbs : ℤ) = 1 := by
    exact_mod_cast hadj
  unfold squareLexLT at hlex
  rcases hlex with hlt | ⟨heq, hlt⟩
  · have hne : e.1.1 ≠ e.2.1 := ne_of_lt hlt
    have h1 : ((e.1.1-e.2.1).natAbs : ℤ) = e.2.1-e.1.1 := by
      rw [show e.1.1-e.2.1 = -(e.2.1-e.1.1) by ring, Int.natAbs_neg,
        Int.natAbs_of_nonneg (by omega)]
    have h2 : (0 : ℤ) ≤ ((e.1.2-e.2.2).natAbs : ℤ) := by positivity
    have ha : (e.1.2-e.2.2).natAbs = 0 := by omega
    have hb : e.1.2-e.2.2 = 0 := by simpa using ha
    simp only [planarIncidentAxis, if_neg hne, quotientDirectionVector]
    ext <;> simp <;> omega
  · simp only [planarIncidentAxis, if_pos heq, quotientDirectionVector]
    have h1 : (e.1.1-e.2.1).natAbs = 0 := by simp [heq]
    have h2 : ((e.1.2-e.2.2).natAbs : ℤ) = e.2.2-e.1.2 := by
      rw [show e.1.2-e.2.2 = -(e.2.2-e.1.2) by ring, Int.natAbs_neg,
        Int.natAbs_of_nonneg (by omega)]
    ext <;> simp <;> omega

/-- Project a canonical planar edge with its direction label retained. -/
def projectPlanarIncident (Q : FiniteTransverseQuotient) (e : Square × Square) :
    QuotientEdgeOrbit Q := (QuotientAddGroup.mk e.1, planarIncidentAxis e)

/-- The projected edge touches the projected support. -/
theorem projectPlanarIncident_touches (Q : FiniteTransverseQuotient) (S : Finset Square)
    {e : Square × Square} (he : e ∈ incidentEdges (S : Set Square) (by simp)) :
    quotientEdgeTouchesSupport
      ((QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square))
      (projectPlanarIncident Q e) := by
  obtain ⟨_, ht, _⟩ := (mem_incidentEdges_iff S e).mp he
  change QuotientAddGroup.mk (s := Q.periods) e.1 ∈ _ ∨
    QuotientAddGroup.mk (s := Q.periods) e.1 +
      QuotientAddGroup.mk (quotientDirectionVector (planarIncidentAxis e)) ∈ _
  rcases ht with ht | ht
  · exact Or.inl ⟨e.1, ht, rfl⟩
  · right
    rw [← QuotientAddGroup.mk_add, ← planarIncident_direction S he]
    exact ⟨e.2, ht, rfl⟩

/-- An embedded chart never identifies two of its incident edge orbits. -/
theorem projectPlanarIncident_injOn (Q : FiniteTransverseQuotient) (S : Finset Square)
    (hS : EmbeddedSupportChart Q S) :
    Set.InjOn (projectPlanarIncident Q) (incidentEdges (S : Set Square) (by simp) : Set _) := by
  intro e he f hf hef
  have ht : e.1 = f.1 := hS (incidentEdges_endpoints_nbhd1 S he).1
    (incidentEdges_endpoints_nbhd1 S hf).1 (congrArg Prod.fst hef)
  have ha : planarIncidentAxis e = planarIncidentAxis f := congrArg Prod.snd hef
  exact Prod.ext ht (by rw [planarIncident_direction S he, planarIncident_direction S hf, ht, ha])

/-- Every incident quotient edge has a representative incident to the finite
lift, with no independent choice of its two endpoints. -/
theorem projectPlanarIncident_surjOn (Q : FiniteTransverseQuotient) (S : Finset Square) :
    Set.SurjOn (projectPlanarIncident Q) (incidentEdges (S : Set Square) (by simp) : Set _)
      {e | quotientEdgeTouchesSupport
        ((QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square)) e} := by
  rintro ⟨v,j⟩ he
  have hpos (x : Square) : SqAdj x (x+quotientDirectionVector j) ∧
      squareLexLT x (x+quotientDirectionVector j) ∧
      planarIncidentAxis (x,x+quotientDirectionVector j) = j := by
    fin_cases j <;> simp [SqAdj, squareLexLT, quotientDirectionVector, planarIncidentAxis]
  have build (x : Square) (ht : x ∈ S ∨ x+quotientDirectionVector j ∈ S)
      (hv : QuotientAddGroup.mk (s := Q.periods) x = v) :
      ∃ e ∈ (incidentEdges (S : Set Square) (by simp) : Set _),
        projectPlanarIncident Q e = (v,j) := by
    refine ⟨(x,x+quotientDirectionVector j), ?_, ?_⟩
    · exact (mem_incidentEdges_iff S _).mpr ⟨(hpos x).1, ht, (hpos x).2.1⟩
    · exact Prod.ext hv (hpos x).2.2
  rcases he with ⟨y,hy,he⟩ | ⟨y,hy,he⟩
  · exact build y (Or.inl hy) he
  · apply build (y-quotientDirectionVector j) (Or.inr (by simpa using hy))
    change QuotientAddGroup.mk (s := Q.periods) y =
      v+QuotientAddGroup.mk (quotientDirectionVector j) at he
    rw [QuotientAddGroup.mk_sub, he]
    abel

/-- Exact equivalence of the incident energy slots in an embedded chart. -/
def quotientPlanarIncidentEquiv (Q : FiniteTransverseQuotient) (S : Finset Square)
    (hS : EmbeddedSupportChart Q S) :
    {e : Square × Square // e ∈ incidentEdges (S : Set Square) (by simp)} ≃
    {e : QuotientEdgeOrbit Q // quotientEdgeTouchesSupport
      ((QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square)) e} :=
  Equiv.ofBijective (fun e => ⟨projectPlanarIncident Q e.val,
    projectPlanarIncident_touches Q S e.property⟩) ⟨by
      intro e f he
      apply Subtype.ext
      exact projectPlanarIncident_injOn Q S hS e.property f.property (congrArg Subtype.val he), by
      intro e
      obtain ⟨f,hf,hfe⟩ := projectPlanarIncident_surjOn Q S e.property
      exact ⟨⟨f,hf⟩, Subtype.ext hfe⟩⟩

end
end TiltedIsing.Impl.RG

