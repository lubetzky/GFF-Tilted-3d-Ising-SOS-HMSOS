-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.QuotientLocalCount

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- The finite set of direction-labelled quotient edge orbits incident to a finite defect set.
An edge orbit is retained with its positive direction label, so short periods can produce loops
without merging the two endpoint incidences (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
noncomputable def quotientIncidentEdgeOrbits (Q : FiniteTransverseQuotient)
    (D : Finset (TransverseQuotientSites Q)) : Finset (QuotientEdgeOrbit Q) := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  exact Finset.univ.filter (fun e => quotientEdgeTouchesSupport (D : Set _) e)

/-- Square and incident-edge multiplicity slots on the quotient. -/
abbrev QuotientDiagramSlot (Q : FiniteTransverseQuotient)
    (D : Finset (TransverseQuotientSites Q)) :=
  Sum D {e : QuotientEdgeOrbit Q // e ∈ quotientIncidentEdgeOrbits Q D}

noncomputable instance quotientDiagramSlotFintype (Q : FiniteTransverseQuotient)
    (D : Finset (TransverseQuotientSites Q)) : Fintype (QuotientDiagramSlot Q D) := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  letI : Fintype (QuotientEdgeOrbit Q) := inferInstance
  letI : Fintype {e : QuotientEdgeOrbit Q // e ∈ quotientIncidentEdgeOrbits Q D} :=
    Finset.Subtype.fintype (quotientIncidentEdgeOrbits Q D)
  exact inferInstance

noncomputable instance quotientDiagramSlotDecidableEq (Q : FiniteTransverseQuotient)
    (D : Finset (TransverseQuotientSites Q)) : DecidableEq (QuotientDiagramSlot Q D) :=
  Classical.decEq _

/-- All quotient multiplicity assignments with total `E/2`. -/
abbrev QuotientDiagramAssignments (Q : FiniteTransverseQuotient)
    (D : Finset (TransverseQuotientSites Q)) (E : ℕ) :=
  {f : QuotientDiagramSlot Q D →₀ ℕ //
    f ∈ (Finset.univ : Finset (QuotientDiagramSlot Q D)).finsuppAntidiag (E / 2)}

/-- Each quotient defect square has four incident direction-labelled edge orbits, counted with
multiplicity before the quotient identifies any of them. -/
private def quotientEdgeFromDefectDirection (Q : FiniteTransverseQuotient)
    (x : TransverseQuotientSites Q) (i : Fin 4) : QuotientEdgeOrbit Q := by
  classical
  if hi : i.val = 0 then exact (x, 0)
  else if hi : i.val = 1 then exact (x, 1)
  else if hi : i.val = 2 then
    exact (x - QuotientAddGroup.mk (1, 0), 0)
  else exact (x - QuotientAddGroup.mk (0, 1), 1)

private theorem quotientEdgeFromDefectDirection_touches (Q : FiniteTransverseQuotient)
    (x : TransverseQuotientSites Q) (i : Fin 4) :
    quotientEdgeTouchesSupport ({x} : Set (TransverseQuotientSites Q))
      (quotientEdgeFromDefectDirection Q x i) := by
  classical
  unfold quotientEdgeTouchesSupport quotientEdgeFromDefectDirection
  split_ifs with h0 h1 h2
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)
  · right
    change (x - QuotientAddGroup.mk (1, 0)) + QuotientAddGroup.mk (1, 0) = x
    simp
  · right
    change (x - QuotientAddGroup.mk (0, 1)) + QuotientAddGroup.mk (0, 1) = x
    simp

/-- The quotient incident-edge set has at most four slots per defect square. The map from
square-direction incidences is onto even when a period identifies endpoints or directions. -/
theorem quotientIncidentEdgeOrbits_card_le (Q : FiniteTransverseQuotient)
    (D : Finset (TransverseQuotientSites Q)) :
    (quotientIncidentEdgeOrbits Q D).card ≤ 4 * D.card := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  let S : Finset (QuotientEdgeOrbit Q) :=
    (D.product Finset.univ).image fun p => quotientEdgeFromDefectDirection Q p.1 p.2
  have hSsub : S ⊆ quotientIncidentEdgeOrbits Q D := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hx, hi⟩ := Finset.mem_product.mp hp
    simp only [quotientIncidentEdgeOrbits, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases quotientEdgeFromDefectDirection_touches Q p.1 p.2 with ht | hh
    · have htail : (quotientEdgeFromDefectDirection Q p.1 p.2).1 = p.1 := by
        simpa using ht
      exact Or.inl (by simpa [htail] using hx)
    · have hhead : quotientEdgeHead (quotientEdgeFromDefectDirection Q p.1 p.2) = p.1 := by
        simpa using hh
      exact Or.inr (by simpa [hhead] using hx)
  have hcover : quotientIncidentEdgeOrbits Q D ⊆ S := by
    intro e he
    simp only [quotientIncidentEdgeOrbits, Finset.mem_filter, Finset.mem_univ, true_and]
      at he
    rcases he with htail | hhead
    · rcases e with ⟨v, axis⟩
      fin_cases axis
      · refine Finset.mem_image.mpr ⟨(v, ⟨0, by decide⟩), ?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨htail, Finset.mem_univ _⟩
        · simp [S, quotientEdgeFromDefectDirection]
      · refine Finset.mem_image.mpr ⟨(v, ⟨1, by decide⟩), ?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨htail, Finset.mem_univ _⟩
        · simp [S, quotientEdgeFromDefectDirection]
    · rcases e with ⟨v, axis⟩
      fin_cases axis
      · let x := quotientEdgeHead (v, 0)
        refine Finset.mem_image.mpr ⟨(x, ⟨2, by decide⟩), ?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨hhead, Finset.mem_univ _⟩
        · simp [S, quotientEdgeFromDefectDirection, x, quotientEdgeHead,
            quotientDirectionVector]
      · let x := quotientEdgeHead (v, 1)
        refine Finset.mem_image.mpr ⟨(x, ⟨3, by decide⟩), ?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨hhead, Finset.mem_univ _⟩
        · simp [S, quotientEdgeFromDefectDirection, x, quotientEdgeHead,
            quotientDirectionVector]
  have heq : quotientIncidentEdgeOrbits Q D = S := Finset.Subset.antisymm hcover hSsub
  rw [heq]
  calc
    _ ≤ (D.product Finset.univ).card := Finset.card_image_le
    _ = D.card * 4 := by simp
    _ = 4 * D.card := by omega

/-- The quotient multiplicity slots consist of one dot slot per defect square and at most four
incident edge slots per square (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotientDiagramSlot_card_le (Q : FiniteTransverseQuotient)
    (D : Finset (TransverseQuotientSites Q)) :
    Fintype.card (QuotientDiagramSlot Q D) ≤ 5 * D.card := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  letI : Fintype {e : QuotientEdgeOrbit Q // e ∈ quotientIncidentEdgeOrbits Q D} :=
    Fintype.ofFinite _
  simp only [QuotientDiagramSlot, Fintype.card_sum, Fintype.card_coe]
  have h := quotientIncidentEdgeOrbits_card_le Q D
  omega

/-- The quotient multiplicity code stores half the dot excess on defect classes and the minimum
opposing-arrow count on incident direction-labelled edges. -/
noncomputable def quotientDiagramMultiplicityCode (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q))
    (σ : QuotientOneStepFiber Q h) :=
  ((fun x : D => (dots σ.1 (quotientSiteRepresentative Q x.1) - 1) / 2),
   (fun e : {e : QuotientEdgeOrbit Q // e ∈ quotientIncidentEdgeOrbits Q D} =>
      arrMin σ.1 (quotientEdgeLift Q e.1)))

/-- The slots of a quotient modification sum to exactly half of its edge-orbit excess. -/
theorem quotientDiagramMultiplicityCode_total (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q))
    (σ : QuotientOneStepFiber Q h) (hD : quotientFiberDefectSupport Q h σ = (D : Set _)) :
    (∑ x ∈ D, (dots σ.1 (quotientSiteRepresentative Q x) - 1) / 2) +
      ∑ e ∈ quotientIncidentEdgeOrbits Q D, arrMin σ.1 (quotientEdgeLift Q e) =
        quotientFiberExcess Q h σ / 2 := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  let halfDot : TransverseQuotientSites Q → ℕ := fun x =>
    (dots σ.1 (quotientSiteRepresentative Q x) - 1) / 2
  let edgeMin : QuotientEdgeOrbit Q → ℕ := fun e => arrMin σ.1 (quotientEdgeLift Q e)
  have hdotEven (x : TransverseQuotientSites Q) (hx : x ∈ D) :
      Even (dots σ.1 (quotientSiteRepresentative Q x) - 1) := by
    have hodd := dots_odd σ.1
      (quotientFiber_admissibleOneStep Q h σ) (quotientSiteRepresentative Q x)
    rcases hodd with ⟨k, hk⟩
    exact ⟨k, by rw [hk]; omega⟩
  have hdotHalf (x : TransverseQuotientSites Q) (hx : x ∈ D) :
      dots σ.1 (quotientSiteRepresentative Q x) - 1 = 2 * halfDot x := by
    rcases hdotEven x hx with ⟨k, hk⟩
    dsimp [halfDot]
    rw [hk]
    have hdiv : (k + k) / 2 = k := by omega
    rw [hdiv]
    omega
  have hsumDots :
      (∑ x ∈ D, (dots σ.1 (quotientSiteRepresentative Q x) - 1)) =
        2 * (∑ x ∈ D, halfDot x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    exact hdotHalf x hx
  have hsumEdges :
      (∑ e ∈ quotientIncidentEdgeOrbits Q D, edgeMin e) =
        ∑ e : QuotientEdgeOrbit Q,
          if quotientEdgeTouchesSupport (D : Set _) e then edgeMin e else 0 := by
    simp only [quotientIncidentEdgeOrbits]
    rw [Finset.sum_filter]
  have hdotSetSum :
      (∑ x : TransverseQuotientSites Q,
        if x ∈ quotientFiberDefectSupport Q h σ then
          dots σ.1 (quotientSiteRepresentative Q x) - 1 else 0) =
        ∑ x ∈ D, (dots σ.1 (quotientSiteRepresentative Q x) - 1) := by
    rw [hD]
    classical
    let f : TransverseQuotientSites Q → ℕ :=
      fun x => dots σ.1 (quotientSiteRepresentative Q x) - 1
    calc
      _ = ∑ x, if x ∈ D then f x else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        by_cases hmem : x ∈ D
        · have hmemSet : x ∈ (D : Set _) := by simpa using hmem
          simp [hmem, hmemSet, f]
        · have hmemSet : x ∉ (D : Set _) := by simpa using hmem
          simp [hmem, hmemSet, f]
      _ = ∑ x ∈ D, f x := Finset.sum_ite_mem_eq D f
  have hE : quotientFiberExcess Q h σ =
      (∑ x ∈ D, (dots σ.1 (quotientSiteRepresentative Q x) - 1)) +
        2 * (∑ e ∈ quotientIncidentEdgeOrbits Q D, edgeMin e) := by
    unfold quotientFiberExcess quotientPreimageExcessOn
    rw [hdotSetSum, hD, ← hsumEdges]
  rw [hsumDots] at hE
  have hdouble : quotientFiberExcess Q h σ =
      2 * ((∑ x ∈ D, halfDot x) +
        ∑ e ∈ quotientIncidentEdgeOrbits Q D, edgeMin e) := by
    rw [hE]
    ring
  rw [hdouble]
  change (∑ x ∈ D, halfDot x) +
    ∑ e ∈ quotientIncidentEdgeOrbits Q D, edgeMin e =
      (2 * ((∑ x ∈ D, halfDot x) +
        ∑ e ∈ quotientIncidentEdgeOrbits Q D, edgeMin e)) / 2
  exact (Nat.mul_div_cancel_left _ (n := 2) (by decide)).symm

/-- A quotient preimage's exact multiplicity allocation in the `E/2` antidiagonal. -/
noncomputable def quotientDiagramAssignment (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)) (E : ℕ)
    (s : QuotientDefectPreimages Q h (D : Set _) E) : QuotientDiagramAssignments Q D E := by
  classical
  letI : Fintype {e : QuotientEdgeOrbit Q // e ∈ quotientIncidentEdgeOrbits Q D} :=
    Finset.Subtype.fintype (quotientIncidentEdgeOrbits Q D)
  let f : QuotientDiagramSlot Q D → ℕ := Sum.elim
    (quotientDiagramMultiplicityCode Q h D s.1).1
    (quotientDiagramMultiplicityCode Q h D s.1).2
  refine ⟨Finsupp.equivFunOnFinite.symm f,
    Finset.mem_finsuppAntidiag.mpr ⟨?_, by simp⟩⟩
  have htotal := quotientDiagramMultiplicityCode_total Q h D s.1 s.2.1
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply,
    Fintype.sum_sum_type, f, Sum.elim_inl, Sum.elim_inr,
    quotientDiagramMultiplicityCode]
  have hdotSum :
      (∑ x : D, (dots s.1.1 (quotientSiteRepresentative Q x.1) - 1) / 2) =
        ∑ x ∈ D, (dots s.1.1 (quotientSiteRepresentative Q x) - 1) / 2 := by
    simpa using (Finset.sum_coe_sort D
      (fun x => (dots s.1.1 (quotientSiteRepresentative Q x) - 1) / 2))
  have hedgeSum :
      (∑ e : {e : QuotientEdgeOrbit Q // e ∈ quotientIncidentEdgeOrbits Q D},
        arrMin s.1.1 (quotientEdgeLift Q e.1)) =
        ∑ e ∈ quotientIncidentEdgeOrbits Q D,
          arrMin s.1.1 (quotientEdgeLift Q e) := by
    simpa using (Finset.sum_coe_sort (quotientIncidentEdgeOrbits Q D)
      (fun e => arrMin s.1.1 (quotientEdgeLift Q e))
      )
  rw [hdotSum, hedgeSum]
  exact htotal.trans (congrArg (fun n : ℕ => n / 2) s.2.2)

/-- Stars and bars gives the source's `2^(3E)` multiplicity bound on every finite quotient.
The slot estimate counts geometric edge orbits rather than collapsing loops or parallels. -/
theorem quotientDiagramAssignments_card_le (Q : FiniteTransverseQuotient)
    (D : Finset (TransverseQuotientSites Q)) (E : ℕ) (hE : 2 * D.card ≤ E) :
    Fintype.card (QuotientDiagramAssignments Q D E) ≤ 2 ^ (3 * E) := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  letI : Fintype {e : QuotientEdgeOrbit Q // e ∈ quotientIncidentEdgeOrbits Q D} :=
    Fintype.ofFinite _
  rw [Fintype.card_coe]
  exact diagramAssignment_count_le (α := QuotientDiagramSlot Q D)
    (slots := Finset.univ) D.card E (by
      simpa using quotientDiagramSlot_card_le Q D) hE

end TiltedIsing.Impl.Tetris

end
