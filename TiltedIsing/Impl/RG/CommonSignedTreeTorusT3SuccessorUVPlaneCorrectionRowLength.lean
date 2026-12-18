-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneCorrectionNestedMass
import Mathlib.Tactic

/-! # Lengths on the original masked plane correction rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann
open scoped ENNReal

private theorem emptyWord_subword {r : ℕ} (f : Fin ([] : SourceWord).length → Fin r)
    (i : Fin r) : subword [] f i = [] := rfl

/-- An accepted mask retains the raw child at exactly its original query. -/
theorem planeVertexChild_eq_of_mask {r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n)}
    {S : Finset (Fin (q+q) → JetLeg × Pt)}
    (mask : (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (R : PhysicalT3PlaneCoefficientRows) (α : Fin n → JetLeg) (x : Fin n → Pt)
    (v : PhysicalT3ProductionVertex a [] S) (i : Fin (r+1))
    (h : mask i (Prod.fst ∘ physicalT3PlaneChildWord α x v i)) :
    physicalT3PlaneVertexChild mask (fun _ => R) α x v i =
      R [] (a.words i).length (Prod.fst ∘ physicalT3PlaneChildWord α x v i)
        (Prod.snd ∘ physicalT3PlaneChildWord α x v i) := by
  simp only [physicalT3PlaneVertexChild, ite_eq_left h, emptyWord_subword]

private theorem planeVertexChild_eq_empty_of_mask_false {r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n)}
    {S : Finset (Fin (q+q) → JetLeg × Pt)}
    (mask : (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (R : PhysicalT3PlaneCoefficientRows) (α : Fin n → JetLeg) (x : Fin n → Pt)
    (v : PhysicalT3ProductionVertex a [] S) (i : Fin (r+1))
    (h : ¬mask i (Prod.fst ∘ physicalT3PlaneChildWord α x v i)) :
    physicalT3PlaneVertexChild mask (fun _ => R) α x v i = PhysicalT3PlaneRows.empty := by
  simp only [physicalT3PlaneVertexChild, ite_eq_right h]
  rfl

private theorem planeRows_amplitude_cast {R T : PhysicalT3PlaneRows} (h : R = T)
    (j : R.Index) : T.amplitude (cast (congrArg PhysicalT3PlaneRows.Index h) j) = R.amplitude j := by
  cases h
  rfl

/-- The length of a correction row is the sum of the lengths of its
original children and the lengths of its selected contraction lines. -/
@[expose] noncomputable def physicalT3PlaneCorrectionRowLength {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (S : Finset (Fin (q+q) → JetLeg × Pt))
    (mask : (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (R : PhysicalT3PlaneCoefficientRows)
    (L : ∀ (m : ℕ) (b : Fin m → JetLeg) (y : Fin m → Pt), (R [] m b y).Index → ℝ)
    (α : Fin n → JetLeg) (x : Fin n → Pt)
    (j : (physicalT3PlaneVertexRows a [] S mask g (fun _ => R) α x).Index) : ℝ :=
  (∑ i, let y := physicalT3PlaneChildWord α x j.1 i
        if h : mask i (Prod.fst ∘ y) then
          L _ (Prod.fst ∘ y) (Prod.snd ∘ y)
            (cast (congrArg PhysicalT3PlaneRows.Index
              (planeVertexChild_eq_of_mask mask R α x j.1 i h)) (j.2 i))
        else 0) + physicalT3PlaneVertexSelectedLength j.1

/-- At each original vertex the masks either leave the entire dependent
product of child addresses, or make that product empty. -/
theorem physicalT3PlaneCorrectionRow_reservedMass_eq {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (S : Finset (Fin (q+q) → JetLeg × Pt))
    (mask : (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (R : PhysicalT3PlaneCoefficientRows)
    (L : ∀ (m : ℕ) (b : Fin m → JetLeg) (y : Fin m → Pt), (R [] m b y).Index → ℝ)
    (α : Fin n → JetLeg) (x : Fin n → Pt) (s c : ℝ) :
    let rows := physicalT3PlaneVertexRows a [] S mask g (fun _ => R) α x
    let word (v : PhysicalT3ProductionVertex a [] S) (i : Fin (r+1)) :=
      physicalT3PlaneChildWord α x v i
    let raw (v : PhysicalT3ProductionVertex a [] S) (i : Fin (r+1)) :=
      R [] (a.words i).length (Prod.fst ∘ word v i) (Prod.snd ∘ word v i)
    letI rawFinite v i : Fintype (raw v i).Index := (raw v i).finite
    rows.reservedMass (physicalT3PlaneCorrectionRowLength a S mask g R L α x) s c =
      ∑ v : PhysicalT3ProductionVertex a [] S,
        if ∀ i, mask i (Prod.fst ∘ word v i) then
          ∑ j : (i : Fin (r+1)) → (raw v i).Index,
            ENNReal.ofReal (Real.exp (c * Real.sqrt (s *
              ((∑ i, L _ (Prod.fst ∘ word v i) (Prod.snd ∘ word v i) (j i)) +
                physicalT3PlaneVertexSelectedLength v)))) *
              ‖physicalT3PlaneVertexFactor g v * ∏ i, (raw v i).amplitude (j i)‖ₑ
        else 0 := by
  intro rows word raw
  let rawFinite v i : Fintype (raw v i).Index := (raw v i).finite
  let V := PhysicalT3ProductionVertex a [] S
  let child (v : V) (i : Fin (r+1)) := physicalT3PlaneVertexChild mask (fun _ => R) α x v i
  letI childFinite (v : V) (i : Fin (r+1)) : Fintype (child v i).Index := (child v i).finite
  let I := Σ v : V, (i : Fin (r+1)) → (child v i).Index
  let f (j : I) := ENNReal.ofReal (Real.exp (c * Real.sqrt (s *
    physicalT3PlaneCorrectionRowLength a S mask g R L α x j))) * ‖rows.amplitude j‖ₑ
  change (∑ j ∈ @Finset.univ I rows.finite, f j) = _
  rw [show @Finset.univ I rows.finite = (Finset.univ : Finset I) from
    congrArg (@Finset.univ I) (Subsingleton.elim _ _), Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hm : ∀ i, mask i (Prod.fst ∘ word v i)
  · rw [ite_eq_left hm]
    let he (i : Fin (r+1)) : child v i = raw v i := planeVertexChild_eq_of_mask mask R α x v i (hm i)
    let e : ((i : Fin (r+1)) → (child v i).Index) ≃ ((i : Fin (r+1)) → (raw v i).Index) :=
      Equiv.piCongrRight fun i => Equiv.cast (congrArg PhysicalT3PlaneRows.Index (he i))
    apply Fintype.sum_equiv e
    intro j
    have hcast (i : Fin (r+1)) :
        (e j) i = cast (congrArg PhysicalT3PlaneRows.Index (he i)) (j i) := rfl
    have hlength :
        physicalT3PlaneCorrectionRowLength a S mask g R L α x ⟨v,j⟩ =
          (∑ i, L _ (Prod.fst ∘ word v i) (Prod.snd ∘ word v i) ((e j) i)) +
            physicalT3PlaneVertexSelectedLength v := by
      unfold physicalT3PlaneCorrectionRowLength
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [hcast]
      exact dif_pos (hm i)
    change ENNReal.ofReal (Real.exp (c * Real.sqrt (s *
      physicalT3PlaneCorrectionRowLength a S mask g R L α x ⟨v,j⟩))) *
        ‖physicalT3PlaneVertexFactor g v * ∏ i, (child v i).amplitude (j i)‖ₑ = _
    have hp : (∏ i, (child v i).amplitude (j i)) = ∏ i, (raw v i).amplitude ((e j) i) := by
      apply Finset.prod_congr rfl
      intro i _
      exact (planeRows_amplitude_cast (he i) (j i)).symm
    rw [hlength, hp]
  · rw [ite_eq_right hm]
    obtain ⟨i, hi⟩ := not_forall.mp hm
    let he : child v i = PhysicalT3PlaneRows.empty :=
      planeVertexChild_eq_empty_of_mask_false mask R α x v i hi
    let : IsEmpty ((i : Fin (r+1)) → (child v i).Index) :=
      ⟨fun j => (cast (congrArg PhysicalT3PlaneRows.Index he) (j i) : PEmpty).elim⟩
    exact Finset.sum_of_isEmpty _

end TiltedIsing.Impl.RG.Packet3
