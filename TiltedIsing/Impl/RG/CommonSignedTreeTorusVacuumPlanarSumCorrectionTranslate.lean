-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumExpandedCorrectedLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionFixedHistory
import Mathlib.Tactic

/-! # Translation of the expanded absolute correction coefficients -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

private theorem vacuumPlanar_subword_map {k : ℕ} (e : SourceWord)
    (f : CoefficientRgEdge → CoefficientRgEdge) (owner : Fin e.length → Fin k) (i : Fin k) :
    subword (e.map f) (owner ∘ Fin.cast (List.length_map f)) i = (subword e owner i).map f := by
  unfold subword
  let P := List.ofFn (fun j => (owner j,e.get j))
  have hP :
      (List.ofFn fun j : Fin (e.map f).length =>
        ((owner ∘ Fin.cast (List.length_map f)) j,(e.map f).get j)) =
      P.map (Prod.map id f) := by
    apply List.ext_getElem
    · simp [P]
    · intro n hn hn'
      simp [P, List.getElem_ofFn, Fin.cast]
  rw [hP, List.filterMap_map, List.map_filterMap]
  apply congrArg (fun h => P.filterMap h)
  funext j
  by_cases hj : j.1 = i <;> simp [hj]

private theorem vacuumPlanarCorrectionDatumEnvelope_translate_of_children
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (g : JetLeg × Pt → JetLeg × Pt → ℂ)
    (K K' : (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (t : Pt) (hg : ∀ l b, g (l.1,l.2+t) (b.1,b.2+t) = g l b)
    (hK : ∀ i α x, ‖K' i α (fun j => x j+t)‖ = ‖K i α x‖)
    (α : Fin n → JetLeg) (x : Fin n → Pt) :
    vacuumPlanarCorrectionDatumEnvelope a g K' α (fun j => x j+t) =
      vacuumPlanarCorrectionDatumEnvelope a g K α x := by
  let shift : JetLeg × Pt ≃ JetLeg × Pt := Equiv.prodCongr (Equiv.refl _) (Equiv.addRight t)
  let J := (Fin (q+q) → JetLeg × Pt) × JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
  let H := Equiv.Perm (Fin n) × J
  let F : H ≃ H := Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) shift) (Equiv.refl _))
  let row (j : H) := ‖correctionAlternatingHistoryRow a g K' α (fun j => x j+t) j‖
  unfold vacuumPlanarCorrectionDatumEnvelope
  change (∑' j, row j) = _
  rw [← F.tsum_eq row]
  apply tsum_congr
  intro j
  unfold row correctionAlternatingHistoryRow
  simp only [norm_mul]
  let coeff := ‖(n.factorial : ℂ)⁻¹‖ * ‖(j.1.sign : ℂ)‖
  exact congrArg (coeff * ·)
    (vacuumPlanarCorrectionHistory_norm_translate_of_children a g K K' t hg hK
      (α ∘ j.1) (x ∘ j.1) j.2)

private theorem vacuumPlanarCorrectionColorEnvelope_norm_translate_of_children
    {p : Fin 2 → ℝ × ℝ} (gc : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (U V : Fin (r+1) → Raw)
    (t : Pt) (hU : ∀ i n α x, ‖V i n α (fun j => x j+t)‖ = ‖U i n α x‖)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    ‖vacuumPlanarCorrectionColorEnvelope gc d V n α (fun j => x j+t)‖ =
      ‖vacuumPlanarCorrectionColorEnvelope gc d U n α x‖ := by
  let D (Z : Fin (r+1) → Raw) (a : Fin d.external → JetLeg) (z : Fin d.external → Pt) : ℂ :=
    vacuumPlanarCorrectionDatumEnvelope d.family gc.value (sourceRGRawMaskedInput d.family d.mask Z) a z
  change ‖sourceRGRawSector (D V) n α (fun j => x j+t)‖ = ‖sourceRGRawSector (D U) n α x‖
  by_cases hn : n = d.external
  · subst n
    have hK i a z : ‖sourceRGRawMaskedInput d.family d.mask V i a (fun j => z j+t)‖ =
        ‖sourceRGRawMaskedInput d.family d.mask U i a z‖ := by
      unfold sourceRGRawMaskedInput
      split_ifs
      · exact hU i _ a z
      · rfl
    have hself (F : (Fin d.external → JetLeg) → (Fin d.external → Pt) → ℂ) (z : Fin d.external → Pt) :
        sourceRGRawSector F d.external α z = F α z := by
      unfold sourceRGRawSector
      rw [dite_eq_left (rfl : d.external = d.external)]
    rw [hself (D V) (fun j => x j+t), hself (D U) x]
    exact congrArg (fun z : ℝ => ‖(z : ℂ)‖)
      (vacuumPlanarCorrectionDatumEnvelope_translate_of_children d.family gc.value _ _ t (gc.translate t) hK α x)
  · have hz (F : (Fin d.external → JetLeg) → (Fin d.external → Pt) → ℂ) (z : Fin n → Pt) :
        sourceRGRawSector F n α z = 0 := by
      unfold sourceRGRawSector
      rw [dite_eq_right hn]
    rw [hz (D V) (fun j => x j+t), hz (D U) x]

private theorem vacuumPlanarAllocatedCorrectionEnvelope_translate
    {p : Fin 2 → ℝ × ℝ} (gc : JetKernelOneStepPairingData p) {r : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (E : SourceWord → Raw) (t : Pt) (f : CoefficientRgEdge → CoefficientRgEdge)
    (hE : ∀ u n α x, ‖E (u.map f) n α (fun j => x j+t)‖ = ‖E u n α x‖)
    (e : SourceWord) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    vacuumPlanarAllocatedCorrectionEnvelope gc d E (e.map f) n α (fun j => x j+t) =
      vacuumPlanarAllocatedCorrectionEnvelope gc d E e n α x := by
  unfold vacuumPlanarAllocatedCorrectionEnvelope
  apply congrArg (fun z : ℝ => _ * z)
  have hlen : (e.map f).length = e.length := List.length_map f
  rw [show ((e.map f).length.factorial : ℂ) = (e.length.factorial : ℂ) from congrArg
    (fun n : ℕ => (n.factorial : ℂ)) hlen]
  apply congrArg (fun z : ℝ => _ * z)
  let F : (Fin e.length → Fin (r+1)) ≃ (Fin (e.map f).length → Fin (r+1)) :=
    Equiv.arrowCongr (finCongr hlen.symm) (Equiv.refl _)
  symm
  apply Fintype.sum_equiv F
  intro owner
  have hWord (i : Fin (r+1)) : subword (e.map f) (F owner) i = (subword e owner i).map f :=
    vacuumPlanar_subword_map e f owner i
  simp only [hWord, List.length_map]
  apply congrArg (fun z : ℝ => _ * z)
  exact (vacuumPlanarCorrectionColorEnvelope_norm_translate_of_children gc d
    (fun i => E (subword e owner i)) (fun i => E ((subword e owner i).map f)) t
    (fun i => hE (subword e owner i)) n α x).symm

/-- Translation preserves every expanded absolute correction root. -/
theorem vacuumPlanarCorrectionRootEnvelope_translate_of_input
    {p : Fin 2 → ℝ × ℝ} (gc : JetKernelOneStepPairingData p) (E : SourceWord → Raw)
    (t : Pt) (f : CoefficientRgEdge → CoefficientRgEdge)
    (hE : ∀ u n α x, ‖E (u.map f) n α (fun j => x j+t)‖ = ‖E u n α x‖)
    (u : SourceWord) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) (i : OrderedFieldRoot) :
    vacuumPlanarCorrectionRootEnvelope gc E (u.map f) n α (fun j => x j+t) i =
      vacuumPlanarCorrectionRootEnvelope gc E u n α x i := by
  rcases i with _ | (d | ⟨r,d⟩)
  · exact hE _ _ _ _
  · exact vacuumPlanarAllocatedCorrectionEnvelope_translate gc d.datum E t f hE u n α x
  · exact vacuumPlanarAllocatedCorrectionEnvelope_translate gc d E t f hE u n α x

/-- The expanded coefficient envelope is invariant under simultaneous
translation of the original outgoing fields and the labelled sources.
Every inner history translates with the whole word before abs summation. -/
theorem vacuumPlanarCorrectedCoefficientEnvelope_translate_of_input
    {p : Fin 2 → ℝ × ℝ} (gc : JetKernelOneStepPairingData p) (E : SourceWord → Raw)
    (t : Pt) (f : CoefficientRgEdge → CoefficientRgEdge)
    (hE : ∀ u n α x, ‖E (u.map f) n α (fun j => x j+t)‖ = ‖E u n α x‖)
    (u : SourceWord) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    vacuumPlanarCorrectedCoefficientEnvelope gc E (u.map f) n α (fun j => x j+t) =
      vacuumPlanarCorrectedCoefficientEnvelope gc E u n α x := by
  unfold vacuumPlanarCorrectedCoefficientEnvelope
  congr 1
  exact tsum_congr (vacuumPlanarCorrectionRootEnvelope_translate_of_input gc E t f hE u n α x)

end TiltedIsing.Impl.RG.Packet3

