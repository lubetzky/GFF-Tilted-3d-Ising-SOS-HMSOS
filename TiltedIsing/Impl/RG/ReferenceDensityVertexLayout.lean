-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTestedVertexCumulant
public import TiltedIsing.Impl.RG.ReferenceUVTorusSelections
import TiltedIsing.Impl.RG.ReferenceUVCumulantPositionIntegral
import Mathlib.Tactic

/-! # The product Haar law in the bare vertex layout -/

public section

open MeasureTheory Set
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Split the position vector into two positions per interaction and
one at each source, in the physical order plus then minus. -/
@[expose] def referenceDensityUnflattenVertices
    {G : Type*} {r m : ℕ} (z : Fin (2*r+m) → G)
    (i : Fin r ⊕ₗ Fin m) : ReferenceDensityVertexPositions G i := by
  change Fin r ⊕ Fin m at i
  cases i with
  | inl i => exact (z (referenceUV_barePair i 1), z (referenceUV_barePair i 0))
  | inr i => exact z (referenceUV_bareSource i)

private def barePositionEquiv (r m : ℕ) : ((Fin r × Fin 2) ⊕ Fin m) ≃ Fin (2*r+m) :=
  (Equiv.sumCongr (finProdFinEquiv.trans (finCongr (Nat.mul_comm r 2))) (Equiv.refl _)).trans
    finSumFinEquiv

private theorem barePositionEquiv_inl {r m : ℕ} (i : Fin r) (j : Fin 2) :
    barePositionEquiv r m (Sum.inl (i,j)) = referenceUV_barePair i j := by
  apply Fin.ext
  change j.val + 2 * i.val = 2 * i.val + j.val
  omega

private theorem barePositionEquiv_inr {r m : ℕ} (i : Fin m) :
    barePositionEquiv r m (Sum.inr i) = referenceUV_bareSource i := rfl

private def VertexSlot {r m : ℕ} : Fin r ⊕ₗ Fin m → Type :=
  Sum.elim (fun _ => Fin 2) (fun _ => Fin 1)

private instance {r m : ℕ} (i : Fin r ⊕ₗ Fin m) : Fintype (VertexSlot i) :=
  match i with
  | Sum.inl _ => inferInstanceAs (Fintype (Fin 2))
  | Sum.inr _ => inferInstanceAs (Fintype (Fin 1))

private def slotEquiv (r m : ℕ) : (Σ i : Fin r ⊕ₗ Fin m, VertexSlot i) ≃ Fin (2*r+m) :=
  (Equiv.sumSigmaDistrib VertexSlot).trans
    ((Equiv.sumCongr (Equiv.sigmaEquivProd (Fin r) (Fin 2))
      ((Equiv.sigmaEquivProd (Fin m) (Fin 1)).trans (Equiv.prodUnique _ _))).trans
        (barePositionEquiv r m))

private def vertexTuple {G : Type*} {r m : ℕ} (i : Fin r ⊕ₗ Fin m) :
    (VertexSlot i → G) → ReferenceDensityVertexPositions G i :=
  match i with
  | Sum.inl _ => fun x => (x (1 : Fin 2), x (0 : Fin 2))
  | Sum.inr _ => fun x => x (0 : Fin 1)

/-- Vertex grouping is measure preserving for independent Haar positions.
The interaction product law reads the positive chirality first. -/
theorem referenceDensityUnflattenVertices_measurePreserving
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [SigmaFinite μ] (r m : ℕ) :
    MeasurePreserving (referenceDensityUnflattenVertices (G := G) (r := r) (m := m))
      (Measure.pi (fun _ : Fin (2*r+m) => μ))
      (Measure.pi (referenceDensityVertexMeasure (r := r) (m := m) μ)) := by
  let I := Fin r ⊕ₗ Fin m
  let J : I → Type := VertexSlot
  let e := slotEquiv r m
  let e₁ := (MeasurableEquiv.piCongrLeft (fun _ : Fin (2*r+m) => G) e).symm
  let e₂ := MeasurableEquiv.piCurry (fun (i : I) (_ : J i) => G)
  let μ₁ := Measure.pi (fun _ : Fin (2*r+m) => μ)
  let μ₂ := Measure.pi (fun _ : Σ i : I, J i => μ)
  let μ₃ := Measure.pi (fun i : I => Measure.pi (fun _ : J i => μ))
  have h₁ : MeasurePreserving e₁ μ₁ μ₂ := (measurePreserving_piCongrLeft (fun _ => μ) e).symm
  have h₂ : MeasurePreserving e₂ μ₂ μ₃ := by
    have hs : MeasurePreserving e₂.symm μ₃ μ₂ :=
      referenceUV_measurePreserving_vertexFlatten (fun _ : Σ i : I, J i => μ)
    exact hs.symm
  have ht (i : I) : MeasurePreserving (vertexTuple (G := G) i)
      (Measure.pi (fun _ : J i => μ)) (referenceDensityVertexMeasure μ i) := by
    change Fin r ⊕ Fin m at i
    cases i with
    | inl i =>
      change MeasurePreserving (fun x : Fin 2 → G => (x 1, x 0))
        (Measure.pi (fun _ : Fin 2 => μ)) (μ.prod μ)
      exact (Measure.measurePreserving_swap (μ := μ) (ν := μ)).comp (measurePreserving_finTwoArrow μ)
    | inr i =>
      change MeasurePreserving (fun x : Fin 1 → G => x 0)
        (Measure.pi (fun _ : Fin 1 => μ)) μ
      exact measurePreserving_funUnique μ (Fin 1)
  have hu : Measurable (referenceDensityUnflattenVertices (G := G) (r := r) (m := m)) := by
    apply Measurable.of_eval
    intro i
    change Fin r ⊕ Fin m at i
    cases i with
    | inl i =>
      change Measurable (fun z : Fin (2*r+m) → G =>
        (z (referenceUV_barePair i 1), z (referenceUV_barePair i 0)))
      exact (measurable_pi_apply (referenceUV_barePair (q := m) i 1)).prodMk
        (measurable_pi_apply (referenceUV_barePair (q := m) i 0))
    | inr i =>
      change Measurable (fun z : Fin (2*r+m) → G => z (referenceUV_bareSource i))
      exact measurable_pi_apply (referenceUV_bareSource (r := r) i)
  refine MeasurePreserving.congr ((measurePreserving_pi _ _ ht).comp (h₂.comp h₁))
    hu ?_
  apply Filter.Eventually.of_forall
  intro z
  funext i
  change Fin r ⊕ Fin m at i
  cases i with
  | inl i =>
    change (z (barePositionEquiv r m (Sum.inl (i,1))),
      z (barePositionEquiv r m (Sum.inl (i,0)))) =
      (z (referenceUV_barePair i 1), z (referenceUV_barePair i 0))
    rw [barePositionEquiv_inl, barePositionEquiv_inl]
  | inr i =>
    change z (barePositionEquiv r m (Sum.inr i)) = z (referenceUV_bareSource i)
    rw [barePositionEquiv_inr]

end TiltedIsing.Impl.RG
