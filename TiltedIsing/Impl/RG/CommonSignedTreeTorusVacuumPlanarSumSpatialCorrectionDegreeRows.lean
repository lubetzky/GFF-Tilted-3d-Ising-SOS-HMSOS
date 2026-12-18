-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionIndex
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionOutput
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionCutoff
import Mathlib.Tactic

/-! # The labelled positive correction order on the raw kernel carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped FirstSourceGaussianBanach

/-- The positive-degree coefficients of one connected correction order
at the original labelled source subword. -/
@[expose] noncomputable def vacuumPlanarSpatial_correctionOrderRaw
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (K : SourceWord → Raw) (w : SourceWord) (r : ℕ) : Raw :=
  fun n α x => ((r+1).factorial : ℂ)⁻¹ *
    ∑' d : JetKernelOneStepColorDatum (r+1),
      allocate w K (fun U => sourceRGRawColorContraction g (r+1) d U n α x)

/-- At one connected order, the actual positive correction logarithm
has exactly the polynomial of the corresponding canonical raw order.
The complete input cutoff uses coefficientwise vanishing, and the
retained cutoff uses only the exterior dimension of the section. -/
theorem vacuumPlanarSpatial_orderTaylor_eq_correctionOrderRaw_of_cutoff
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {m : ℕ} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V) (r : ℕ)
    (hcut : Fintype.card (JetLeg × V) ≤ 2*cut)
    (e : SourceWord) (f : A → Raw) (x₀ : A) (direction : CoefficientRgEdge → A)
    (hf : ∀ n α x, AnalyticAt ℂ (fun t => f t n α x) x₀) :
    let T := vacuumPlanarSpatialTaylorInput f direction x₀
    let K := vacuumPlanarSpatialRestrict V T
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)
    let E := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)).toLinearMap
    let F (t : A) := vacuumPlanarSpatial_positivePart m
      (firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries E (vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (f t)))
        (r+1))
    (∀ w n (α : Fin n → JetLeg) (x : Fin n → Pt), 2*cut < n → K w n α x = 0) →
    (e.length.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ e.length F x₀ (direction ∘ e.get) =
      vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (vacuumPlanarSpatial_correctionOrderRaw g K e r) := by
  classical
  intro T K C E F hK
  let J := VacuumPlanarSpatialBoundedColorIndex r cut
  let B := {d : JetKernelOneStepColorDatum (r+1) // ∀ i, d.degree i+2 ≤ 2*cut}
  let row (d : JetKernelOneStepColorDatum (r+1)) : Raw :=
    fun n α x => allocate e K (fun Q => sourceRGRawColorContraction g (r+1) d Q n α x)
  let P := vacuumPlanarSpatial_rawPolynomial V (2*cut) ix
  let fac := ((r+1).factorial : ℂ)⁻¹
  have hRow (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
      (∑ i : J, row (vacuumPlanarSpatial_boundedColorDatum i) n α x) =
        ∑' d : JetKernelOneStepColorDatum (r+1), row d n α x := by
    let o := vacuumPlanarSpatial_boundedColorEquiv r cut
    let boundedColorDatumFintype : Fintype B := Fintype.ofEquiv J o
    calc
      _ = ∑ i : J, row (o i).val n α x := by
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun d => row d n α x)
          (vacuumPlanarSpatial_boundedColorEquiv_apply i).symm
      _ = ∑ d : B, row d.val n α x :=
        o.sum_comp (fun d => row d.val n α x)
      _ = _ := by
        have hsupport : Function.support (fun d => row d n α x) ⊆
            {d | ∀ i, d.degree i+2 ≤ 2*cut} := by
          intro d hd
          change ∀ i, d.degree i+2 ≤ 2*cut
          by_contra! h
          exact hd (vacuumPlanarSpatial_allocatedColor_eq_zero_of_cutoff g d K e
            (2*cut) h.choose h.choose_spec hK n α x)
        have hFin : (∑' d : B, row d.val n α x) = ∑ d : B, row d.val n α x :=
          @tsum_fintype ℂ B _ _ (SummationFilter.unconditional B) _ boundedColorDatumFintype _
        exact hFin.symm.trans (tsum_subtype_eq_of_support_subset hsupport)
  have hd (d : JetKernelOneStepColorDatum (r+1)) (n : ℕ) (α : Fin n → JetLeg)
      (x : Fin n → Pt) (hn : n ≠ d.external) : row d n α x = 0 := by
    have hz (U : Fin (r+1) → Raw) :
        sourceRGRawColorContraction g (r+1) d U n α x = 0 := by
      change (if h : n = d.external then _ else 0) = 0
      exact dite_eq_right hn
    simp only [row, allocate, hz, mul_zero, Finset.sum_const_zero]
  have he := vacuumPlanarSpatial_correctionOrder_taylor_eq_boundedRows g V cut ix r e f x₀
    direction hf
  refine he.trans ?_
  have hp (d : JetKernelOneStepColorDatum (r+1)) :
      P (row d) = (d.external.factorial : ℂ)⁻¹ •
        ∑ α : Fin d.external → JetLeg, ∑ x : Fin d.external → V,
          row d d.external α (Subtype.val ∘ x) •
            ExteriorAlgebra.ιMulti ℂ d.external
              (fun j => vacuumPlanarSpatial_jetGenerator ix (α j,x j)) :=
    vacuumPlanarSpatial_rawPolynomial_eq_singleDegree V (2*cut) ix hcut
      (row d) d.external d.nonconstant d.external_even (hd d)
  have hTerm (i : J) :
      let a := vacuumPlanarSpatial_boundedColorDatum i
      (a.external.factorial : ℂ)⁻¹ •
        (∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → V,
          allocate e T (fun Q => sourceRGRawColorContraction g (r+1) a
            (fun j => vacuumPlanarSpatialRestrict V (fun _ => Q j) [])
            a.external α (Subtype.val ∘ x)) •
          ExteriorAlgebra.ιMulti ℂ a.external (fun j => vacuumPlanarSpatial_jetGenerator ix (α j,x j))) =
        P (row a) :=
    (hp (vacuumPlanarSpatial_boundedColorDatum i)).symm
  change fac • (∑ i : J, _) = P (vacuumPlanarSpatial_correctionOrderRaw g K e r)
  refine (congrArg (fun Z : Algebra m => fac • Z)
    (Finset.sum_congr rfl (fun i _ => hTerm i))).trans ?_
  unfold P vacuumPlanarSpatial_rawPolynomial
  rw [Finset.sum_comm, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  let n := a.1.val
  let α := fun j => (a.2 j).1
  let x := fun j => (a.2 j).2.val
  rw [← Finset.sum_smul, ← Finset.mul_sum, hRow n α x, smul_smul]
  unfold vacuumPlanarSpatial_correctionOrderRaw
  rw [mul_left_comm fac]

end TiltedIsing.Impl.RG.Packet3

