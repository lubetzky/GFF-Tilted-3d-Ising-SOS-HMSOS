-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksDatumMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksColorFibres
import Mathlib.Tactic

/-! # Summing complete colour fibres at one correction arity -/

public section

namespace TiltedIsing.Impl.RG.P188

open Packet3
open scoped Classical BigOperators ENNReal NNReal

/-- The coefficient weight at one root, including the field factorial. -/
@[expose] noncomputable def correctionRootWeight (a c : Pos) (ρ : ℝ≥0)
    (root : FieldOccurrence) {n m : ℕ} (z : Fin n → JetLeg × Pt)
    (e : Fin m → CoefficientRgEdge) : ℝ :=
  if root ∈ correctionOutputSupport z e then
    c.val ^ n / n.factorial * ρ.val ^ m *
      Real.exp (a.val * anchoredTreeLength (correctionOutputSupport z e)) else 0

/-- Absolute coefficients before the arity factorial, summed over all
field placements and all labelled source words. -/
@[expose] noncomputable def correctionSectorMass (a c : Pos) (ρ : ℝ≥0)
    (root : FieldOccurrence) (n : ℕ)
    (row : (m : ℕ) → (Fin m → CoefficientRgEdge) → (Fin n → JetLeg × Pt) → ℂ) : ℝ≥0∞ :=
  ∑' (m : ℕ) (e : Fin m → CoefficientRgEdge) (z : Fin n → JetLeg × Pt),
    ENNReal.ofReal (‖row m e z‖ * correctionRootWeight a c ρ root z e)

/-- Each complete datum spends its colour-fibre cardinality in the
placed comparison. The sum over all degrees enlarges to all patterns. -/
theorem correctionColor_mass_le_of_datum_mass
    {r : ℕ} {I : Type*} (degree : I → Fin r → ℕ)
    (hc : ∀ d, ∃ inst : Fintype {i // degree i = d},
      @Fintype.card _ inst ≤ ∏ v, 4 ^ (d v + 2))
    (row : I → ℝ≥0∞) (M : (Fin r → CorrectionPattern) → ℝ≥0∞)
    (hrow : ∀ i, (∏ v, (4 : ℝ≥0∞) ^ (degree i v + 2)) * row i ≤
      ∑' (y : (v : Fin r) → Fin (degree i v + 2) → JetLeg × Pt)
        (μ : Fin r → FirstBulkSourceMultiIndex), M (fun v => ⟨degree i v + 2, y v, μ v⟩)) :
    (∑' i, row i) ≤ ∑' p, M p := by
  refine (correctionColorFibre_tsum_le degree (fun d => ∏ v, 4 ^ (d v + 2))
    (fun _ => by positivity) row _ hc ?_).trans (correctionPlacedPattern_tsum_degree_le M)
  intro i
  push_cast
  exact hrow i

/-- A constant degree charge can be moved outside the absolute placement sum. -/
theorem correctionSectorMass_mul (a c : Pos) (ρ : ℝ≥0)
    (root : FieldOccurrence) (n : ℕ)
    (row : (m : ℕ) → (Fin m → CoefficientRgEdge) → (Fin n → JetLeg × Pt) → ℂ)
    (C : ℝ) (hC : 0 ≤ C) :
    ENNReal.ofReal C * correctionSectorMass a c ρ root n row =
      ∑' (m : ℕ) (e : Fin m → CoefficientRgEdge) (z : Fin n → JetLeg × Pt),
        if root ∈ correctionOutputSupport z e then
          ENNReal.ofReal (‖row m e z‖ * (c.val^n / n.factorial) * ρ.val^m *
            Real.exp (a.val * anchoredTreeLength (correctionOutputSupport z e)) * C) else 0 := by
  simp only [correctionSectorMass, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun m => tsum_congr fun e => tsum_congr fun z => ?_
  by_cases h : root ∈ correctionOutputSupport z e
  · simp only [correctionRootWeight, ite_eq_left h, ← ENNReal.ofReal_mul hC]
    congr 1
    ring
  · simp [correctionRootWeight, h]

/-- A nonempty output support gives a strictly positive coefficient weight
when the source radius is positive. -/
theorem correctionRootWeight_pos {a c : Pos} {ρ : ℝ≥0}
    (hρ : 0 < ρ) {root : FieldOccurrence} {n m : ℕ}
    {e : Fin m → CoefficientRgEdge} {z : Fin n → JetLeg × Pt}
    (hr : root ∈ correctionOutputSupport z e) :
    0 < correctionRootWeight a c ρ root z e := by
  rw [correctionRootWeight, ite_eq_left hr]
  exact mul_pos (mul_pos (div_pos (pow_pos c.property _) (by positivity))
    (pow_pos (NNReal.coe_pos.mpr hρ) _)) (Real.exp_pos _)

/-- Finite absolute placement mass certifies the root series at a
fixed retained word whose support contains the root. -/
theorem correctionRoot_summable_of_sectorMass_lt_top
    {I : Type*} (a c : Pos) {ρ : ℝ≥0} (hρ : 0 < ρ)
    {root : FieldOccurrence} {n : ℕ}
    (row : I → (m : ℕ) → (Fin m → CoefficientRgEdge) → (Fin n → JetLeg × Pt) → ℂ)
    (h : (∑' i, correctionSectorMass a c ρ root n (row i)) < ⊤)
    {m : ℕ} (e : Fin m → CoefficientRgEdge) (z : Fin n → JetLeg × Pt)
    (hr : root ∈ correctionOutputSupport z e) :
    Summable (fun i => ‖row i m e z‖) := by
  have hrow (i : I) :
      ENNReal.ofReal (‖row i m e z‖ * correctionRootWeight a c ρ root z e) ≤
        correctionSectorMass a c ρ root n (row i) := by
    let f (j : ℕ) (q : Fin j → CoefficientRgEdge) (x : Fin n → JetLeg × Pt) :=
      ENNReal.ofReal (‖row i j q x‖ * correctionRootWeight a c ρ root x q)
    exact (ENNReal.le_tsum (f := f m e) z).trans
      ((ENNReal.le_tsum (f := fun q => ∑' x, f m q x) e).trans
        (ENNReal.le_tsum (f := fun j => ∑' q, ∑' x, f j q x) m))
  exact (contraction_summable_and_weighted_le_of_placedMajorant
    (fun i => row i m e z) _ (correctionRootWeight_pos hρ hr) h hrow).1

/-- Arity factors can be taken outside the rooted sector mass. -/
theorem correctionSectorMass_smul (a c : Pos) (ρ : ℝ≥0)
    (root : FieldOccurrence) (n : ℕ) (C : ℂ)
    (row : (m : ℕ) → (Fin m → CoefficientRgEdge) → (Fin n → JetLeg × Pt) → ℂ) :
    correctionSectorMass a c ρ root n (fun m e z => C * row m e z) =
      ENNReal.ofReal ‖C‖ * correctionSectorMass a c ρ root n row := by
  simp only [correctionSectorMass, ← ENNReal.tsum_mul_left, norm_mul, mul_assoc,
    ENNReal.ofReal_mul (norm_nonneg C)]

end TiltedIsing.Impl.RG.P188
