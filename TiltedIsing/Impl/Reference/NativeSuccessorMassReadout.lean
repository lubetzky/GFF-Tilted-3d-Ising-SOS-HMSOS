-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledNorm
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledInput
import TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusHigherSourceAnalytic
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic

/-! # Absolute convergence of the restored native successor rows -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

/-- Coordinate of a Haar-restored ordered jet at zero source momentum.
The source slots remain in the coefficient measure. Their test factors
are one, while each fermion keeps its original colour and derivative list. -/
@[expose] noncomputable def nativeSuccessorPairedJetCoord
    {f m : ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (u : Finset (Fin (4 * irDim c L))) (β : Fin f → Bool × Bool)
    (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) : ℂ :=
  ∫ᵛ y, (basis _).coord u (ExteriorAlgebra.ιMulti ℂ f
    (fun l => nativeOrdinaryOccurrenceJet c L T a (β l)
      ((dirs l).map (![(1,0), (0,1)] : Fin 2 → ℝ × ℝ)) (y (.inl l))))
    ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]

/-- Restore all the finite exterior coordinates of one labelled row. -/
@[expose] noncomputable def nativeSuccessorPairedJetWord
    {f m : ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) : Alg (irDim c L) :=
  ∑ u, nativeSuccessorPairedJetCoord c L T a u β dirs U • basis _ u

/-- Coordinate of the restored exterior word. -/
theorem coord_nativeSuccessorPairedJetWord
    {f m : ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) (u : Finset (Fin (4 * irDim c L))) :
    (basis _).coord u (nativeSuccessorPairedJetWord c L T a β dirs U) =
      nativeSuccessorPairedJetCoord c L T a u β dirs U := by
  classical
  simp only [nativeSuccessorPairedJetWord, map_sum, map_smul, coord_basis, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- In the ordinary sector the pairing is the existing native word. -/
theorem nativeSuccessorPairedJetWord_ordinary
    {f : ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    nativeSuccessorPairedJetWord c L T a β dirs U =
      nativeOrdinaryPairedJetWord c L T a β dirs U := rfl

/-- At fixed period and for a fixed coordinate, there is a finite cost for
reading a row in either sector. Homogeneity restricts the degree to the
cardinality of the coordinate, and there are only finitely many ways to
place at most two coordinate derivatives per occurrence in that degree.
The bound is independent of the number of labels and of the row measures. -/
theorem nativeSuccessorPairedJetCoord_bound
    (m : ℕ) (c L T κ ρ s r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (a : ℂ)
    (u : Finset (Fin (4 * irDim c L))) (hu : u.Nonempty) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ (f : ℕ) (β : Fin f → Bool × Bool)
      (dirs : Fin f → List (Fin 2)), (∀ i, (dirs i).length ≤ 2) →
      ∀ (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation],
        ‖nativeSuccessorPairedJetCoord c L T a u β dirs U‖ₑ ≤
          B * nativeJetMass T κ ρ s r dirs U := by
  classical
  let Short := {l : List (Fin 2) // l.length ≤ 2}
  letI : Finite Short := List.finite_length_le (Fin 2) 2
  letI : Fintype Short := Fintype.ofFinite Short
  let Labels := (Fin u.card → Bool × Bool) × (Fin u.card → Short)
  let d (p : Labels) : Fin u.card → List (Fin 2) := fun i => (p.2 i).val
  let read := (basis (irDim c L)).coord u
  let F (p : Labels) := nativeOrdinaryLabelledRetainedRead c L T a read p.1
    (fun i => (d p i).map ![(1,0),(0,1)])
  choose b hb using fun p : Labels =>
    (nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a read p.1
      (fun i => (d p i).map ![(1,0),(0,1)])).2
  let E (p : Labels) : ℝ :=
    ρ^u.card * (Real.sqrt s)^u.card * s^(ordinaryJetOrder (d p) + m) / s^2
  have hE (p : Labels) : 0 < E p := by
    dsimp [E]
    positivity
  let H : ℝ := ∑ p : Labels, max 0 (b p) / E p
  have hH : 0 ≤ H := Finset.sum_nonneg fun p _ => div_nonneg (le_max_left _ _) (hE p).le
  let area := (volume : Measure (ReferenceUVSquareTorus T)) Set.univ
  have hArea : area < ⊤ := measure_lt_top _ _
  refine ⟨ENNReal.ofReal H * area, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hArea, ?_⟩
  intro f β dirs hdirs U _
  by_cases hf : u.card = f
  · subst f
    let p : Labels := (β, fun i => ⟨dirs i, hdirs i⟩)
    let G (y : (Fin u.card ⊕ Fin m) → ℝ × ℝ) := F p (y ∘ Sum.inl)
    have hB (y) : ‖G y‖ₑ ≤ ENNReal.ofReal H * ENNReal.ofReal (E p) := by
      rw [← ENNReal.ofReal_mul hH, ← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      change ‖F p (y ∘ Sum.inl)‖ ≤ H * E p
      refine (hb p (y ∘ Sum.inl)).trans ?_
      refine (le_max_right (0 : ℝ) (b p)).trans ((div_le_iff₀ (hE p)).mp ?_)
      exact Finset.single_le_sum (fun l _ => div_nonneg (le_max_left _ _) (hE l).le)
        (Finset.mem_univ p)
    have hVar : (referenceUV_restoreCoefficient T U).variation Set.univ ≤
        area * U.variation Set.univ := by
      refine (referenceUV_restoreCoefficient_variation_le T U Set.univ).trans_eq ?_
      rw [Measure.map_apply (referenceUV_restoreLift_measurable T) MeasurableSet.univ,
        Set.preimage_univ, Measure.prod_apply MeasurableSet.univ]
      simp [area, mul_comm]
    letI : Nonempty (Fin u.card ⊕ Fin m) := ⟨Sum.inl ⟨0, Finset.card_pos.mpr hu⟩⟩
    have hWeight : U.variation Set.univ ≤
        ∫⁻ y, referenceUV_torusSteinerWeight (r*T) κ (fun i => r • y i) ∂U.variation := by
      have hpoint (y : (Fin u.card ⊕ Fin m) → ℝ × ℝ) :
          1 ≤ referenceUV_torusSteinerWeight (r*T) κ (fun i => r • y i) :=
        referenceUV_torusSteinerWeight_one_le (r*T) κ hκ _
      simpa only [lintegral_one] using lintegral_mono (μ := U.variation) hpoint
    change ‖∫ᵛ y, G y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]‖ₑ ≤ _
    have hInt := VectorMeasure.enorm_integral_le_of_enorm_le_const
      (μ := referenceUV_restoreCoefficient T U) (B := ContinuousLinearMap.mul ℝ ℂ)
      (f := G) (Filter.Eventually.of_forall hB)
    simp only [ContinuousLinearMap.opENorm_mul, mul_one] at hInt
    refine hInt.trans ((mul_le_mul' le_rfl (hVar.trans (mul_le_mul' le_rfl hWeight))).trans_eq ?_)
    change (ENNReal.ofReal H * ENNReal.ofReal (E p)) * (area * _) =
      (ENNReal.ofReal H * area) * (ENNReal.ofReal (E p) * _)
    ac_rfl
  · have hG (y : (Fin f ⊕ Fin m) → ℝ × ℝ) :
        read (ExteriorAlgebra.ιMulti ℂ f (fun l => nativeOrdinaryOccurrenceJet c L T a (β l)
          ((dirs l).map (![(1,0), (0,1)] : Fin 2 → ℝ × ℝ)) (y (.inl l)))) = 0 :=
      coord_wedge_eq_zero_of_card_ne _ u (2 * irDim c L) (by omega) hf
    unfold nativeSuccessorPairedJetCoord
    change ‖∫ᵛ y, read _ ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]‖ₑ ≤ _
    simp only [hG, VectorMeasure.integral_zero, enorm_zero, zero_le]

/-- Finite labelled mass of the assembled family implies absolute
summability of every positive-field coordinate of the actual readout. -/
theorem summable_norm_nativeSuccessorPairedJetCoord_of_mass
    {I : Type*} {m : ℕ} (f : I → ℕ) (c L T κ ρ s r : ℝ)
    [Fact (0 < T)] [Fact (0 < r*T)] (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (a : ℂ)
    (u : Finset (Fin (4 * irDim c L))) (hu : u.Nonempty)
    (β : ∀ l, Fin (f l) → Bool × Bool) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (hdirs : ∀ l i, (dirs l i).length ≤ 2)
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation]
    (hMass : nativeJetFamilyMass f T κ ρ s r dirs U < ⊤) :
    Summable (fun l => ‖nativeSuccessorPairedJetCoord c L T a u (β l) (dirs l) (U l)‖) := by
  obtain ⟨B,hB,H⟩ := nativeSuccessorPairedJetCoord_bound m c L T κ ρ s r hκ hρ hs a u hu
  apply tsum_enorm_ne_top_iff_summable_norm.mp
  have h := ENNReal.tsum_le_tsum fun l => H (f l) (β l) (dirs l) (hdirs l) (U l)
  rw [ENNReal.tsum_mul_left] at h
  exact (h.trans_lt (ENNReal.mul_lt_top hB hMass)).ne

end TiltedIsing.Impl.Reference.Packet7R1
