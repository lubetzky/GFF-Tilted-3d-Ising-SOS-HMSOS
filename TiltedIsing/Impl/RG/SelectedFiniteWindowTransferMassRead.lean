-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWord
public import TiltedIsing.Impl.Reference.LabelledNorm
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic

/-! # One mass bound for all transfer tests on a receiving coordinate -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- A transfer phase multiplies the coefficient test and preserves its
field degree. A coordinate of any other degree therefore vanishes. -/
theorem finiteWindowTransferWord_coord_eq_zero_of_card_ne
    (w : Window) {f m : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (q : Fin m → ℤ × ℤ) (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (h : u.card ≠ f) :
    (basis _).coord u (finiteWindowTransferWord w β dirs q U) = 0 := by
  let c := packet7InitialRadius w.D
  let T := c/2*w.L
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
  let ht : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  have hG (y : (Fin f ⊕ Fin m) → ℝ × ℝ) :
      nativeOrdinaryLabelledRetainedRead c w.L T a ((basis _).coord u) β
        (fun l => (dirs l).map ![(1,0),(0,1)]) (y ∘ Sum.inl) = 0 :=
    coord_wedge_eq_zero_of_card_ne _ u (2 * irDim c w.L) (by dsimp only [c]; omega) h
  rw [finiteWindowTransferWord_coord]
  change (∫ᵛ y, nativeOrdinaryLabelledRetainedRead c w.L T a ((basis _).coord u) β
    (fun l => (dirs l).map ![(1,0),(0,1)]) (y ∘ Sum.inl) *
      (∏ l, (finiteWindowTransferCharacter T (y (.inr l)) (q l))⁻¹)
    ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]) = 0
  simp only [hG, zero_mul, VectorMeasure.integral_zero]

/-- At a fixed finite window, the weighted row mass bounds the tested
coordinate uniformly over the ordered transfers. The source characters
have unit modulus, so the cost depends only on the retained field test. -/
theorem finiteWindowTransferWord_coord_bound
    (w : Window) (m : ℕ) (κ ρ s r : ℝ)
    [Fact (0 < r*(packet7InitialRadius w.D / 2*w.L))]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ (f : ℕ) (β : Fin f → Bool × Bool)
      (dirs : Fin f → List (Fin 2)), (∀ i, (dirs i).length ≤ 2) →
      ∀ (q : Fin m → ℤ × ℤ) (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
        [IsFiniteMeasure U.variation],
        ‖(basis _).coord u (finiteWindowTransferWord w β dirs q U)‖ₑ ≤
          B * nativeJetMass T κ ρ s r dirs U := by
  classical
  intro c T
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let Short := {l : List (Fin 2) // l.length ≤ 2}
  letI : Finite Short := List.finite_length_le (Fin 2) 2
  letI : Fintype Short := Fintype.ofFinite Short
  let Labels := (Fin u.card → Bool × Bool) × (Fin u.card → Short)
  let d (p : Labels) : Fin u.card → List (Fin 2) := fun i => (p.2 i).val
  let read := (basis (irDim c w.L)).coord u
  let F (p : Labels) := nativeOrdinaryLabelledRetainedRead c w.L T a read p.1
    (fun i => (d p i).map ![(1,0),(0,1)])
  choose b hb using fun p : Labels =>
    (nativeOrdinaryLabelledRetainedRead_measurable_bounded c w.L T a read p.1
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
  intro f β dirs hdirs q U _
  by_cases hf : u.card = f
  · subst f
    rw [finiteWindowTransferWord_coord]
    let p : Labels := (β, fun i => ⟨dirs i, hdirs i⟩)
    let G (y : (Fin u.card ⊕ Fin m) → ℝ × ℝ) := F p (y ∘ Sum.inl) *
      ∏ l, (finiteWindowTransferCharacter T (y (.inr l)) (q l))⁻¹
    have hB (y) : ‖G y‖ₑ ≤ ENNReal.ofReal H * ENNReal.ofReal (E p) := by
      have hPhase : ‖G y‖ = ‖F p (y ∘ Sum.inl)‖ := by
        simp only [G, norm_mul, norm_prod, finiteWindowTransferCharacter_inv_eq_fourier,
          Complex.norm_exp_I_mul_ofReal, Finset.prod_const_one, mul_one]
      rw [← ENNReal.ofReal_mul hH, ← ofReal_norm, hPhase]
      apply ENNReal.ofReal_le_ofReal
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
  · rw [finiteWindowTransferWord_coord_eq_zero_of_card_ne w β dirs q U u hf]
    simp only [enorm_zero, zero_le]

/-- One summable envelope controls the entire indexed family of
transfer-tested coordinates whenever its weighted row mass is finite. -/
theorem finiteWindowTransferWord_coord_envelope_of_mass
    (w : Window) {I : Type*} {m : ℕ} (f : I → ℕ) (κ ρ s r : ℝ)
    [Fact (0 < r*(packet7InitialRadius w.D / 2*w.L))]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty)
    (β : ∀ l, Fin (f l) → Bool × Bool) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (hdirs : ∀ l i, (dirs l i).length ≤ 2)
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation] :
    let T := packet7InitialRadius w.D / 2*w.L
    nativeJetFamilyMass f T κ ρ s r dirs U < ⊤ →
    ∃ E : I → ℝ≥0∞, (∑' l, E l) < ⊤ ∧
      ∀ (q : Fin m → ℤ × ℤ) l,
        ‖(basis _).coord u (finiteWindowTransferWord w (β l) (dirs l) q (U l))‖ₑ ≤ E l := by
  intro T hMass
  obtain ⟨B, hB, hBound⟩ := finiteWindowTransferWord_coord_bound w m κ ρ s r hκ hρ hs u hu
  refine ⟨fun l => B * nativeJetMass T κ ρ s r (dirs l) (U l), ?_,
    fun q l => hBound (f l) (β l) (dirs l) (hdirs l) q (U l)⟩
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top hB hMass

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
