-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedKineticTransport
public import TiltedIsing.Impl.Reference.C3WardUVKineticOrder
import Mathlib.Tactic

/-! # Sign of the positive-chirality quadratic coordinates -/

public section

open MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.RG

private theorem quadraticLabel_positive
    (G : AdaptedInfraredCutoffData) (w : Fin 2) (hw : referenceLatticeOrientedFlavor G w = 0)
    (π : Equiv.Perm (Fin 2)) (i : Fin 2) :
    packet7C3SeedLabelEquiv G 2
      (referenceTorus_jetToLabel ∘ jetQuadraticLabels w ∘ π) i = (true, decide (π i = 1)) := by
  classical
  unfold referenceLatticeOrientedFlavor at hw
  unfold packet7C3SeedLabelEquiv
  split_ifs at hw ⊢ with h
  · subst w
    change referenceTorus_jetToLabel (jetQuadraticLabels 0 (π i)) = _
    generalize π i = j
    fin_cases j <;> rfl
  · have hw' : w = 1 := by fin_cases w <;> simp_all
    subst w
    change (Equiv.swap true false (referenceTorus_jetToLabel (jetQuadraticLabels 1 (π i))).1,
      (referenceTorus_jetToLabel (jetQuadraticLabels 1 (π i))).2) = _
    generalize π i = j
    fin_cases j <;> rfl

private theorem quadraticPerm_eq_one_or_swap (π : Equiv.Perm (Fin 2)) :
    π = 1 ∨ π = Equiv.swap 0 1 := by
  have hne : π 0 ≠ π 1 := π.injective.ne (by decide)
  generalize h₀ : π 0 = j at hne
  generalize h₁ : π 1 = k at hne
  fin_cases j <;> fin_cases k
  · exact (hne rfl).elim
  · left
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
  · right
    apply Equiv.ext
    intro i
    fin_cases i
    · simpa using h₀
    · simpa using h₁
  · exact (hne rfl).elim

private theorem quadraticFourier_map_neg (μ : VectorMeasure (ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] (q : ℝ × ℝ) :
    twoPointFourier (μ.map Neg.neg) q = twoPointFourier μ (-q) := by
  let F := twoPointFourierPhase q
  have hF : Continuous F := by unfold F twoPointFourierPhase dot; fun_prop
  have hneg : Continuous (Neg.neg : ℝ × ℝ → ℝ × ℝ) := continuous_neg
  have hInt : μ.Integrable (F ∘ Neg.neg) :=
    Integrable.of_bound (hF.comp hneg).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        simp [Function.comp_apply, F, twoPointFourierPhase, mul_comm Complex.I,
          Complex.norm_exp_ofReal_mul_I])
  unfold twoPointFourier
  rw [VectorMeasure.integral_map hneg.measurable hF.aestronglyMeasurable hInt]
  apply VectorMeasure.integral_congr_ae
  filter_upwards [] with x
  unfold F twoPointFourierPhase dot
  simp only [Prod.fst_neg, Prod.snd_neg]
  congr 1
  push_cast
  ring

/-- For the physical flavour carried to positive native chirality the
 ordered quadratic is the negative of the native probe. This
identity keeps both orders of the two labels and holds at every
momentum after the inverse-chart and width changes. -/
theorem packet7C3ContinuumQuadratic_eq_neg_nativeTests
    (G : AdaptedInfraredCutoffData)
    (V : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (w : Fin 2) (hw : referenceLatticeOrientedFlavor G w = 0)
    (q : ℝ × ℝ) (hfin : ∀ β, IsFiniteMeasure (V 2 β).variation) :
    let P := packet7C3Parameters G
    let s := packet7InitialRadius G / 2
    o4ContinuumEndpointSymbol (packet7C3OrdinaryPhysicalCoefficients G V) 1
      (jetQuadraticLabels w) (fun _ => q) =
      -∑ β : Fin 2 → Bool × Bool, packet7C3UVQuadraticTest (s⁻¹ • P.chartInv q) β (V 2 β) := by
  classical
  intro P s
  rw [packet7C3ContinuumQuadratic_eq_pinnedDisplacement G V w q hfin]
  let k := s⁻¹ • P.chartInv q
  let β₀ : Fin 2 → Bool × Bool := ![(true, false), (true, true)]
  let β₁ : Fin 2 → Bool × Bool := ![(true, true), (true, false)]
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let D (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := x (.inl 1) - x (.inl 0)
  have hD : Measurable D := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hσ : (1 : Equiv.Perm (Fin 2)) ≠ σ := by
    intro h
    have he := congrArg (fun π : Equiv.Perm (Fin 2) => π 0) h
    simp [σ] at he
  have hPerm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, σ} := by
    ext π
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact quadraticPerm_eq_one_or_swap π
  have hβ : β₀ ≠ β₁ := by
    intro h
    have he := congrFun h 0
    simp [β₀, β₁] at he
  have hβ₀ : packet7C3SeedLabelEquiv G 2
      (referenceTorus_jetToLabel ∘ jetQuadraticLabels w ∘ (1 : Equiv.Perm (Fin 2))) = β₀ := by
    funext i
    rw [quadraticLabel_positive G w hw]
    fin_cases i <;> rfl
  have hβ₁ : packet7C3SeedLabelEquiv G 2
      (referenceTorus_jetToLabel ∘ jetQuadraticLabels w ∘ σ) = β₁ := by
    funext i
    rw [quadraticLabel_positive G w hw]
    fin_cases i <;> rfl
  have hDisp₀ : packet7C3PinnedQuadraticDisplacement w 1 = Neg.neg ∘ D := by
    funext x
    fin_cases w <;> simp [packet7C3PinnedQuadraticDisplacement, packet7C3QuadraticDisplacement,
      jetQuadraticLabels, jetLabelSign, jetWhiteLabel, referenceTorus_dropSources, D]
  have hDisp₁ : packet7C3PinnedQuadraticDisplacement w σ = D := by
    funext x
    fin_cases w <;> simp [packet7C3PinnedQuadraticDisplacement, packet7C3QuadraticDisplacement,
      jetQuadraticLabels, jetLabelSign, jetBlackLabel, referenceTorus_dropSources, D, σ]
  have hMapNeg : (V 2 β₀).map (Neg.neg ∘ D) = ((V 2 β₀).map D).map Neg.neg := by
    ext E hE
    rw [VectorMeasure.map_apply _ (continuous_neg.measurable.comp hD) hE,
      VectorMeasure.map_apply _ continuous_neg.measurable hE,
      VectorMeasure.map_apply _ hD (continuous_neg.measurable hE)]
    rfl
  let finitePinned : IsFiniteMeasure (V 2 β₀).variation := hfin _
  let finiteDisplacement : IsFiniteMeasure ((V 2 β₀).map D).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  simp only [hPerm, Finset.sum_insert (Finset.notMem_singleton.mpr hσ), Finset.sum_singleton,
    hβ₀, hβ₁, hDisp₀, hDisp₁, hMapNeg, quadraticFourier_map_neg, Equiv.Perm.sign_one,
    Units.val_one, Int.cast_one, one_mul]
  have hSign : σ.sign = -1 := Equiv.Perm.sign_swap (by decide)
  rw [hSign]
  have hSum : (∑ β : Fin 2 → Bool × Bool, packet7C3UVQuadraticTest k β (V 2 β)) =
      packet7C3UVQuadraticTest k β₀ (V 2 β₀) + packet7C3UVQuadraticTest k β₁ (V 2 β₁) := by
    rw [← Finset.sum_pair hβ (f := fun β => packet7C3UVQuadraticTest k β (V 2 β))]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun β _ hnot => ?_
    unfold packet7C3UVQuadraticTest
    have hZero (a b : Bool × Bool) (h : β 0 = a ∧ β 1 = b) :
        β = ![a,b] := by
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
    have ha : ¬(β 0 = (true, true) ∧ β 1 = (true, false)) := fun h =>
      hnot (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hZero _ _ h)))
    have hb : ¬(β 0 = (true, false) ∧ β 1 = (true, true)) := by
      intro h
      apply hnot
      rw [hZero _ _ h]
      exact Finset.mem_insert_self _ _
    simp only [ite_eq_right ha, ite_eq_right hb]
  change _ = -(∑ β : Fin 2 → Bool × Bool, packet7C3UVQuadraticTest k β (V 2 β))
  rw [hSum]
  simp [packet7C3UVQuadraticTest, β₀, β₁, D, k, s, P] <;> ring

/-- Both surviving labelled orders give the same sign for their
second-axis derivative. In the reversed order the exterior minus
sign and the derivative of the reversed momentum cancel. -/
theorem packet7C3UVQuadraticTest_hasDerivAt_axisTwo_of_displacement
    (β : Fin 2 → Bool × Bool) (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] :
    let D (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := x (.inl 1) - x (.inl 0)
    Integrable (fun x : ℝ × ℝ => ‖x‖^2) (μ.map D).variation →
    HasDerivAt (fun t : ℝ => packet7C3UVQuadraticTest (0, t) β μ)
      (if (β 0 = (true, true) ∧ β 1 = (true, false)) ∨
          (β 0 = (true, false) ∧ β 1 = (true, true)) then
        twoPointFourierFirstMomentTwo (μ.map D) else 0) 0 := by
  intro D hMoment
  let finiteDisplacement : IsFiniteMeasure (μ.map D).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have hFourier := twoPointFourier_hasDerivAt_axisTwo (μ.map D) hMoment
  by_cases h₁ : β 0 = (true, true) ∧ β 1 = (true, false)
  · have h : (β 0 = (true, true) ∧ β 1 = (true, false)) ∨
        (β 0 = (true, false) ∧ β 1 = (true, true)) := Or.inl h₁
    simpa only [packet7C3UVQuadraticTest, ite_eq_left h₁, ite_eq_left h, D] using hFourier
  by_cases h₂ : β 0 = (true, false) ∧ β 1 = (true, true)
  · have hNeg : HasDerivAt (fun t : ℝ => -t) (-1) 0 := by
      exact hasDerivAt_neg' (0 : ℝ)
    have hComp := hFourier.scomp_of_eq (x := 0) hNeg (neg_zero.symm)
    have h : (β 0 = (true, true) ∧ β 1 = (true, false)) ∨
        (β 0 = (true, false) ∧ β 1 = (true, true)) := Or.inr h₂
    simpa only [packet7C3UVQuadraticTest, ite_eq_right h₁, ite_eq_left h₂, ite_eq_left h,
      Prod.neg_mk, neg_zero,
      neg_one_smul, neg_neg, Pi.neg_apply, Function.comp_apply, D] using hComp.fun_neg
  · simp only [packet7C3UVQuadraticTest, ite_eq_right h₁, ite_eq_right h₂,
      not_or.mpr ⟨h₁,h₂⟩, if_false]
    exact hasDerivAt_const _ _

end TiltedIsing.Impl.Reference
