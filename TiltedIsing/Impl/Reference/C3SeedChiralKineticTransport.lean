-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedChiralKineticOrder
public import TiltedIsing.Impl.Reference.C3SeedKineticOrientation
import all TiltedIsing.Impl.Reference.C3SeedKineticOrientation
import Mathlib.Tactic

/-! # Transport of the sampled quadratic to both native chiralities -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.RG

private theorem quadraticLabel_oriented
    (G : AdaptedInfraredCutoffData) (w : Fin 2) (π : Equiv.Perm (Fin 2)) (i : Fin 2) :
    packet7C3SeedLabelEquiv G 2 (referenceTorus_jetToLabel ∘ jetQuadraticLabels w ∘ π) i =
      (decide (referenceLatticeOrientedFlavor G w = 0), decide (π i = 1)) := by
  unfold packet7C3SeedLabelEquiv referenceLatticeOrientedFlavor
  split_ifs
  · change referenceTorus_jetToLabel (jetQuadraticLabels w (π i)) = _
    generalize π i = j
    fin_cases w <;> fin_cases j <;> rfl
  · change (Equiv.swap true false (referenceTorus_jetToLabel (jetQuadraticLabels w (π i))).1,
      (referenceTorus_jetToLabel (jetQuadraticLabels w (π i))).2) = _
    generalize π i = j
    fin_cases w <;> fin_cases j <;> rfl

/-- The ordered quadratic is the negative of the probe in the
corresponding oriented native chirality. This
identity keeps both orders of the two labels and holds at every
momentum after the inverse-chart and width changes. -/
theorem packet7C3ContinuumQuadratic_eq_neg_chiralNativeTests
    (G : AdaptedInfraredCutoffData)
    (V : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (w : Fin 2)
    (q : ℝ × ℝ) (hfin : ∀ β, IsFiniteMeasure (V 2 β).variation) :
    let P := packet7C3Parameters G
    let s := packet7InitialRadius G / 2
    let χ := decide (referenceLatticeOrientedFlavor G w = 0)
    o4ContinuumEndpointSymbol (packet7C3OrdinaryPhysicalCoefficients G V) 1
      (jetQuadraticLabels w) (fun _ => q) =
      -∑ β : Fin 2 → Bool × Bool, packet7C3ChiralUVQuadraticTest χ (s⁻¹ • P.chartInv q) β (V 2 β) := by
  classical
  intro P s χ
  rw [packet7C3ContinuumQuadratic_eq_pinnedDisplacement G V w q hfin]
  let k := s⁻¹ • P.chartInv q
  let β₀ : Fin 2 → Bool × Bool := ![(χ, false), (χ, true)]
  let β₁ : Fin 2 → Bool × Bool := ![(χ, true), (χ, false)]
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
    rw [quadraticLabel_oriented]
    fin_cases i <;> rfl
  have hβ₁ : packet7C3SeedLabelEquiv G 2
      (referenceTorus_jetToLabel ∘ jetQuadraticLabels w ∘ σ) = β₁ := by
    funext i
    rw [quadraticLabel_oriented]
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
  have hSum : (∑ β : Fin 2 → Bool × Bool, packet7C3ChiralUVQuadraticTest χ k β (V 2 β)) =
      packet7C3ChiralUVQuadraticTest χ k β₀ (V 2 β₀) + packet7C3ChiralUVQuadraticTest χ k β₁ (V 2 β₁) := by
    rw [← Finset.sum_pair hβ (f := fun β => packet7C3ChiralUVQuadraticTest χ k β (V 2 β))]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun β _ hnot => ?_
    unfold packet7C3ChiralUVQuadraticTest
    have hZero (a b : Bool × Bool) (h : β 0 = a ∧ β 1 = b) :
        β = ![a,b] := by
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
    have ha : ¬(β 0 = (χ, true) ∧ β 1 = (χ, false)) := fun h =>
      hnot (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hZero _ _ h)))
    have hb : ¬(β 0 = (χ, false) ∧ β 1 = (χ, true)) := by
      intro h
      apply hnot
      rw [hZero _ _ h]
      exact Finset.mem_insert_self _ _
    simp only [ite_eq_right ha, ite_eq_right hb]
  change _ = -(∑ β : Fin 2 → Bool × Bool, packet7C3ChiralUVQuadraticTest χ k β (V 2 β))
  rw [hSum]
  simp [packet7C3ChiralUVQuadraticTest, β₀, β₁, D, k, s, P]; ring

end TiltedIsing.Impl.Reference
