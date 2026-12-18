-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.Defs.GffCovariance
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The observation scale tends to
infinity with the box, separation, and order fixed. -/

@[expose] public section

open MeasureTheory Filter
open scoped BigOperators

namespace TiltedIsing.Impl.Probability

/-- The observation plane, in the coordinates of the frozen cell pairing. -/
abbrev IncrementPlane := EuclideanSpace ℝ (Fin 2)

/-- The lattice site of the half-open observation cell containing a point. -/
noncomputable def incrementCell (n : ℕ) (u : IncrementPlane) : ℤ × ℤ :=
  (⌊(n : ℝ) * u 0⌋, ⌊(n : ℝ) * u 1⌋)

/-- A centered lattice height under an arbitrary law. -/
noncomputable def centeredLatticeHeight {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (h : Ω → ℤ × ℤ → ℝ) (ω : Ω) (x : ℤ × ℤ) : ℝ :=
  h ω x - ∫ η, h η x ∂μ

/-- The translation-invariant kernel in the frozen GFF covariance. -/
noncomputable def incrementKernel (σ : ℝ) (L : IncrementPlane ≃ₗ[ℝ] IncrementPlane)
    (v : IncrementPlane) : ℝ :=
  σ ^ 2 * (-(2 * Real.pi)⁻¹) * Real.log ‖L v‖

/-- The continuum covariance entry for two increments with separated endpoints. -/
noncomputable def incrementCross (σ : ℝ) (L : IncrementPlane ≃ₗ[ℝ] IncrementPlane)
    (x y u v : IncrementPlane) : ℝ :=
  incrementKernel σ L (x - u) - incrementKernel σ L (x - v) -
    incrementKernel σ L (y - u) + incrementKernel σ L (y - v)

/-- Pair partitions are indexed by fixed-point-free involutions. Each unordered
pair contributes via its smaller endpoint. -/
noncomputable def incrementWick (q : ℕ) (C : Fin q → Fin q → ℝ) : ℝ := by
  classical
  exact if Even q then
    ∑ τ ∈ (Finset.univ : Finset (Fin q → Fin q)).filter
      (fun τ => Function.Involutive τ ∧ ∀ i, τ i ≠ i),
      ∏ i ∈ Finset.univ.filter (fun i => i < τ i), C i (τ i)
    else 0

/-- The two endpoint lists, with the endpoints of each increment indexed by a Boolean. -/
def incrementEndpoints {q : ℕ} (x y : Fin q → IncrementPlane)
    (i : Fin q × Bool) : IncrementPlane :=
  if i.2 then y i.1 else x i.1

/-- The order-`q` clause of (K). The tolerance and positive separation are fixed before
the observation scale, and the scale threshold is uniform over the endpoint tuples. -/
def SeparatedWickOrder {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (h : Ω → ℤ × ℤ → ℝ) (σ : ℝ)
    (L : IncrementPlane ≃ₗ[ℝ] IncrementPlane) (q : ℕ) : Prop :=
    ∀ (a b : Fin 2 → ℝ) (δ : ℝ), 0 < δ →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        ∀ (x y : Fin q → IncrementPlane),
          (∀ i j, incrementEndpoints x y i j ∈ Set.Icc (a j) (b j)) →
          (∀ i j, i ≠ j → δ ≤ dist (incrementEndpoints x y i) (incrementEndpoints x y j)) →
          |(∫ ω, ∏ i, (centeredLatticeHeight μ h ω (incrementCell n (x i)) -
              centeredLatticeHeight μ h ω (incrementCell n (y i))) ∂μ) -
            incrementWick q (fun i j => incrementCross σ L (x i) (y i) (x j) (y j))| < ε

/-- Route (K) for an arbitrary height process. The uniform convergence is required
at every order at least two. -/
def SeparatedWickProcess {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (h : Ω → ℤ × ℤ → ℝ) (σ : ℝ)
    (L : IncrementPlane ≃ₗ[ℝ] IncrementPlane) : Prop :=
  ∀ q : ℕ, 2 ≤ q → SeparatedWickOrder μ h σ L q

/-- Route (K) for the canonical height law used by the frozen GFF clause. -/
def SeparatedWick (μ : ProbabilityMeasure (ℤ × ℤ → ℤ)) (σ : ℝ)
    (L : IncrementPlane ≃ₗ[ℝ] IncrementPlane) : Prop :=
  SeparatedWickProcess (μ : Measure (ℤ × ℤ → ℤ)) (fun h x => (h x : ℝ)) σ L

/-- The order-two Wick value is the single cross-covariance. -/
theorem incrementWick_two (C : Fin 2 → Fin 2 → ℝ) : incrementWick 2 C = C 0 1 := by
  classical
  have heven : Even (2 : ℕ) := ⟨1, rfl⟩
  have hτ : ((Finset.univ : Finset (Fin 2 → Fin 2)).filter
      (fun τ => Function.Involutive τ ∧ ∀ i, τ i ≠ i)) = {![1, 0]} := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      funext i
      fin_cases i
      · change τ 0 = 1
        have h0 := h.2 0
        omega
      · change τ 1 = 0
        have h1 := h.2 1
        omega
    · rintro rfl
      constructor
      · intro i
        fin_cases i <;> decide
      · intro i
        fin_cases i <;> decide
  simp only [incrementWick, ite_eq_left heven, hτ, Finset.sum_singleton]
  suffices h : (Finset.univ.filter (fun i : Fin 2 => i < (![1, 0] : Fin 2 → Fin 2) i)) = {0} by
    rw [h, Finset.prod_singleton]
    rfl
  decide

end TiltedIsing.Impl.Probability

end
