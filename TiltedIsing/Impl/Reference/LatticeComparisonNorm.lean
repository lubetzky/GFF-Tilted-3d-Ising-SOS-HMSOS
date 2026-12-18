-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledComparisonNorm

/-! # The derivative-labelled comparison in the lattice convention -/

public section

open MeasureTheory Set

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- Finite-mass signed lattice coefficients in the common position chart.
The embedding `site` gives the chart position of each lattice site.
Every ordered occurrence, including a source occurrence, lies on that lattice.
The sum of signed masses at a repeated position is taken before its variation.
This is the carrier after the external-leg reconstruction of the proof of Lemma 5.49 [`lem:gaussian-uv-input`]. -/
@[expose] noncomputable def nativeJetLatticeFamilies {I : Type*} (m : ℕ) (f : I → ℕ)
    (T κ ρ s r : ℝ) (dirs : ∀ l, Fin (f l) → List (Fin 2)) (site : ℤ × ℤ → ℝ × ℝ) :
    AddSubgroup (nativeJetFiniteFamilies m f T κ ρ s r dirs) where
  carrier := {U | ∀ l E, MeasurableSet E →
    Disjoint E (range (fun z : (Fin (f l) ⊕ Fin m) → ℤ × ℤ => site ∘ z)) →
    U.val l E = 0}
  zero_mem' := by simp
  add_mem' := by
    intro U V hU hV l E hE hdisj
    change (U.val l + V.val l) E = 0
    rw [add_apply, hU l E hE hdisj, hV l E hE hdisj, add_zero]
  neg_mem' := by
    intro U hU l E hE hdisj
    change (-U.val l) E = 0
    rw [neg_apply, hU l E hE hdisj, neg_zero]

/-- A signed coefficient pushed forward from the lattice is supported on
the occurrence tuples of its chart. This applies to antiperiodized
coefficients after their image signs have been included in the lattice measure. -/
theorem nativeJetLatticeFamilies_mem_of_map {I : Type*} {Address : I → Type*}
    [∀ l, MeasurableSpace (Address l)] [∀ l, MeasurableSingletonClass (Address l)]
    [∀ l, Countable (Address l)]
    (m : ℕ) (f : I → ℕ) (T κ ρ s r : ℝ)
    (dirs : ∀ l, Fin (f l) → List (Fin 2)) (site : ℤ × ℤ → ℝ × ℝ)
    (address : ∀ l, Address l → (Fin (f l) ⊕ Fin m) → ℤ × ℤ)
    (U : nativeJetFiniteFamilies m f T κ ρ s r dirs)
    (μ : ∀ l, VectorMeasure (Address l) ℂ)
    (hU : ∀ l, U.val l = (μ l).map (fun z => site ∘ address l z)) :
    U ∈ nativeJetLatticeFamilies m f T κ ρ s r dirs site := by
  intro l E hE hdisj
  rw [hU l, VectorMeasure.map_apply _ (measurable_of_countable _) hE]
  have hpre : (fun z => site ∘ address l z) ⁻¹' E = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun z hz =>
      disjoint_left.mp hdisj hz (mem_range_self (address l z))
  rw [hpre, VectorMeasure.empty]

/-- The derivative-labelled norm restricted to signed lattice coefficients.
It uses the same engineering factors, two diameter moments and spatial weight
as the continuum norm in the same chart. -/
@[expose] noncomputable def nativeJetLatticeRealNorm {I : Type*} (m : ℕ) (f : I → ℕ)
    (T κ ρ s r : ℝ) (dirs : ∀ l, Fin (f l) → List (Fin 2)) (site : ℤ × ℤ → ℝ × ℝ)
    (U : nativeJetLatticeFamilies m f T κ ρ s r dirs site) : ℝ :=
  nativeJetFamilyRealNorm m f T κ ρ s r dirs U.val

/-- Nonnegativity on the lattice coefficient carrier. -/
theorem nativeJetLatticeRealNorm_nonneg {I : Type*} (m : ℕ) (f : I → ℕ)
    (T κ ρ s r : ℝ) (dirs : ∀ l, Fin (f l) → List (Fin 2)) (site : ℤ × ℤ → ℝ × ℝ)
    (U : nativeJetLatticeFamilies m f T κ ρ s r dirs site) :
    0 ≤ nativeJetLatticeRealNorm m f T κ ρ s r dirs site U :=
  ENNReal.toReal_nonneg

/-- Triangle inequality for signed differences in the lattice convention. -/
theorem nativeJetLatticeRealNorm_sub_le {I : Type*} (m : ℕ) (f : I → ℕ)
    (T κ ρ s r : ℝ) (dirs : ∀ l, Fin (f l) → List (Fin 2)) (site : ℤ × ℤ → ℝ × ℝ)
    (U V W : nativeJetLatticeFamilies m f T κ ρ s r dirs site) :
    let N := nativeJetLatticeRealNorm m f T κ ρ s r dirs site
    N (U - W) ≤ N (U - V) + N (V - W) :=
  nativeJetFamilyRealNorm_sub_le m f T κ ρ s r dirs U.val V.val W.val

end TiltedIsing.Impl.Reference.Packet7R1
