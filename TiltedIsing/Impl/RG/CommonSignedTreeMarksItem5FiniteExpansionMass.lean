-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteExpansion

import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Absolute mass after evaluation of the complete signed fibres -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5FiniteExpansion

/-- Each complete signed coefficient is evaluated before taking its norm. -/
noncomputable def mass (E : Item5FiniteExpansion) : ℝ :=
  ∑ i ∈ E.window, ‖E.coefficient i‖

/-- Norm of a fixed coefficient multiplying every address. -/
theorem mass_scale (z : ℂ) (E : Item5FiniteExpansion) :
    (scale z E).mass = ‖z‖ * E.mass := by
  simp only [mass, scale, norm_mul, Finset.mul_sum]

/-- A disjoint union retains the absolute mass of each occurrence family. -/
theorem mass_bind {ι : Type} (s : Finset ι) (E : ι → Item5FiniteExpansion) :
    (bind s E).mass = ∑ i ∈ s, (E i).mass := by
  simp only [mass, bind, Finset.sum_sigma]

/-- Factor the absolute mass over ordered children, with no loss of
multiplicity and no assumptions about nonvanishing of any child. -/
theorem mass_product {ι : Type} [Fintype ι] (E : ι → Item5FiniteExpansion) :
    (product E).mass = ∏ i, (E i).mass := by
  classical
  unfold mass product
  simp only [norm_prod]
  exact (Finset.prod_univ_sum (fun i => (E i).window) (fun i u => ‖(E i).coefficient u‖)).symm

/-- A selection of an occurrence of activity zero has zero absolute mass,
including a selected child whose signed sum would vanish by cancellation. -/
theorem mass_scale_eq_zero_of_eq_zero (z : ℂ) (E : Item5FiniteExpansion)
    (hz : z = 0) : (scale z E).mass = 0 := by
  rw [mass_scale, hz, norm_zero, zero_mul]

end TiltedIsing.Impl.RG.Packet3.Item5FiniteExpansion
