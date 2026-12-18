-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelPreparation

import Mathlib.Tactic

/-! # Local child coefficients in the old-unit sine input -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

/-- The old-local address splits into the onsite masses and the prescribed
sine slopes with their kinetic coefficients added. -/
theorem KernelChart.oldLocal_sine_value (D : KernelChart) (hD : D.loc = .sine)
    {j : ℕ} (H : Hist j) (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    let c := (H (Fin.last j)).1
    let z := KernelChart.z H
    let s := infraredScale D.shell j
    (D.oldLocal H).value n l x =
      (∑ w, (jetLocalQuadratic D.p w JetMultiIndex.zero ((s : ℂ) * c.1 w)).value n l x) +
      (∑ wa : Fin 2 × Fin 2, (c.2.1 wa.1 wa.2 + z * D.unitJet wa.1 wa.2) *
        (sineSlope D.p wa.1 wa.2).value n l x) := by
  intro c z s
  unfold KernelChart.oldLocal KernelChart.kin KernelChart.embed
  rw [hD]
  simp only [JetKernel.add, JetKernel.finSum, JetKernel.smul, JetKernel.localize, mul_zero]
  simp only [jetLocalQuartic, jetLocalQuadratic, JetKernel.onsite, zero_mul,
    ite_self, dite_eq_ite, Finset.sum_const_zero, add_zero, zero_add]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro wa _
  rw [add_mul]

/-- The kinetic-subtraction address carries the negative kinetic
coefficient independently of the old-local address. -/
theorem KernelChart.kin_sub_sine_value (D : KernelChart) (hD : D.loc = .sine)
    (j : ℕ) (z : ℂ) (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    ((D.kin j z).smul (-1)).value n l x =
      ∑ wa : Fin 2 × Fin 2, (-(z * D.unitJet wa.1 wa.2)) *
        (sineSlope D.p wa.1 wa.2).value n l x := by
  unfold KernelChart.kin KernelChart.embed
  rw [hD]
  simp only [JetKernel.add, JetKernel.finSum, JetKernel.smul, JetKernel.localize, mul_zero]
  simp only [jetLocalQuartic, jetLocalQuadratic, JetKernel.onsite, zero_mul,
    ite_self, dite_eq_ite, Finset.sum_const_zero, add_zero, zero_add, neg_mul, one_mul,
    Finset.sum_neg_distrib]

/-- The inserted quartic in the previous field units has coefficient
`(1 + z)^2 * λ` on the same onsite word. -/
theorem oldUnitQuartic_eq (p : Fin 2 → ℝ × ℝ) (ζ c : ℂ) :
    (jetLocalQuartic p c).normalize ζ⁻¹ = jetLocalQuartic p (ζ ^ 2 * c) := by
  apply JetKernel.ext_value
  funext n l x
  simp only [JetKernel.normalize, inv_inv, jetLocalQuartic, JetKernel.onsite]
  split_ifs with h hsite
  · subst n
    rw [mul_assoc]
  · simp
  · simp

end TiltedIsing.Impl.RG.Packet3
