-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceVacuumJetLabels
public import TiltedIsing.Impl.Reference.W4FirstShellSupportHalf
import all TiltedIsing.Impl.RG.RouteBReferenceVacuumJetLabels

/-! # Constant incoming momentum for the absolute child mass -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- The chirality and colour parameters of the incoming readout recover
every sampled field label using the zero jet. -/
theorem routeBVacuumZeroJetLabel_decode (D : AdaptedInfraredCutoffData) (l : Fin 4) :
    let β := (routeBVacuumJetLegEquiv D (l, JetMultiIndex.zero)).1
    ((routeBVacuumJetLegEquiv D).symm (β, JetMultiIndex.zero)).1 = l := by
  intro β
  exact congrArg Prod.fst ((routeBVacuumJetLegEquiv D).symm_apply_apply (l, JetMultiIndex.zero))

/-- A common lattice quasi-momentum on a neutral word has zero total
physical momentum, so it is admissible for the reciprocal-lattice
branch of the incoming Fourier readout with zero source momenta. -/
theorem infraredPhysicalMomenta_sum_constant_of_neutral
    (p : Fin 2 → ℝ × ℝ) {n : ℕ} (α : Fin n → Fin 4) (q : ℝ × ℝ)
    (h : ∑ l, referenceFlavorCharge (α l) = 0) :
    ∑ l, infraredPhysicalMomenta p α (fun _ => q) l = 0 := by
  rw [infraredPhysicalMomenta_sum_of_neutral p α (fun _ => q) h, ← Finset.sum_smul]
  have hCharge (a : Fin 4) : jetLabelSign a = (referenceFlavorCharge a 0 : ℝ) +
      (referenceFlavorCharge a 1 : ℝ) := by
    fin_cases a <;> norm_num [jetLabelSign, referenceFlavorCharge,
      jetKernelOneStepFlavorCharge, infraredLabelFlavor]
  have h₀ : (∑ l, referenceFlavorCharge (α l) 0) = 0 := by
    simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun h 0
  have h₁ : (∑ l, referenceFlavorCharge (α l) 1) = 0 := by
    simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun h 1
  simp only [hCharge, Finset.sum_add_distrib, ← Int.cast_sum, h₀, h₁,
    Int.cast_zero, add_zero, zero_smul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
