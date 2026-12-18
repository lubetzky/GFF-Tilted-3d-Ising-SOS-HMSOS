-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartKineticGain
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelHistory
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import Mathlib.Tactic

/-! # Folded subtraction in the second prepared input

The comparison uses the same pretrim kernel and incoming history. The
counterterm discrepancy is an extra quadratic input to the signed second
contraction. It has zero direct local readout. -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The signed difference of the local kinetic subtractions, in incoming
normalized field units. The native stencil is added back to the centered
input's remainder. -/
noncomputable def chartSecondInputDefect (D : InfraredShellData) (z : ℂ) :
    JetKernel chartCellFermi :=
  ((chartFoldedKinetic z).add (((chartCellCandidate D).kin 1 z).smul (-1))).normalize (1 + z)

/-- Preparation with the folded subtraction on a common supplied kernel.
Here the quartic is already in cell units and is inserted in normalized
field units. -/
noncomputable def chartSecondFoldedInput (h : Hist 1) (V : JetKernel chartCellFermi) :
    JetKernel chartCellFermi :=
  let z := KernelChart.z h
  ((V.add ((chartFoldedKinetic z).smul (-1))).normalize (1 + z)).add
    (jetLocalQuartic chartCellFermi (h (Fin.last 1)).1.2.2)

/-- Exact signed preparation at shell one, including for the actual
successor from the top common shell. -/
theorem chartSecondInput_eq_folded_add_defect (D : InfraredShellData)
    (h : Hist 1) (V : JetKernel chartCellFermi) :
    (chartCellCandidate D).input h V =
      (chartSecondFoldedInput h V).add (chartSecondInputDefect D (KernelChart.z h)) := by
  apply JetKernel.ext_value
  funext n l x
  simp only [KernelChart.input, one_ne_zero, ite_false, chartSecondFoldedInput,
    chartSecondInputDefect, JetKernel.add, JetKernel.normalize, JetKernel.smul]
  have hq :
      (jetLocalQuartic (chartCellCandidate D).p (h (Fin.last 1)).1.2.2).value n l x =
        (jetLocalQuartic chartCellFermi (h (Fin.last 1)).1.2.2).value n l x := rfl
  rw [hq]
  ring

/-- At each degree other than two the normalized counterterm
discrepancy has zero coefficient. -/
theorem chartSecondInputDefect_value_eq_zero_of_degree_ne (D : InfraredShellData)
    (z : ℂ) (n : ℕ) (hn : n ≠ 2) (l : Fin n → JetLeg) (x : Fin n → Position) :
    (chartSecondInputDefect D z).value n l x = 0 := by
  classical
  have hs (p : Fin 2 → ℝ × ℝ) (ω a : Fin 2) :
      (sineSlope p ω a).value n l x = 0 := by
    change jetAntisymmetrize _ n l x = _
    rcases n with _ | _ | _ | n <;>
      simp_all [jetAntisymmetrize, jetRestoreRelative]
  have hf (ω : Fin 2) :
      (chartFoldedKineticComponent ω z).value n l x = 0 := by
    change jetAntisymmetrize _ n l x = _
    rcases n with _ | _ | _ | n <;>
      simp_all [jetAntisymmetrize, jetRestoreRelative]
  have hp : (chartCellCandidate D).loc = .sine := rfl
  simp only [chartSecondInputDefect, JetKernel.normalize, JetKernel.add, JetKernel.smul,
    chartFoldedKinetic, JetKernel.finSum, hf, KernelChart.kin, KernelChart.embed, hp]
  simp [JetKernel.localize, JetKernel.finSum, JetKernel.add,
    jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite, hs]

/-- The carried defect has no quartic contribution at the outgoing origin. -/
theorem chartSecondInputDefect_quartic (D : InfraredShellData) (z : ℂ) (s : ℝ) :
    ((chartSecondInputDefect D z).localReadout s).quartic = 0 := by
  simp [JetKernel.localReadout, JetKernel.symbol, chartSecondInputDefect_value_eq_zero_of_degree_ne]

/-- Its measured scalar first jet vanishes. The difference of the two
Fourier jets is taken before differentiating. -/
theorem chartSecondInputDefect_slope_of_finiteAt (D : InfraredShellData) (z : ℂ)
    {κ ρ s : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hF : (chartFoldedKinetic z).FiniteAt κ ρ s)
    (hC : ((chartCellCandidate D).kin 1 z).FiniteAt κ ρ s) (ω a : Fin 2) :
    ((chartSecondInputDefect D z).localReadout s).slope ω a = 0 := by
  let q (t : ℝ) := fun _ : Fin 2 => t • jetMomentumBasis a
  change deriv (fun t : ℝ => (chartSecondInputDefect D z).symbol 1 (jetQuadraticLabels ω) (q t)) 0 = 0
  have h (t : ℝ) :
      (chartSecondInputDefect D z).symbol 1 (jetQuadraticLabels ω) (q t) =
        (1 + z)⁻¹ * (chartCellKineticSymbol ω z (t • jetMomentumBasis a) -
          ((chartCellCandidate D).kin 1 z).symbol 1 (jetQuadraticLabels ω) (q t)) := by
    let C : JetKernel chartCellFermi := (chartCellCandidate D).kin 1 z
    have hc : C.FiniteAt κ ρ s := hC
    rw [chartSecondInputDefect, JetKernel.symbol_normalize]
    norm_num only [Nat.reduceAdd, Nat.reduceDiv, pow_one]
    change (1 + z)⁻¹ * ((chartFoldedKinetic z).add (C.smul (-1))).symbol
      (0 + 1) (jetQuadraticLabels ω) (q t) = _
    rw [hF.symbol_add (hc.smul (-1)) hκ.le hρ hs 0, JetKernel.symbol_smul,
      chartFoldedKinetic_symbol]
    change (1 + z)⁻¹ * (_ + (-1 : ℂ) * C.symbol 1 (jetQuadraticLabels ω) (q t)) =
      (1 + z)⁻¹ * (_ - C.symbol 1 (jetQuadraticLabels ω) (q t))
    ring
  simp_rw [h]
  have hd := ((chartCellKineticSymbol_hasDerivAt ω a z).sub
    (chartCenteredKinetic_hasDerivAt D 1 ω a z)).const_mul (1 + z)⁻¹
  simpa only [q, Pi.sub_apply, sub_self, mul_zero] using hd.deriv

end TiltedIsing.Impl.Reference.GMT17Native
