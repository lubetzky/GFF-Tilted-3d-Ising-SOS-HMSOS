-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralGridPieces
public import TiltedIsing.Impl.RG.ReferenceLatticeChiralSourceField
import Mathlib.Tactic

/-! # The localized Fourier coefficients of the split sum to the source -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Summing the normalized moments of the disjoint spatial pieces recovers
the coefficient used by the unsplit source matrix. -/
theorem referenceLatticeChiralGridPiece_sum_moment
    {ι : Type*} [Fintype ι]
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.det ≠ 0)
    (t δ : ℝ) {n : ℕ} (hδ : 0 < δ) (ht : t = δ * n)
    (hB : (t • S).det ≠ 0) (e : ι ≃ Fin n × Fin n)
    (A : (ℤ × ℤ) →₀ ℂ) (p : ℤ × ℤ) :
    (∑ i, referenceLatticeChiralFieldMoment (t • S) hB
      (referenceLatticeChiralGridPiece S δ (e i) (referenceLatticeChiralSourceField (t • S) A))
      p 0) = A p := by
  classical
  let B := t • S
  let D := ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB)
  let μ : Measure (ℝ × ℝ) := volume.restrict D
  let F := referenceLatticeChiralSourceField B A
  let P := fun i => referenceLatticeChiralGridPiece S δ (e i) F
  let phase := fun x => referenceLatticeChiralPhase B p x *
    referenceLatticeChiralPhase B (referenceLatticeInversion 0) x
  have hpc : Continuous phase := by
    unfold phase referenceLatticeChiralPhase momentumPairing
    fun_prop
  have hpn (x : ℝ × ℝ) : ‖phase x‖ = 1 := by
    simp [phase, referenceLatticeChiralPhase, Complex.norm_exp, Complex.mul_re]
  have hFI : Integrable F μ := by
    apply ((referenceLatticeChiralSourceField_continuous B A).continuousOn.integrableOn_compact
      (ZSpan.fundamentalDomain_isBounded (referenceLatticePeriodBasis B hB)).isCompact_closure).mono_set
      subset_closure
  have hI (i) : Integrable (fun x => phase x * P i x) μ :=
    (hFI.indicator (referenceLatticeChiralGridBox_measurableSet S δ (e i))).bdd_mul
      (c := 1) hpc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => (hpn x).le)
  rw [← referenceLatticeChiralSourceField_moment B hB A p]
  change (∑ i, (∫ x, phase x * P i x ∂μ) / (referenceLatticeVolume B : ℂ)) =
    (∫ x, phase x * F x ∂μ) / (referenceLatticeVolume B : ℂ)
  rw [← Finset.sum_div, ← integral_finsetSum _ (fun i _ => hI i)]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (ZSpan.fundamentalDomain_measurableSet
    (referenceLatticePeriodBasis B hB))] with x hx
  rw [← Finset.mul_sum]
  have hh := referenceLatticeChiralGridPiece_sum_apply S hS t δ hδ ht hB e F
    (fun z => z) rfl x hx
  rw [show (∑ i, P i x) = F x from hh]

end TiltedIsing.Impl.RG
