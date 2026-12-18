-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingMarginal
public import TiltedIsing.Impl.Reference.PlaneLabelSum
import all TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalTrimScaling
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior

/-! # Conserving receiving tests for the matched one-source invariant -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference.Packet7R1

/-- Flavor neutrality reduces conserving quadratic tests to the two
canonical diagonals. Exterior permutation gives the same equality
in reverse order, including its sign. -/
theorem routeB_receiving_quadratic_symbol_eq_of_diagonals
    {p : Fin 2 → ℝ × ℝ} (J K : JetKernel p) (hJ : J.ReferenceFlavorNeutral)
    (hK : K.ReferenceFlavorNeutral) {R : ℝ}
    (hDiag : ∀ (i : Fin 2) (q : Fin 2 → ℝ × ℝ),
      (∀ l, momentumNorm (q l) ≤ R) → jetQuasiMomentum (jetQuadraticLabels i) q = 0 →
      J.symbol 1 (jetQuadraticLabels i) q = K.symbol 1 (jetQuadraticLabels i) q)
    (a : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ)
    (hq : ∀ l, momentumNorm (q l) ≤ R)
    (hcons : ∑ l, infraredPhysicalMomenta p a q l = 0) :
    J.symbol 1 a q = K.symbol 1 a q := by
  by_cases hcharge : ∑ l, referenceFlavorCharge (a l) = 0
  · obtain ⟨i, π, rfl⟩ := referenceQuadraticLabels_cases a hcharge
    let u := q ∘ π.symm
    have hu : (∑ l, infraredPhysicalMomenta p (jetQuadraticLabels i) u l) = 0 := by
      rw [← Equiv.sum_comp π (fun l => infraredPhysicalMomenta p (jetQuadraticLabels i) u l)]
      simpa only [infraredPhysicalMomenta, Function.comp_apply, u, Equiv.symm_apply_apply]
        using hcons
    rw [jetPhysicalMomentum_sum] at hu
    have hMomentum := hu
    have hCharge : ∑ l, referenceFlavorCharge (jetQuadraticLabels i l) = 0 := by
      fin_cases i <;> decide
    rw [referenceWordMomentum_eq_zero_of_flavorNeutral _ _ hCharge, zero_add] at hu
    have hRec : InfraredReciprocalMomentum
        (jetWordMomentum p (fun l => (jetQuadraticLabels i l, JetMultiIndex.zero)) +
          jetQuasiMomentum (jetQuadraticLabels i) u) := hMomentum.symm ▸ reference_zero_reciprocal
    have he : u ∘ π = q := funext fun l => congrArg q (π.symm_apply_apply l)
    rw [← he, J.symbol_permute 1 _ _ hRec π, K.symbol_permute 1 _ _ hRec π,
      hDiag i u (fun l => hq (π.symm l)) hu]
  · rw [hJ.symbol_eq_zero a q hcharge, hK.symbol_eq_zero a q hcharge]

/-- Transport the untrimmed plane identity to the prepared kernel on the
receiving disc. Higher degrees retain their actual marginal coefficients. -/
theorem routeB_receiving_planeLeafSymbolInv_of_untrimmed
    (D : AdaptedInfraredCutoffData) {I : Type*} (deg : I → ℕ)
    (col : ∀ l, Fin (deg l) → Bool × Bool) (dirs : ∀ l, Fin (deg l) → List (Fin 2))
    (U : ∀ l, MeasureTheory.VectorMeasure ((Fin (deg l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (j : ℕ) (c : ℕ → ℂ) (J K : JetKernel D.shell.p)
    (hHigher : ∀ n, n ≠ 2 → ∀ a x, J.value n a x = K.value n a x)
    (hBilinear : ∀ (a : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ),
      (∀ l, momentumNorm (D.A (q l)) < 2 * infraredScale D.shell j) →
      (∑ l, infraredPhysicalMomenta D.shell.p a q l) = 0 →
      J.symbol 1 a q = K.symbol 1 a q)
    (hInv : PlaneLeafSymbolInv D deg col dirs U j c K) :
    PlaneLeafSymbolInv D deg col dirs U j c J := by
  intro d a q hq hcons
  have hEq : J.symbol (d+1) a q = K.symbol (d+1) a q := by
    cases d with
    | zero => exact hBilinear a q hq hcons
    | succ d =>
      unfold JetKernel.symbol
      simp only [hHigher (d+1+2) (by omega)]
  rw [hEq]
  exact hInv d a q hq hcons

end TiltedIsing.Impl.RG.Packet3
