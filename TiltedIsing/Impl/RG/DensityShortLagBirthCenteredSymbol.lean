-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagBirthTrim
public import TiltedIsing.Impl.RG.RouteBReferenceReceivingConserving
import TiltedIsing.Impl.RG.RouteBReferenceUntrimmedMarginal
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import all TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalTrimScaling

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- The identity on the two diagonal tests determines the centered
symbol at every conserving test of the actual receiving marginal. -/
theorem shortLag_receivingSymbol_centered_of_marginals
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : Fin 3)
    (J K : JetKernel D.p) (hJ : J.ReferenceFlavorNeutral) (hK : K.ReferenceFlavorNeutral)
    {R : ℝ}
    (hDiag : ∀ (i : Fin 2) (q : Fin 2 → ℝ × ℝ),
      (∀ l, momentumNorm (q l) ≤ R) → jetQuasiMomentum (jetQuadraticLabels i) q = 0 →
      J.symbol 1 (jetQuadraticLabels i) q =
        K.symbol 1 (jetQuadraticLabels i) q - K.symbol 1 (jetQuadraticLabels i) 0)
    (hPrepared : ∀ n a x, HasSum (fun t : Pt => X.sourcePrepared (j+1)
      [(selectedPatchFourierCoord t,e)] n a x) (J.value n a x))
    (hRaw : ∀ n a x, HasSum (fun t : Pt => sourceRGRawNormalize (1 + (X.history (j+1)).2)
      (orderedField (X.paired j) (X.sourcePrepared j) [(selectedPatchFourierCoord t,e)]) n a x)
      (K.value n a x))
    (n : ℕ) (a : Fin (n+2) → Fin 4) (q : Fin (n+2) → ℝ × ℝ)
    (hq : ∀ l, momentumNorm (q l) ≤ R)
    (hcons : ∑ l, infraredPhysicalMomenta D.p a q l = 0) :
    J.symbol (n+1) a q = K.symbol (n+1) a q - if n = 0 then K.symbol (n+1) a 0 else 0 := by
  cases n with
  | zero =>
    simp only [ite_true]
    by_cases hCharge : ∑ l, referenceFlavorCharge (a l) = 0
    · obtain ⟨i, π, rfl⟩ := referenceQuadraticLabels_cases a hCharge
      let u := q ∘ π.symm
      have hu : (∑ l, infraredPhysicalMomenta D.p (jetQuadraticLabels i) u l) = 0 := by
        rw [← Equiv.sum_comp π (fun l => infraredPhysicalMomenta D.p (jetQuadraticLabels i) u l)]
        simpa only [infraredPhysicalMomenta, Function.comp_apply, u, Equiv.symm_apply_apply] using hcons
      rw [jetPhysicalMomentum_sum] at hu
      have hNeutral : ∑ l, referenceFlavorCharge (jetQuadraticLabels i l) = 0 := by
        fin_cases i <;> decide
      have hBase := referenceWordMomentum_eq_zero_of_flavorNeutral D.p
        (fun l => (jetQuadraticLabels i l, JetMultiIndex.zero)) hNeutral
      have hRec := hu.symm ▸ reference_zero_reciprocal
      rw [hBase, zero_add] at hu
      have hRec₀ : InfraredReciprocalMomentum
          (jetWordMomentum D.p (fun l => (jetQuadraticLabels i l, JetMultiIndex.zero)) +
            jetQuasiMomentum (jetQuadraticLabels i) 0) := by
        rw [hBase, zero_add]
        simpa only [jetQuasiMomentum, Pi.zero_apply, smul_zero, Finset.sum_const_zero] using
          reference_zero_reciprocal
      have hEq : u ∘ π = q := funext fun l => congrArg q (π.symm_apply_apply l)
      have hEq₀ : (0 : Fin 2 → ℝ × ℝ) ∘ π = 0 := rfl
      rw [← hEq, J.symbol_permute 1 _ _ hRec π, K.symbol_permute 1 _ _ hRec π,
        ← hEq₀, K.symbol_permute 1 _ _ hRec₀ π, hDiag i u (fun l => hq (π.symm l)) hu, mul_sub]
    · rw [hJ.symbol_eq_zero a q hCharge, hK.symbol_eq_zero a q hCharge,
        hK.symbol_eq_zero a 0 hCharge, sub_zero]
  | succ n =>
    simp only [Nat.succ_ne_zero, ite_false, sub_zero]
    unfold JetKernel.symbol
    apply Finset.sum_congr rfl
    intro m _
    congr 1
    apply tsum_congr
    intro x
    let α := fun l => (a l, m l)
    exact congrArg (fun z : ℂ => z * _)
      (X.zeroTransfer_succ_value_eq_untrimmed_of_degree_ne_two j e J K (by omega)
        α x.val (hPrepared _ α x.val) (hRaw _ α x.val))

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
