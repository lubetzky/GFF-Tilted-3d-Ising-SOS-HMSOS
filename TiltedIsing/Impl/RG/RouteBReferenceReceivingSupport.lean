-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceUntrimmedMarginal
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickExactSupport
public import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import all TiltedIsing.Impl.RG.CoefficientRgReferenceVertexMomentum
import TiltedIsing.Impl.RG.JetKernelPairingEquivalence
import Mathlib.Tactic

/-! # Exact momentum support after the singleton receiving subtraction -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem neutralQuadratic_conserves_of_carrier
    {p : Fin 2 → ℝ × ℝ} {R : ℝ} (hR : R < Real.pi)
    (a : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ)
    (hCharge : ∑ l, referenceFlavorCharge (a l) = 0)
    (hc : JetPhysicalCarrier p R a q) :
    ∑ l, infraredPhysicalMomenta p a q l = 0 := by
  apply reciprocalMomentum_eq_zero_of_norm_lt hc.2
  rw [jetPhysicalMomentum_sum, referenceWordMomentum_eq_zero_of_flavorNeutral p _ hCharge,
    zero_add, jetQuasiMomentum, Fin.sum_univ_two]
  have hLeg (l : Fin 2) : ‖jetLabelSign (a l) • q l‖ ≤ R := by
    have hUnit : ‖jetLabelSign (a l) • q l‖ = ‖q l‖ := by
      unfold jetLabelSign
      split <;> simp
    rw [hUnit]
    exact (norm_le_referenceMomentumNorm (q l)).trans (hc.1 l)
  exact (norm_add_le _ _).trans_lt ((add_le_add (hLeg 0) (hLeg 1)).trans_lt (by linarith))

/-- The receiving singleton inherits exact momentum support through
the unchanged higher degrees and the neutral two-leg carrier. -/
theorem Item5PrimitivePrefix.zeroTransfer_succ_exactMomentumSupport_of_untrimmed
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : Fin 3)
    (J K : JetKernel D.p) {R : ℝ} (hR : R < Real.pi)
    (hJ : J.ReferenceFlavorNeutral) (hK : K.ExactMomentumSupport R)
    (hPrepared : ∀ n a x, HasSum (fun t : Pt => X.sourcePrepared (j+1)
      [(selectedPatchFourierCoord t,e)] n a x) (J.value n a x))
    (hRaw : ∀ n a x, HasSum (fun t : Pt => sourceRGRawNormalize (1 + (X.history (j+1)).2)
      (orderedField (X.paired j) (X.sourcePrepared j) [(selectedPatchFourierCoord t,e)]) n a x)
      (K.value n a x)) :
    J.ExactMomentumSupport R := by
  intro n a q hq hn
  by_cases hTwo : n = 1
  · subst n
    apply neutralQuadratic_conserves_of_carrier hR a q _ hq
    by_contra hc
    exact hn (hJ.symbol_eq_zero a q hc)
  · apply hK n a q hq
    suffices hSym : J.symbol n a q = K.symbol n a q from hSym ▸ hn
    unfold JetKernel.symbol
    apply Finset.sum_congr rfl
    intro m _
    congr 1
    apply tsum_congr
    intro x
    let α : Fin (n+1) → JetLeg := fun l => (a l,m l)
    exact congrArg (fun z : ℂ => z * _)
      (X.zeroTransfer_succ_value_eq_untrimmed_of_degree_ne_two j e J K (by omega)
        α x.val (hPrepared _ α x.val) (hRaw _ α x.val))

/-- The canonical untrimmed symbol comparison propagates exact momentum
support to the actual prepared receiving marginal. -/
theorem Item5PrimitivePrefix.zeroTransfer_succ_exactMomentumSupport_of_canonical
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : Fin 3)
    (J K L : JetKernel D.p) {R : ℝ} (hR : R < Real.pi)
    (hJ : J.ReferenceFlavorNeutral) (hL : L.ExactMomentumSupport R)
    (hPrepared : ∀ n a x, HasSum (fun t : Pt => X.sourcePrepared (j+1)
      [(selectedPatchFourierCoord t,e)] n a x) (J.value n a x))
    (hRaw : ∀ n a x, HasSum (fun t : Pt => sourceRGRawNormalize (1 + (X.history (j+1)).2)
      (orderedField (X.paired j) (X.sourcePrepared j) [(selectedPatchFourierCoord t,e)]) n a x)
      (K.value n a x))
    (hSym : ∀ (k : ℕ) (α : Fin (2*k+2) → Fin 4) (q : Fin (2*k+2) → ℝ × ℝ),
      K.symbol (2*k+1) α q = (1 + (X.history (j+1)).2)⁻¹ ^ (k+1) * L.symbol (2*k+1) α q) :
    J.ExactMomentumSupport R := by
  refine X.zeroTransfer_succ_exactMomentumSupport_of_untrimmed j e J K hR hJ ?_ hPrepared hRaw
  intro n α q hq hn
  have hDegree : 2 ≤ n+1 ∧ Even (n+1) ∧ InfraredBalancedLabels α := by
    by_contra h
    exact hn (K.symbol_eq_zero_of_not_supported n α q h)
  obtain ⟨r,hr⟩ := hDegree.2.1
  have he : n = 2*(r-1)+1 := by omega
  subst n
  apply hL _ α q hq
  intro hz
  exact hn (by rw [hSym, hz, mul_zero])

end TiltedIsing.Impl.RG.Packet3
