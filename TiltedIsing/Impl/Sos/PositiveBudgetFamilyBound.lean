-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PositiveBudgetGasSummation
public import TiltedIsing.Impl.Sos.PositiveBudgetLayerSums

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris
open scoped Classical

/-- Distinct members of a compatible quotient family have distinct supports. -/
theorem sosBudget_quotientSupport_injOn {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)}
    (F : Finset (SosAxisQuotientDefectCode i h)) (hs : sosQuotientAxisFamilySeparated F) :
    Set.InjOn (fun c : SosAxisQuotientDefectCode i h =>
      quotientFiberDefectSupportFinset (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h c.state)
      (F : Set _) := by
  intro a ha b hb he
  by_contra hne
  obtain ⟨q, hq⟩ := a.supportNonempty
  have he' : quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h a.state =
      quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h b.state := by
    rw [← quotientFiberDefectSupportFinset_coe_eq, ← quotientFiberDefectSupportFinset_coe_eq]
    exact congrArg (fun D : Finset (TransverseQuotientSites
      (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)) => (D : Set (TransverseQuotientSites
        (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)))) he
  exact hs a ha b hb hne q hq q (he' ▸ hq) (Or.inl rfl)

/-- Summing the retained quotient codes on one support can only decrease its actual activity.
The code retains transverse monotonicity and the finite physical carrier. -/
theorem sosBudget_codeActivity_le {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))
    (t : ℝ) (D : Finset (TransverseQuotientSites (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))) :
    (∑' c : {c : SosAxisQuotientDefectCode i h //
      quotientFiberDefectSupportFinset (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h c.state = D},
      ENNReal.ofReal (quotientFiberBoltzmannWeight t
        (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h c.1.state)) ≤
      quotientDefectActivity t (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h (D : Set _) := by
  classical
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ i
  let enc : {c : SosAxisQuotientDefectCode i h //
      quotientFiberDefectSupportFinset Q h c.state = D} →
      {q : QuotientOneStepFiber Q h // quotientFiberDefectSupport Q h q = (D : Set _)} :=
    fun c => ⟨c.1.state, by
      rw [← quotientFiberDefectSupportFinset_coe_eq, c.2]⟩
  have hinj : Function.Injective enc := by
    intro a b he
    apply Subtype.ext
    apply sosAxisQuotientDefectCode_ext
    exact congrArg Subtype.val he
  exact ENNReal.tsum_comp_le_tsum_of_injective hinj
    (fun q => ENNReal.ofReal (quotientFiberBoltzmannWeight t Q h q.1))

/-- The sum over compatible quotient code families in an allowed collection of supports is
bounded by the corresponding gas of actual one-defect activities. This is precisely the
nonnegative candidate-sum step in applying the one-step budget twice. -/
theorem sosBudget_quotientFamilySum_le_activityGas
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))
    (t : ℝ)
    (S : Finset (Finset (TransverseQuotientSites (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))))
    (allowed : Set (TransverseQuotientSites (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)) → Prop)
    (hvalid : ∀ c : SosAxisQuotientDefectCode i h,
      allowed (quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h c.state) →
        quotientFiberDefectSupportFinset (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h c.state ∈ S) :
    (∑' F : {F : Finset (SosAxisQuotientDefectCode i h) //
        sosQuotientAxisFamilySeparated F ∧
        ∀ c ∈ F, allowed (quotientFiberDefectSupport
          (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h c.state)},
      ∏ c ∈ F.1, ENNReal.ofReal (quotientFiberBoltzmannWeight t
        (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h c.state)) ≤
    ∑ F ∈ S.powerset.filter QuotientActualSupportsCompatible,
      ∏ D ∈ F, quotientDefectActivity t
        (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h (D : Set _) := by
  classical
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ i
  let supp : SosAxisQuotientDefectCode i h → Finset (TransverseQuotientSites Q) :=
    fun c => quotientFiberDefectSupportFinset Q h c.state
  have hv (F : Finset (SosAxisQuotientDefectCode i h))
      (hF : sosQuotientAxisFamilySeparated F ∧
        ∀ c ∈ F, allowed (quotientFiberDefectSupport Q h c.state)) :
      F.image supp ∈ S.powerset.filter QuotientActualSupportsCompatible := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro D hD
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hD
      exact hvalid c (hF.2 c hc)
    · intro D hD E hE hne q hq r hr hqr
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hD
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hE
      have hab : a ≠ b := fun he => hne (congrArg supp he)
      have hqa : q ∈ quotientFiberDefectSupport Q h a.state := by
        rw [← quotientFiberDefectSupportFinset_coe_eq]
        exact hq
      have hrb : r ∈ quotientFiberDefectSupport Q h b.state := by
        rw [← quotientFiberDefectSupportFinset_coe_eq]
        exact hr
      exact hF.1 a ha b hb hab q hqa r hrb hqr
  exact (sosBudget_familySum_le_activityGas supp
    (fun c => ENNReal.ofReal (quotientFiberBoltzmannWeight t Q h c.state))
    (S.powerset.filter QuotientActualSupportsCompatible) _
    (fun F hF => sosBudget_quotientSupport_injOn F hF.1) hv).trans (by
      apply Finset.sum_le_sum
      intro F hF
      apply Finset.prod_le_prod'
      intro D hD
      exact sosBudget_codeActivity_le h t D)

end TiltedIsing.Impl.Sos

end
