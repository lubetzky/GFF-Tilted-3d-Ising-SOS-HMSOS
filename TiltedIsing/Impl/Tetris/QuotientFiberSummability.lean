-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.QuotientPositiveBudget

@[expose] public section

open scoped Classical

namespace TiltedIsing.Impl.Tetris

private def finsetSitesEquivBool {α : Type*} [Fintype α] [DecidableEq α] :
    Finset α ≃ (α → Bool) where
  toFun D v := decide (v ∈ D)
  invFun f := Finset.univ.filter fun v => f v = true
  left_inv D := by
    ext v
    simp
  right_inv f := by
    funext v
    cases h : f v <;> simp [h]

private theorem quotientFiberSupportFinset_eq_iff (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (σ : QuotientOneStepFiber Q h)
    (D : Finset (TransverseQuotientSites Q)) :
    quotientFiberDefectSupportFinset Q h σ = D ↔
      quotientFiberDefectSupport Q h σ = (D : Set (TransverseQuotientSites Q)) := by
  constructor
  · intro hs
    have hcoe : (quotientFiberDefectSupportFinset Q h σ :
        Set (TransverseQuotientSites Q)) = (D : Set (TransverseQuotientSites Q)) :=
      congrArg (fun E : Finset (TransverseQuotientSites Q) =>
        (E : Set (TransverseQuotientSites Q))) hs
    simpa [quotientFiberDefectSupportFinset] using hcoe
  · intro hs
    apply Finset.coe_injective
    simpa [quotientFiberDefectSupportFinset] using hs

private noncomputable def quotientFiberSupportFinsetEquiv (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)) :
    {σ : QuotientOneStepFiber Q h // quotientFiberDefectSupportFinset Q h σ = D} ≃
      {σ : QuotientOneStepFiber Q h //
        quotientFiberDefectSupport Q h σ = (D : Set (TransverseQuotientSites Q))} where
  toFun σ := ⟨σ.1, (quotientFiberSupportFinset_eq_iff Q h σ.1 D).mp σ.2⟩
  invFun σ := ⟨σ.1, (quotientFiberSupportFinset_eq_iff Q h σ.1 D).mpr σ.2⟩
  left_inv σ := by apply Subtype.ext; rfl
  right_inv σ := by apply Subtype.ext; rfl

private theorem quotientFiberSupport_activity (β : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)) :
    (∑' σ : {s : QuotientOneStepFiber Q h //
      quotientFiberDefectSupportFinset Q h s = D},
        ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h σ.1)) =
      quotientDefectActivity β Q h (D : Set (TransverseQuotientSites Q)) := by
  rw [quotientDefectActivity]
  exact (quotientFiberSupportFinsetEquiv Q h D).tsum_eq
    (fun σ => ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h σ.1))

/-- The unrestricted quotient Boltzmann series is the finite sum of its exact-support
activities. The indexing by the finite support finsets includes disconnected and whole-quotient
supports (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotientFiberBoltzmannENNReal_eq_support_sum (β : ℝ)
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q) :
    (∑' σ : QuotientOneStepFiber Q h,
      ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h σ)) =
      ∑' D : Finset (TransverseQuotientSites Q),
        quotientDefectActivity β Q h (D : Set (TransverseQuotientSites Q)) := by
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  letI : Fintype (Finset (TransverseQuotientSites Q)) :=
    Fintype.ofEquiv (TransverseQuotientSites Q → Bool) finsetSitesEquivBool.symm
  let g : QuotientOneStepFiber Q h → Finset (TransverseQuotientSites Q) :=
    quotientFiberDefectSupportFinset Q h
  let f : QuotientOneStepFiber Q h → ENNReal := fun σ =>
    ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h σ)
  calc
    _ = ∑' D : Finset (TransverseQuotientSites Q),
          ∑' σ : g ⁻¹' {D}, f σ.1 :=
        (ENNReal.tsum_fiberwise f g).symm
    _ = ∑' D : Finset (TransverseQuotientSites Q),
          quotientDefectActivity β Q h (D : Set (TransverseQuotientSites Q)) := by
        rw [tsum_fintype, tsum_fintype]
        apply Finset.sum_congr rfl
        intro D hD
        have hact := quotientFiberSupport_activity β Q h D
        change (∑' σ : {s : QuotientOneStepFiber Q h // g s = D}, f σ) = _
        simpa [f] using hact

/-- For every sufficiently large inverse temperature, the actual Boltzmann weights on the
unrestricted quotient fiber are summable. The threshold is independent of the quotient;
finiteness of the support carrier makes the resulting partition bound quotient-dependent, as
permitted by the truncation statement (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotientFiberBoltzmannWeight_summable :
    ∃ β₀ : ℝ, ∀ (β : ℝ) (Q : FiniteTransverseQuotient)
      (h : QuotientPeriodicHeight Q), β₀ ≤ β →
      Summable (quotientFiberBoltzmannWeight β Q h) := by
  obtain ⟨β₀, hactivity⟩ := quotientActivities_allSupports
  refine ⟨β₀, ?_⟩
  intro β Q h hβ
  classical
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  letI : Fintype (Finset (TransverseQuotientSites Q)) :=
    Fintype.ofEquiv (TransverseQuotientSites Q → Bool) finsetSitesEquivBool.symm
  let b : Finset (TransverseQuotientSites Q) → ℝ := fun D =>
    2 * Real.exp (2 * Real.exp (-β / 64) *
      (quotientReferenceArrowCount Q h D : ℝ) - β * (D.card : ℝ))
  have hb (D : Finset (TransverseQuotientSites Q)) : 0 ≤ b D := by positivity [b]
  have hfiniteSum :
      (∑' D : Finset (TransverseQuotientSites Q),
        quotientDefectActivity β Q h (D : Set (TransverseQuotientSites Q))) ≤
      ENNReal.ofReal (∑ D ∈ (Finset.univ : Finset (Finset (TransverseQuotientSites Q))), b D) := by
    rw [tsum_fintype]
    rw [ENNReal.ofReal_sum_of_nonneg (fun D _ => hb D)]
    apply Finset.sum_le_sum
    intro D hD
    exact hactivity β Q h D hβ
  have htotalBound :
      (∑' σ : QuotientOneStepFiber Q h,
        ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h σ)) ≤
      ENNReal.ofReal (∑ D ∈ (Finset.univ : Finset (Finset (TransverseQuotientSites Q))), b D) := by
    rw [quotientFiberBoltzmannENNReal_eq_support_sum]
    exact hfiniteSum
  have htotalNeTop :
      (∑' σ : QuotientOneStepFiber Q h,
        ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h σ)) ≠ ⊤ := by
    have hfin : ENNReal.ofReal
        (∑ D ∈ (Finset.univ : Finset (Finset (TransverseQuotientSites Q))), b D) < ⊤ :=
      ENNReal.ofReal_lt_top
    exact (lt_of_le_of_lt htotalBound hfin).ne
  let fNN : QuotientOneStepFiber Q h → NNReal := fun σ =>
    ⟨quotientFiberBoltzmannWeight β Q h σ, (quotientFiberBoltzmannWeight_pos β Q h σ).le⟩
  have hcoe (σ : QuotientOneStepFiber Q h) :
      (fNN σ : ENNReal) = ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h σ) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (quotientFiberBoltzmannWeight_pos β Q h σ).le]
    rfl
  have hseriesNeTop : (∑' σ, (fNN σ : ENNReal)) ≠ ⊤ := by
    simpa only [hcoe] using htotalNeTop
  have hsumNN : Summable (fun σ : QuotientOneStepFiber Q h => (fNN σ : ℝ)) :=
    (ENNReal.tsum_coe_ne_top_iff_summable_coe).mp hseriesNeTop
  have hfun :
      (fun σ : QuotientOneStepFiber Q h => (fNN σ : ℝ)) =
        quotientFiberBoltzmannWeight β Q h := by
    funext σ
    rfl
  exact hfun ▸ hsumNN

end TiltedIsing.Impl.Tetris

end
