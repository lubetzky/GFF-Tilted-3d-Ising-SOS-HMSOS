-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetHistoryEquiv
public import TiltedIsing.Impl.Interface.ReplacementPatchHistorySum
public import TiltedIsing.Impl.Interface.FirstFiberQuotientGas
public import TiltedIsing.Impl.Sos.ActualLayerQuotientBridge
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Weighted expansion of the complete interface history sum

Reindex the compatible-component sum by complete histories, then split each complete history
into its actual lower SOS history and the dependent third-stage history fiber
(the proof of Proposition 3.25 [`prop:interface-positive-budget`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Lower histories in the physical patch obtained by forgetting the third-stage states from a
complete history in the same patch. -/
noncomputable def interfaceBudgetCompleteHistory_lowerFootprintsIn
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (X : @InterfaceCompleteHistoriesIn n Θ₁ Θ₂ φ hφ W) :
    InterfaceLowerHistoriesIn (φ := φ) (hφ := hφ) W := by
  classical
  refine ⟨X.1.lower, ?_⟩
  intro C q hq
  let d : InterfaceBaseObject X.1.lower X.1.verticalDefects := Sum.inl C
  let B := (interfaceBaseOverlapGraph X.1.lower X.1.verticalDefects).connectedComponentMk d
  have hmember : d ∈ B.supp :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff B d).mpr rfl
  rcases hq with ⟨r, hr, rfl⟩
  apply X.2 B
  refine ⟨r, Set.mem_iUnion₂.mpr ⟨d, hmember, ?_⟩, rfl⟩
  exact hr

/-- The fiber of complete histories over one actual lower history, retaining all supported
third-stage states and their reconstructed interface. -/
abbrev InterfacePositiveBudgetLowerFiber
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (h : InterfaceLowerHistoriesIn (φ := φ) (hφ := hφ) W) :=
  {X : @InterfaceCompleteHistoriesIn n Θ₁ Θ₂ φ hφ W // X.1.lower = h.1}

/-- Sigma decomposition of the complete-history carrier by its lower SOS history. Each dependent
fiber consists of the third-stage families supported in `W` over that fixed lower history. -/
noncomputable def interfaceBudgetCompleteHistoryLowerSigmaEquiv
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :
    @InterfaceCompleteHistoriesIn n Θ₁ Θ₂ φ hφ W ≃
      Σ h : InterfaceLowerHistoriesIn (φ := φ) (hφ := hφ) W,
        InterfacePositiveBudgetLowerFiber (φ := φ) (hφ := hφ) W h where
  toFun X :=
    ⟨interfaceBudgetCompleteHistory_lowerFootprintsIn W X, ⟨X, rfl⟩⟩
  invFun p := p.2.1
  left_inv X := rfl
  right_inv p := by
    rcases p with ⟨h, ⟨X, hX⟩⟩
    have hcoord : interfaceBudgetCompleteHistory_lowerFootprintsIn W X = h := by
      apply Subtype.ext
      exact hX
    refine Sigma.ext hcoord ?_
    cases hcoord
    rfl

/-- A family of fully admissible quotient one-step states supported on the prescribed separated
sets. This is the ordered carrier used for the pointwise third-stage gas decomposition. -/
abbrev InterfacePositiveBudgetVerticalGasFamily (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (k : ℕ)
    (D : Fin k → Set (TransverseQuotientSites Q)) :=
  {I : Fin k → Cube → Bool //
    ∀ i, IsQuotientModification Q (I i) h (D i) ∧ AdmissibleOneStep (I i)}

/-- The actual quotient one-step states with disagreement support equal to the union of the
prescribed supports. -/
abbrev InterfacePositiveBudgetVerticalGasFiber (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (k : ℕ)
    (D : Fin k → Set (TransverseQuotientSites Q)) :=
  {σ : QuotientOneStepFiber Q h //
    quotientFiberDefectSupport Q h σ = ⋃ i, D i}

/-- A quotient one-step state whose representative support is the stated union is precisely a
modification on that union. This converts the support fiber into the input expected by
`InterfaceVerticalGas`'s unique-decomposition clause. -/
theorem interfacePositiveBudgetVerticalFiber_modification
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q) (k : ℕ)
    (D : Fin k → Set (TransverseQuotientSites Q))
    (σ : InterfacePositiveBudgetVerticalGasFiber Q h k D) :
    IsQuotientModification Q σ.1.1 h (⋃ i, D i) := by
  have hfinite := quotientFiberDefectSupport_finite Q h σ.1
  have hfin :
      (quotientFiberDefectSupportFinset Q h σ.1 : Set (TransverseQuotientSites Q)) =
        ⋃ i, D i := by
    ext v
    change v ∈ hfinite.toFinset ↔ v ∈ ⋃ i, D i
    rw [hfinite.mem_toFinset]
    exact Iff.of_eq (congrArg (fun A : Set (TransverseQuotientSites Q) => v ∈ A) σ.2)
  refine ⟨σ.1.2.1, σ.1.2.2.1, σ.1.2.2.2, ?_⟩
  rw [quotientFiberDefectSupport_lift, hfin]

/-- Insert a supported family into the unique quotient state on the union. -/
noncomputable def interfacePositiveBudgetVerticalGasFamily_insert
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q) (k : ℕ)
    (D : Fin k → Set (TransverseQuotientSites Q))
    (hsep : QuotientPairwiseSeparatedSupports Q D) :
    InterfacePositiveBudgetVerticalGasFamily Q h k D →
      InterfacePositiveBudgetVerticalGasFiber Q h k D := by
  classical
  let gas := interfaceVerticalGas Q h
  intro I
  let hi := gas.1 k D I.1 hsep (fun i => (I.2 i).1)
  exact ⟨⟨combineQuotientPatches Q h D I.1,
      ⟨hi.1.1, hi.1.2.1, hi.1.2.2.1⟩⟩,
    quotientFiberDefectSupport_eq_of_modification Q h
      (combineQuotientPatches Q h D I.1) (⋃ i, D i) hi.1⟩

/-- Delete the uniquely reconstructed family from a state in the supported quotient fiber. -/
noncomputable def interfacePositiveBudgetVerticalGasFamily_delete
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q) (k : ℕ)
    (D : Fin k → Set (TransverseQuotientSites Q))
    (hsep : QuotientPairwiseSeparatedSupports Q D) :
    InterfacePositiveBudgetVerticalGasFiber Q h k D →
      InterfacePositiveBudgetVerticalGasFamily Q h k D := by
  classical
  let gas := interfaceVerticalGas Q h
  intro σ
  let hmod := interfacePositiveBudgetVerticalFiber_modification Q h k D σ
  let huniq := gas.2 k D σ.1.1 hsep hmod
  exact ⟨Classical.choose huniq, (Classical.choose_spec huniq).1.1⟩

/-- Pointwise fiber equivalence supplied by `InterfaceVerticalGas`: separated supported one-step
states insert into the unique quotient fiber state on their union, and unique decomposition is
the inverse. Its energy theorem below is the exact third-stage additivity used in the weighted
history expansion. -/
noncomputable def interfacePositiveBudgetVerticalGasFamilyEquiv
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q) (k : ℕ)
    (D : Fin k → Set (TransverseQuotientSites Q))
    (hsep : QuotientPairwiseSeparatedSupports Q D) :
    InterfacePositiveBudgetVerticalGasFamily Q h k D ≃
      InterfacePositiveBudgetVerticalGasFiber Q h k D where
  toFun := interfacePositiveBudgetVerticalGasFamily_insert Q h k D hsep
  invFun := interfacePositiveBudgetVerticalGasFamily_delete Q h k D hsep
  left_inv I := by
    apply Subtype.ext
    let gas := interfaceVerticalGas Q h
    let hi := gas.1 k D I.1 hsep (fun i => (I.2 i).1)
    let huniq := gas.2 k D (combineQuotientPatches Q h D I.1) hsep hi.1
    have hI :
        (∀ i, IsQuotientModification Q (I.1 i) h (D i) ∧
          AdmissibleOneStep (I.1 i)) ∧
          combineQuotientPatches Q h D I.1 = combineQuotientPatches Q h D I.1 :=
      ⟨I.2, rfl⟩
    have hchosen := Classical.choose_spec huniq
    have heq := huniq.unique hI hchosen.1
    exact heq.symm
  right_inv σ := by
    apply Subtype.ext
    apply Subtype.ext
    let gas := interfaceVerticalGas Q h
    let hmod := interfacePositiveBudgetVerticalFiber_modification Q h k D σ
    let huniq := gas.2 k D σ.1.1 hsep hmod
    have hchosen := Classical.choose_spec huniq
    change combineQuotientPatches Q h D (Classical.choose huniq) = σ.1.1
    exact hchosen.1.2

/-- The inserted quotient-fiber state is exactly the gas combination. -/
theorem interfacePositiveBudgetVerticalGasFamilyEquiv_config
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q) (k : ℕ)
    (D : Fin k → Set (TransverseQuotientSites Q))
    (hsep : QuotientPairwiseSeparatedSupports Q D)
    (I : InterfacePositiveBudgetVerticalGasFamily Q h k D) :
    (interfacePositiveBudgetVerticalGasFamilyEquiv Q h k D hsep I).1.1 =
      combineQuotientPatches Q h D I.1 := by
  simp [interfacePositiveBudgetVerticalGasFamilyEquiv,
    interfacePositiveBudgetVerticalGasFamily_insert]

/-- The quotient fiber equivalence preserves the sum of the isolated third-stage excesses. -/
theorem interfacePositiveBudgetVerticalGasFamilyEquiv_excess
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q) (k : ℕ)
    (D : Fin k → Set (TransverseQuotientSites Q))
    (hsep : QuotientPairwiseSeparatedSupports Q D)
    (I : InterfacePositiveBudgetVerticalGasFamily Q h k D) :
    quotientPreimageExcessOn Q
        (interfacePositiveBudgetVerticalGasFamilyEquiv Q h k D hsep I).1.1
        (⋃ i, D i) =
      ∑ i, quotientPreimageExcessOn Q (I.1 i) (D i) := by
  let gas := interfaceVerticalGas Q h
  let hi := gas.1 k D I.1 hsep (fun i => (I.2 i).1)
  rw [interfacePositiveBudgetVerticalGasFamilyEquiv_config]
  exact hi.2.2

/-- Boltzmann weight of a family of supported third-stage quotient states. -/
def interfacePositiveBudgetVerticalGasFamilyWeight
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q) (t : ℝ) (k : ℕ)
    (D : Fin k → Set (TransverseQuotientSites Q))
    (I : InterfacePositiveBudgetVerticalGasFamily Q h k D) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-t * ∑ i,
    (quotientPreimageExcessOn Q (I.1 i) (D i) : ℝ)))

/-- Boltzmann weight of the combined supported quotient-fiber state. -/
def interfacePositiveBudgetVerticalGasFiberWeight
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q) (t : ℝ) (k : ℕ)
    (D : Fin k → Set (TransverseQuotientSites Q))
    (σ : InterfacePositiveBudgetVerticalGasFiber Q h k D) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-t *
    (quotientPreimageExcessOn Q σ.1.1 (⋃ i, D i) : ℝ)))

/-- The quotient gas equivalence preserves the third-stage Boltzmann weight by exact excess
additivity. -/
theorem interfacePositiveBudgetVerticalGasFamilyWeight_eq
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q) (t : ℝ) (k : ℕ)
    (D : Fin k → Set (TransverseQuotientSites Q))
    (hsep : QuotientPairwiseSeparatedSupports Q D)
    (I : InterfacePositiveBudgetVerticalGasFamily Q h k D) :
    interfacePositiveBudgetVerticalGasFamilyWeight Q h t k D I =
      interfacePositiveBudgetVerticalGasFiberWeight Q h t k D
        (interfacePositiveBudgetVerticalGasFamilyEquiv Q h k D hsep I) := by
  unfold interfacePositiveBudgetVerticalGasFamilyWeight
    interfacePositiveBudgetVerticalGasFiberWeight
  rw [interfacePositiveBudgetVerticalGasFamilyEquiv_excess]
  simp only [Nat.cast_sum]

/-- Reindex the nonnegative third-stage sum over supported state families as a sum over the
unique combined quotient fiber states. -/
theorem interfacePositiveBudgetVerticalGasFamily_tsum_eq_fiber
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q) (t : ℝ) (k : ℕ)
    (D : Fin k → Set (TransverseQuotientSites Q))
    (hsep : QuotientPairwiseSeparatedSupports Q D) :
    ∑' I : InterfacePositiveBudgetVerticalGasFamily Q h k D,
      interfacePositiveBudgetVerticalGasFamilyWeight Q h t k D I =
    ∑' σ : InterfacePositiveBudgetVerticalGasFiber Q h k D,
      interfacePositiveBudgetVerticalGasFiberWeight Q h t k D σ := by
  let e := interfacePositiveBudgetVerticalGasFamilyEquiv Q h k D hsep
  calc
    _ = ∑' I : InterfacePositiveBudgetVerticalGasFamily Q h k D,
        interfacePositiveBudgetVerticalGasFiberWeight Q h t k D (e I) := by
          apply tsum_congr
          intro I
          exact interfacePositiveBudgetVerticalGasFamilyWeight_eq Q h t k D hsep I
    _ = ∑' σ : InterfacePositiveBudgetVerticalGasFiber Q h k D,
        interfacePositiveBudgetVerticalGasFiberWeight Q h t k D σ :=
          Equiv.tsum_eq e _

/-- The complete-history Boltzmann weight. -/
def interfacePositiveBudgetHistoryWeight (t : ℝ)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-t * X.excess))

/-- The third-stage Boltzmann factor over a fixed lower history. -/
def interfacePositiveBudgetVerticalWeight (t : ℝ)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-t *
    ((TiltedIsing.isingEnergy n X.interface : ℝ) -
      TiltedIsing.isingEnergy n X.lower.finalSurface)))

/-- The three-stage energy identity turns a complete-history weight into the product of its
lower-history and third-stage weights. -/
theorem interfacePositiveBudgetHistoryWeight_factor
    (t : ℝ) (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    interfacePositiveBudgetHistoryWeight t X =
      ENNReal.ofReal (Real.exp (-t * X.lower.excess)) *
        interfacePositiveBudgetVerticalWeight t X := by
  rw [interfacePositiveBudgetHistoryWeight, interfacePositiveBudgetVerticalWeight,
    CompleteInterfaceHistory.excess_eq_stages]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 1
  ring_nf

/-- The first coordinate of `Fᵀᴵ_t(W)` is exactly the weighted sum over complete histories in
`W`. This is `Equiv.tsum_eq` along the collection/history equivalence; the weight is preserved
by the additive component-energy identity. -/
theorem interfacePositiveBudgetComponentSum_eq_historySum
    (t : ℝ)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :
    (interfacePositiveBudgetComponentCoefficients (φ := φ) (hφ := hφ) t).1 W =
      ∑' X : @InterfaceCompleteHistoriesIn n Θ₁ Θ₂ φ hφ W,
        interfacePositiveBudgetHistoryWeight t X.1 := by
  let e := interfaceBudgetCompatibleCollectionHistoryEquiv
    (φ := φ) (hφ := hφ) W
  have hweight (S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W) :
      interfaceCompatibleComponentCollectionWeight (φ := φ) t S.1 =
        interfacePositiveBudgetHistoryWeight t (e S).1 := by
    unfold interfaceCompatibleComponentCollectionWeight interfacePositiveBudgetHistoryWeight
    rw [interfaceBudgetCompatibleCollectionHistoryEquiv_energy]
  change (∑' S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W,
      interfaceCompatibleComponentCollectionWeight (φ := φ) t S.1) = _
  calc
    _ = ∑' S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W,
        interfacePositiveBudgetHistoryWeight t (e S).1 := by
          apply tsum_congr
          intro S
          exact hweight S
    _ = ∑' X : @InterfaceCompleteHistoriesIn n Θ₁ Θ₂ φ hφ W,
        interfacePositiveBudgetHistoryWeight t X.1 :=
          Equiv.tsum_eq e (fun X => interfacePositiveBudgetHistoryWeight t X.1)

/-- The complete history sum splits into a lower-history sum whose summand is the lower Boltzmann
weight times the third-stage fiber sum. The outer decomposition uses `Equiv.tsum_eq`; the
dependent decomposition uses `ENNReal.tsum_sigma'`; the final factorization is the exact energy
identity above. -/
theorem interfacePositiveBudgetComponentSum_sigmaExpansion
    (t : ℝ)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :
    (interfacePositiveBudgetComponentCoefficients (φ := φ) (hφ := hφ) t).1 W =
      ∑' h : InterfaceLowerHistoriesIn (φ := φ) (hφ := hφ) W,
        ENNReal.ofReal (Real.exp (-t * h.1.excess)) *
          ∑' X : InterfacePositiveBudgetLowerFiber (φ := φ) (hφ := hφ) W h,
            interfacePositiveBudgetVerticalWeight t X.1.1 := by
  rw [interfacePositiveBudgetComponentSum_eq_historySum]
  let e := interfaceBudgetCompleteHistoryLowerSigmaEquiv
    (φ := φ) (hφ := hφ) W
  let f : (Σ h : InterfaceLowerHistoriesIn (φ := φ) (hφ := hφ) W,
      InterfacePositiveBudgetLowerFiber (φ := φ) (hφ := hφ) W h) → ℝ≥0∞ :=
    fun p => interfacePositiveBudgetHistoryWeight t p.2.1.1
  calc
    _ = ∑' p : Σ h : InterfaceLowerHistoriesIn (φ := φ) (hφ := hφ) W,
        InterfacePositiveBudgetLowerFiber (φ := φ) (hφ := hφ) W h, f p := by
          calc
            _ = ∑' X : @InterfaceCompleteHistoriesIn n Θ₁ Θ₂ φ hφ W, f (e X) := by
              apply tsum_congr
              intro X
              change interfacePositiveBudgetHistoryWeight t X.1 =
                interfacePositiveBudgetHistoryWeight t X.1
              rfl
            _ = ∑' p : Σ h : InterfaceLowerHistoriesIn (φ := φ) (hφ := hφ) W,
                InterfacePositiveBudgetLowerFiber (φ := φ) (hφ := hφ) W h, f p :=
                  Equiv.tsum_eq e f
    _ = ∑' h : InterfaceLowerHistoriesIn (φ := φ) (hφ := hφ) W,
        ∑' X : InterfacePositiveBudgetLowerFiber (φ := φ) (hφ := hφ) W h,
          f ⟨h, X⟩ := ENNReal.tsum_sigma' f
    _ = ∑' h : InterfaceLowerHistoriesIn (φ := φ) (hφ := hφ) W,
        ENNReal.ofReal (Real.exp (-t * h.1.excess)) *
          ∑' X : InterfacePositiveBudgetLowerFiber (φ := φ) (hφ := hφ) W h,
            interfacePositiveBudgetVerticalWeight t X.1.1 := by
          apply tsum_congr
          intro h
          rw [← ENNReal.tsum_mul_left]
          apply tsum_congr
          intro X
          change interfacePositiveBudgetHistoryWeight t X.1.1 = _
          rw [interfacePositiveBudgetHistoryWeight_factor, X.2]

end

/-!
## Weighted complete-history expansion

```lean
theorem interfacePositiveBudgetComponentSum_sigmaExpansion
    (t : ℝ)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :
    (interfacePositiveBudgetComponentCoefficients (φ := φ) (hφ := hφ) t).1 W =
      ∑' h : InterfaceLowerHistoriesIn (φ := φ) (hφ := hφ) W,
        ENNReal.ofReal (Real.exp (-t * h.1.excess)) *
          ∑' X : InterfacePositiveBudgetLowerFiber (φ := φ) (hφ := hφ) W h,
            interfacePositiveBudgetVerticalWeight t X.1.1
```

* `W` is the finite physical patch and the outer coefficient is the positive compatible-component
  sum over its assigned footprints.
* `h` ranges over the actual lower SOS histories whose component footprints are in `W`.
* The inner dependent fiber consists of complete interface histories with that exact lower history;
  its `X.1.1` is the complete history retaining its supported third-stage states.
* The prefactor is the lower-history Boltzmann weight; `interfacePositiveBudgetHistoryWeight_factor`
  is the exact energy identity that separates it from the third-stage weight.
* `Equiv.tsum_eq` uses the compatible-collection/complete-history Equiv, then the sigma carrier
  Equiv and `ENNReal.tsum_sigma'` perform the lower-history decomposition.
* For every fixed separated family of quotient supports, the separate
  `interfacePositiveBudgetVerticalGasFamilyEquiv` is the insertion/unique-deletion Equiv from
  `InterfaceVerticalGas`; its excess and `tsum` theorems preserve the third-stage weight.

-/
end TiltedIsing.Impl.Interface

end
