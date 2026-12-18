-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedFiberProduct

/-! # The configuration-space mixed gas identity

Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]. A fiber state is a spin configuration, whose actual
changed-column components are available. Neither the support family
nor its connected decomposition is an additional state label.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Actual finite-modification HMSOS configurations with the source
available-support restriction, Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]. -/
def HMSOSConfigurationFiber (φ : PlanarFootprintReference) (A : Set (Finset Square)) :=
  {σ : Cube → Bool // IsAdmissiblePreimage σ (TiltedIsing.columnHeight φ.spin) ∧
    HMSOSLocalMonotonicity σ ∧ ∃ F : AvailableDefectFamily A,
      PlaneDiffSupport σ (TiltedIsing.columnHeight φ.spin) = (F.val.biUnion id : Set Square)}

/-- The finite changed-column support is intrinsic to the configuration. -/
def hmsosConfigurationSupport (φ : PlanarFootprintReference) (A : Set (Finset Square))
    (σ : HMSOSConfigurationFiber φ A) : Finset Square :=
  ((σ.property.2.2.choose.val.biUnion id).finite_toSet.subset
    σ.property.2.2.choose_spec.subset).toFinset


/-- Its coercion is exactly the disagreement set. -/
theorem hmsosConfigurationSupport_coe (φ : PlanarFootprintReference) (A : Set (Finset Square))
    (σ : HMSOSConfigurationFiber φ A) :
    (hmsosConfigurationSupport φ A σ : Set Square) =
      PlaneDiffSupport σ.val (TiltedIsing.columnHeight φ.spin) := Set.Finite.coe_toFinset _

/-- Compatibility identifies the actual square-star components uniquely. -/
theorem availableDefectFamily_components {A : Set (Finset Square)} (F : AvailableDefectFamily A) :
    supportComponentFamily (F.val.biUnion id) = F.val := by
  apply supportComponentFamily_eq_of_connectedSeparated
  · intro D hD
    exact (F.property.1.1 D hD).1
  · intro D hD
    exact (F.property.1.1 D hD).2
  · intro D hD E hE hne x hx y hy
    have hh := F.property.1.2 hD hE hne
    exact ⟨fun he => hh ⟨x,hx,y,hy,Or.inl he⟩,fun he => hh ⟨x,hx,y,hy,Or.inr he⟩⟩

/-- The fixed-family configuration fibers, before forgetting their
intrinsically determined support family. -/
abbrev HMSOSConfigurationFamilyData (φ : PlanarFootprintReference) (A : Set (Finset Square)) :=
  Σ F : AvailableDefectFamily A, HMSOSFixedFamilyFiber φ (supportFamilyEnum F.val)

/-- Forget the family and keep the actual spin configuration. -/
def hmsosForgetFamily (φ : PlanarFootprintReference) (A : Set (Finset Square))
    (p : HMSOSConfigurationFamilyData φ A) : HMSOSConfigurationFiber φ A :=
  ⟨p.2.val,p.2.property.1,p.2.property.2.2,
    p.1,p.2.property.2.1.trans (supportFamilyEnum_union_coe p.1.val)⟩

/-- No two different connected-support families label the same fiber
configuration (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
theorem hmsosForgetFamily_injective (φ : PlanarFootprintReference) (A : Set (Finset Square)) :
    Function.Injective (hmsosForgetFamily φ A) := by
  rintro ⟨F,σ⟩ ⟨G,τ⟩ he
  have hστ : σ.val = τ.val := congrArg Subtype.val he
  have hU : F.val.biUnion id = G.val.biUnion id := by
    apply Finset.coe_injective
    calc
      _ = PlaneDiffSupport σ.val (TiltedIsing.columnHeight φ.spin) :=
        ((supportFamilyEnum_union_coe F.val).symm.trans σ.property.2.1.symm)
      _ = PlaneDiffSupport τ.val (TiltedIsing.columnHeight φ.spin) := congrArg (fun σ => PlaneDiffSupport σ (TiltedIsing.columnHeight φ.spin)) hστ
      _ = _ := τ.property.2.1.trans (supportFamilyEnum_union_coe G.val)
  have hFG : F = G := Subtype.ext
    ((availableDefectFamily_components F).symm.trans
      ((congrArg supportComponentFamily hU).trans (availableDefectFamily_components G)))
  subst G
  exact congrArg (Sigma.mk F) (Subtype.ext hστ)

/-- Every configuration in the source fiber has its connected-support
family, with no condition on summability or excess. -/
theorem hmsosForgetFamily_surjective (φ : PlanarFootprintReference) (A : Set (Finset Square)) :
    Function.Surjective (hmsosForgetFamily φ A) := by
  intro σ
  obtain ⟨F,hF⟩ := σ.property.2.2
  exact ⟨⟨F,⟨σ.val,σ.property.1,
    hF.trans (supportFamilyEnum_union_coe F.val).symm,σ.property.2.1⟩⟩,Subtype.ext rfl⟩

/-- The actual configuration-space-to-support-family equivalence. -/
def hmsosConfigurationFamilyEquiv (φ : PlanarFootprintReference) (A : Set (Finset Square)) :
    HMSOSConfigurationFamilyData φ A ≃ HMSOSConfigurationFiber φ A :=
  Equiv.ofBijective (hmsosForgetFamily φ A)
    ⟨hmsosForgetFamily_injective φ A,hmsosForgetFamily_surjective φ A⟩

/-- The actual finite-modification HMSOS fiber partition function,
using excess on its intrinsic changed-column support, Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]. -/
def hmsosConfigurationPartition (φ : PlanarFootprintReference) (β : ℝ)
    (A : Set (Finset Square)) : ENNReal :=
  ∑' σ : HMSOSConfigurationFiber φ A,
    defectBoltzmannWeight β (preimageExcessOn σ.val (hmsosConfigurationSupport φ A σ))

/-- The fiber partition function equals the factorized support gas.
The support family is recovered from each configuration, so no
configuration multiplicities are introduced. -/
theorem hmsosConfigurationPartition_eq_supportGas (φ : PlanarFootprintReference) (β : ℝ)
    (A : Set (Finset Square)) :
    hmsosConfigurationPartition φ β A = hmsosSupportGas φ β A := by
  let e := hmsosConfigurationFamilyEquiv φ A
  have hs (p : HMSOSConfigurationFamilyData φ A) :
      hmsosConfigurationSupport φ A (e p) = planeFamilySupport (supportFamilyEnum p.1.val) := by
    apply Finset.coe_injective
    rw [hmsosConfigurationSupport_coe, planeFamilySupport_eq_iUnion]
    exact p.2.property.2.1
  have hconn (F : AvailableDefectFamily A) :
      ∀ i, SqStarConnected (supportFamilyEnum F.val i : Set Square) :=
    fun i => (F.property.1.1 _ (supportFamilyEnum_mem F.val i)).2
  have hsep (F : AvailableDefectFamily A) : PairwiseSeparatedSupports (supportFamilyEnum F.val) := by
    apply supportFamilyEnum_pairwiseSeparated
    intro D hD E hE hne x hx y hy
    have hh := F.property.1.2 hD hE hne
    exact ⟨fun he => hh ⟨x,hx,y,hy,Or.inl he⟩,fun he => hh ⟨x,hx,y,hy,Or.inr he⟩⟩
  calc
    _ = ∑' p : HMSOSConfigurationFamilyData φ A,
        defectBoltzmannWeight β (preimageExcessOn p.2.val
          (planeFamilySupport (supportFamilyEnum p.1.val))) := by
      unfold hmsosConfigurationPartition
      rw [← e.tsum_eq]
      apply tsum_congr
      intro p
      rw [hs]
      rfl
    _ = ∑' F : AvailableDefectFamily A,
        hmsosFixedFamilyPartition φ β (supportFamilyEnum F.val) := by
      rw [ENNReal.tsum_sigma']
      rfl
    _ = ∑' F : AvailableDefectFamily A,
        ∏ i, hmsosDefectActivity φ β (supportFamilyEnum F.val i) := by
      apply tsum_congr
      intro F
      exact hmsosFixedFamilyPartition_eq_activityProduct φ β _ (hconn F) (hsep F)
    _ = hmsosSupportGas φ β A := by
      apply tsum_congr
      intro F
      calc
        _ = ∏ D : ↥F.val, hmsosDefectActivity φ β D.val :=
          Equiv.prod_comp (Fintype.equivFin ↥F.val).symm _
        _ = _ := by
          have hu : (Finset.univ : Finset ↥F.val) = F.val.attach := by ext D; simp
          rw [hu, Finset.prod_attach]

/-- The source mixed-gas identity literally on its configuration fiber,
Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`], supplementing the component-grouping node. -/
theorem mixedLocality_configurationGas (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (A : Set (Finset Square)) :
    hmsosConfigurationPartition φ β A =
      ∑' G : TilingPatternCollection φ,
        ∏ P ∈ G.val, restrictedMixedCoefficient φ β hR A P := by
  rw [hmsosConfigurationPartition_eq_supportGas]
  exact (mixedLocality_gas φ β hR A).2

end
end TiltedIsing.Impl.Lozenge

/-!
## Configuration bridge for `st:mixed-locality-gas`

```lean
theorem mixedLocality_configurationGas (φ : PlanarFootprintReference) (β : ℝ)
 (hR: 2 ≤ historyRadius β) (A: Set (Finset Square)):
 hmsosConfigurationPartition φ β A =
 ∑' G: TilingPatternCollection φ,
 ∏ P ∈ G.val, restrictedMixedCoefficient φ β hR A P
```

* Fixed monotone reference and temperature: `φ`, `β`, and the source history-radius regime `hR`.
* Available-support restriction: arbitrary `A`, including the finite restrictions.
* Configuration partition function: `hmsosConfigurationPartition`, a sum over actual spin configurations with admissibility, the two HMSOS monotonicities, finite changed-column support, and available connected components.
* Physical weight: `defectBoltzmannWeight` of `preimageExcessOn` on the exact changed-column support.
* No extra family labels: `hmsosForgetFamily_injective` recovers the family as the square-star components; `hmsosConfigurationFamilyEquiv` is a bijection.
* Fiber-to-support identity: `hmsosConfigurationPartition_eq_supportGas`; each fixed-family partition factors into the actual HMSOS activities.
* Pattern-gas identity: the displayed conclusion sums products of `restrictedMixedCoefficient` over `TilingPatternCollection φ`, retaining disjoint triangle supports and permitting boundary contacts.
* No extra summability or numerical hypotheses: all partition sums are in `ENNReal`.
-/
