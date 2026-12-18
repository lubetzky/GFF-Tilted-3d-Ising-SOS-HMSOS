-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedLocalityGas
public import TiltedIsing.Impl.Tetris.CompatibleFamily

/-! # Configuration fibers behind the HMSOS support gas

Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]: polymer factorization applies to actual one-step
preimages with both HMSOS monotonicity constraints. This module
retains configurations and their localized excess Boltzmann weights.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Actual HMSOS modifications on a fixed support, §3.1 [`sec:hmsos`]. -/
def HMSOSDefects (φ : PlanarFootprintReference) (D : Finset Square) :=
  {σ : Cube → Bool // IsPlaneModification σ (TiltedIsing.columnHeight φ.spin) D ∧
    HMSOSLocalMonotonicity σ}

/-- The excess index is determined by the configuration, rather than
an extra decoration in the fiber, eq. (2.8) [`eq:activity`]. -/
def hmsosDefectEnergyEquiv (φ : PlanarFootprintReference) (D : Finset Square) :
    (Σ E : ℕ, HMSOSOneStepPreimages (TiltedIsing.columnHeight φ.spin) D E) ≃ HMSOSDefects φ D where
  toFun p := ⟨p.2.val, ⟨⟨p.2.property.1.1,
    (defectSupport_eq_planeDiffSupport _ _ p.2.property.1.1).symm.trans p.2.property.1.2.1⟩,
    p.2.property.2⟩⟩
  invFun σ := ⟨preimageExcessOn σ.val D, ⟨σ.val,
    ⟨⟨σ.property.1.1,(defectSupport_eq_planeDiffSupport _ _ σ.property.1.1).trans
      σ.property.1.2,rfl⟩,σ.property.2⟩⟩⟩
  left_inv p := by
    rcases p with ⟨E,σ,hσ⟩
    have henergy := hσ.1.2.2
    cases henergy
    rfl
  right_inv σ := by apply Subtype.ext; rfl

/-- The actual HMSOS activity is the configuration partition
on its one-support fiber, Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]. -/
theorem hmsosDefectActivity_eq_tsum_configurations (φ : PlanarFootprintReference)
    (β : ℝ) (D : Finset Square) :
    hmsosDefectActivity φ β D =
      ∑' σ : HMSOSDefects φ D, defectBoltzmannWeight β (preimageExcessOn σ.val D) := by
  have hf (E : ℕ) : (HMSOSOneStepPreimages (TiltedIsing.columnHeight φ.spin) D E).Finite :=
    (oneStepPreimages_finite _ D E).subset (fun _ h => h.1)
  have ht (E : ℕ) :
      ((HMSOSOneStepPreimages (TiltedIsing.columnHeight φ.spin) D E).ncard : ENNReal) *
        ENNReal.ofReal (Real.exp (-β * E)) =
      ∑' σ : HMSOSOneStepPreimages (TiltedIsing.columnHeight φ.spin) D E,
        defectBoltzmannWeight β E := by
    letI := (hf E).fintype
    rw [← Set.fintypeCard_eq_ncard, tsum_fintype]
    simp [defectBoltzmannWeight, nsmul_eq_mul]
  unfold hmsosDefectActivity
  simp_rw [ht]
  rw [← ENNReal.tsum_sigma]
  exact (hmsosDefectEnergyEquiv φ D).symm.tsum_eq
    (fun p => defectBoltzmannWeight β p.1) |>.symm

/-- The actual configuration fiber above a fixed separated support
family, with both additional monotonicities retained. -/
def HMSOSFixedFamilyFiber (φ : PlanarFootprintReference) {k : ℕ}
    (D : Fin k → Finset Square) :=
  {σ : Cube → Bool // IsAdmissiblePreimage σ (TiltedIsing.columnHeight φ.spin) ∧
    PlaneDiffSupport σ (TiltedIsing.columnHeight φ.spin) = ⋃ i, (D i : Set Square) ∧
    HMSOSLocalMonotonicity σ}

/-- The monotone reference is its own column-height graph. -/
theorem PlanarFootprintReference.sosSpin_columnHeight (φ : PlanarFootprintReference) :
    sosSpin (TiltedIsing.columnHeight φ.spin) = φ.spin := by
  funext c
  exact (footprintStack_graph φ.spin φ.monotone (φ.ends 2) (c.1,c.2.1) c.2.2).symm

/-- Restricted polymer insertion is a genuine configuration bijection,
including for an empty support family, Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]. -/
def hmsosFixedFamilyEquiv {k : ℕ} (φ : PlanarFootprintReference)
    (D : Fin k → Finset Square) (hconn : ∀ i, SqStarConnected (D i : Set Square))
    (hsep : PairwiseSeparatedSupports D) :
    (∀ i, HMSOSDefects φ (D i)) ≃ HMSOSFixedFamilyFiber φ D := by
  have hm : Monotone3 (sosSpin (TiltedIsing.columnHeight φ.spin)) := by
    rw [φ.sosSpin_columnHeight]
    exact φ.monotone
  have hloc := hmsosLocalRestriction (TiltedIsing.columnHeight φ.spin) D hconn hsep hm
  let f : (∀ i, HMSOSDefects φ (D i)) → HMSOSFixedFamilyFiber φ D := fun I =>
    ⟨combinePatches (TiltedIsing.columnHeight φ.spin) D (fun i => (I i).val),
      (hloc.1 _ (fun i => (I i).property)).1,
      (hloc.1 _ (fun i => (I i).property)).2.1,
      (hloc.1 _ (fun i => (I i).property)).2.2.1⟩
  apply Equiv.ofBijective f
  constructor
  · intro I J he
    funext i
    apply Subtype.ext
    have hh := congrArg (isolatePatch (TiltedIsing.columnHeight φ.spin) (D i))
      (congrArg Subtype.val he)
    change isolatePatch _ _ (combinePatches _ D (fun i => (I i).val)) =
      isolatePatch _ _ (combinePatches _ D (fun i => (J i).val)) at hh
    simpa only [isolatePatch_combinePatches _ _ _ hsep (fun i => (I i).property.1),
      isolatePatch_combinePatches _ _ _ hsep (fun i => (J i).property.1)] using hh
  · intro σ
    obtain ⟨I,hI,_⟩ := hloc.2.1 σ.val σ.property.1 σ.property.2.1 σ.property.2.2
    exact ⟨fun i => ⟨I i,hI.1 i⟩,Subtype.ext hI.2⟩

/-- The partition function on a fixed actual HMSOS configuration
fiber, Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]. -/
def hmsosFixedFamilyPartition (φ : PlanarFootprintReference) (β : ℝ)
    {k : ℕ} (D : Fin k → Finset Square) : ENNReal :=
  ∑' σ : HMSOSFixedFamilyFiber φ D,
    defectBoltzmannWeight β (preimageExcessOn σ.val (planeFamilySupport D))

/-- The fixed-family partition function is the product of the actual
HMSOS activities. Energy additivity is proved by polymer factorization. -/
theorem hmsosFixedFamilyPartition_eq_activityProduct {k : ℕ}
    (φ : PlanarFootprintReference) (β : ℝ) (D : Fin k → Finset Square)
    (hconn : ∀ i, SqStarConnected (D i : Set Square)) (hsep : PairwiseSeparatedSupports D) :
    hmsosFixedFamilyPartition φ β D = ∏ i, hmsosDefectActivity φ β (D i) := by
  let e := hmsosFixedFamilyEquiv φ D hconn hsep
  calc
    _ = ∑' I : ∀ i, HMSOSDefects φ (D i),
        defectBoltzmannWeight β (preimageExcessOn
          (combinePatches (TiltedIsing.columnHeight φ.spin) D (fun i => (I i).val))
          (planeFamilySupport D)) := by
      exact (e.tsum_eq (fun σ => defectBoltzmannWeight β
        (preimageExcessOn σ.val (planeFamilySupport D)))).symm
    _ = ∑' I : ∀ i, HMSOSDefects φ (D i),
        ∏ i, defectBoltzmannWeight β (preimageExcessOn (I i).val (D i)) := by
      apply tsum_congr
      intro I
      rw [planeFamilyExcess_add _ D hconn hsep
        (⟨fun i => (I i).val,fun i => (I i).property.1⟩ : PlaneDefectFamily _ D)]
      exact defectBoltzmannWeight_sum β _
    _ = ∏ i, ∑' σ : HMSOSDefects φ (D i),
        defectBoltzmannWeight β (preimageExcessOn σ.val (D i)) :=
      ennreal_tsum_finPi_prod k (fun i => HMSOSDefects φ (D i))
        (fun i σ => defectBoltzmannWeight β (preimageExcessOn σ.val (D i)))
    _ = _ := by simp only [← hmsosDefectActivity_eq_tsum_configurations]

end
end TiltedIsing.Impl.Lozenge
