-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfacePalmAction
public import TiltedIsing.Impl.Transfer.PhysicalReconstructionErgodicity

/-! # Stationarity of the complete interface Palm section

See the proof of Lemma 6.15 [`lem:physical-reconstruction`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. Each anchor fibre is translated by
a fixed diagonal shift. The inverse physical rerooting makes the images
of these fibres disjoint and exhaustive.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Lozenge
open scoped Classical Function

/-- The diagonal translation as a measurable equivalence of joint samples. -/
def interfaceJointShiftEquiv (v : HexCoord) :
    InterfaceJointLimitConfiguration ≃ᵐ InterfaceJointLimitConfiguration where
  toFun := interfaceJointLimitShift v
  invFun := interfaceJointLimitShift (-v)
  left_inv x := by simp [interfaceJointLimitShift, add_assoc]
  right_inv x := by simp [interfaceJointLimitShift, add_assoc]
  measurable_toFun := measurable_interfaceJointLimitShift v
  measurable_invFun := measurable_interfaceJointLimitShift (-v)

/-- The physical action preserves the unnormalized restriction of a
stationary joint law to the proper horizontal section. -/
theorem interfaceJointPalmShift_measurePreserving
    (μ : Measure InterfaceJointLimitConfiguration)
    (hμ : ∀ k, MeasurePreserving (interfaceJointLimitShift k) μ μ) (v : HexCoord) :
    MeasurePreserving (interfaceJointPalmShift v)
      (μ.comap ((↑) : InterfaceJointPalmSample → InterfaceJointLimitConfiguration))
      (μ.comap ((↑) : InterfaceJointPalmSample → InterfaceJointLimitConfiguration)) := by
  let P := interfaceJointPalmEquiv v
  let coe : InterfaceJointPalmSample → InterfaceJointLimitConfiguration := Subtype.val
  let hcoe := MeasurableEmbedding.subtype_coe measurableSet_interfaceJointPalmSection
  refine ⟨measurable_interfaceJointPalmShift v, ?_⟩
  apply Measure.ext
  intro E hE
  have hpre : MeasurableSet (P ⁻¹' E) := P.measurable hE
  change Measure.map P (μ.comap coe) E = (μ.comap coe) E
  rw [P.map_apply, hcoe.comap_apply, hcoe.comap_apply]
  let A (k : HexCoord) : Set InterfaceJointLimitConfiguration :=
    coe '' {x | x ∈ P ⁻¹' E ∧ interfaceJointPalmAnchor v x = k}
  let B (k : HexCoord) : Set InterfaceJointLimitConfiguration := interfaceJointShiftEquiv k '' A k
  have hA (k : HexCoord) : MeasurableSet (A k) :=
    hcoe.measurableSet_image' (hpre.inter
      ((measurable_interfaceJointPalmAnchor v) (measurableSet_singleton k)))
  have hB (k : HexCoord) : MeasurableSet (B k) :=
    (interfaceJointShiftEquiv k).measurableEmbedding.measurableSet_image' (hA k)
  have hAunion : (⋃ k, A k) = coe '' (P ⁻¹' E) := by
    ext y
    constructor
    · intro hy
      obtain ⟨k, x, hx, rfl⟩ := Set.mem_iUnion.mp hy
      exact ⟨x, hx.1, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact Set.mem_iUnion.mpr ⟨interfaceJointPalmAnchor v x, x, ⟨hx, rfl⟩, rfl⟩
  have hBchar (k : HexCoord) :
      B k = coe '' {y | y ∈ E ∧ interfaceJointPalmAnchor v (P.symm y) = k} := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have he : coe (P x) = interfaceJointShiftEquiv k (coe x) := by
        change interfaceJointLimitShift (interfaceJointPalmAnchor v x) x.1 =
          interfaceJointLimitShift k x.1
        rw [hx.2]
      exact ⟨P x, ⟨hx.1, by rw [P.symm_apply_apply]; exact hx.2⟩, he⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨coe (P.symm y), ⟨P.symm y, ⟨?_, hy.2⟩, rfl⟩, ?_⟩
      · simpa using hy.1
      · have he : coe (P (P.symm y)) = interfaceJointShiftEquiv k (coe (P.symm y)) := by
          change interfaceJointLimitShift (interfaceJointPalmAnchor v (P.symm y)) (P.symm y).1 =
            interfaceJointLimitShift k (P.symm y).1
          rw [hy.2]
        rw [P.apply_symm_apply] at he
        exact he.symm
  have hBunion : (⋃ k, B k) = coe '' E := by
    ext z
    constructor
    · intro hz
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
      rw [hBchar k] at hk
      obtain ⟨y, hy, rfl⟩ := hk
      exact ⟨y, hy.1, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      apply Set.mem_iUnion.mpr
      refine ⟨interfaceJointPalmAnchor v (P.symm y), ?_⟩
      rw [hBchar]
      exact ⟨y, ⟨hy, rfl⟩, rfl⟩
  have disjoint_fibres (f : InterfaceJointPalmSample → HexCoord)
      (S : Set InterfaceJointPalmSample) :
      Pairwise (Disjoint on (fun k => coe '' {x | x ∈ S ∧ f x = k})) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have he := Subtype.coe_injective hxy
    exact hab (hx.2.symm.trans (he ▸ hy.2))
  have hAdis : Pairwise (Disjoint on A) :=
    disjoint_fibres (interfaceJointPalmAnchor v) (P ⁻¹' E)
  have hBdis : Pairwise (Disjoint on B) := by
    rw [funext hBchar]
    exact disjoint_fibres (fun y => interfaceJointPalmAnchor v (P.symm y)) E
  rw [← hAunion, ← hBunion, measure_iUnion hAdis hA, measure_iUnion hBdis hB]
  apply tsum_congr
  intro k
  have hpres := (hμ k).measure_preimage (hB k).nullMeasurableSet
  change μ ((interfaceJointShiftEquiv k) ⁻¹' ((interfaceJointShiftEquiv k) '' A k)) = μ (B k) at hpres
  rwa [Set.preimage_image_eq _ (interfaceJointShiftEquiv k).injective] at hpres

end TiltedIsing.Impl.Transfer
end
