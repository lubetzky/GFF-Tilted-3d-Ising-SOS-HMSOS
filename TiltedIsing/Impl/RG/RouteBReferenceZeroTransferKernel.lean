-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceTranslation
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlanePairing
public import TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingPhase
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # Lattice kernel of the zero-transfer singleton -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference

/-- Summing the translations of the ordered singleton at fixed field
positions gives an ordinary jet kernel. Its total field character
is the original one, since the change of source anchor is a bijection. -/
theorem routeB_zeroTransferKernel_exists_of_covariance
    {p : Fin 2 → ℝ × ℝ} (U : SourceWord → Raw) (e : CoefficientRgEdge)
    (hU : PhysicalT2SourceCovariant p U)
    (hLaw : SourceLaw (fun u => U [u.1]))
    (hMass : ∀ n a x, Summable (fun t : Pt => ‖U [physicalT2ShiftEdge t e] n a x‖)) :
    ∃ J : JetKernel p,
      ∀ n a x, HasSum (fun t : Pt => U [physicalT2ShiftEdge t e] n a x) (J.value n a x) := by
  classical
  let row (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt) :=
    U [physicalT2ShiftEdge t e] n a x
  let J : JetKernel p :=
    { value := fun n a x => ∑' t, row n a x t
      antisymmetric := by
        intro n a x σ
        rw [← tsum_mul_left]
        apply tsum_congr
        intro t
        exact (hLaw (physicalT2ShiftEdge t e, []) n a x).1 σ
      support := by
        intro n a ha x
        exact (tsum_congr fun t => (hLaw (physicalT2ShiftEdge t e, []) n a x).2 ha).trans tsum_zero
      translate := by
        intro n a x z
        rw [← (Equiv.addRight z).tsum_eq (row n a (fun i => x i + z)), ← tsum_mul_right]
        apply tsum_congr
        intro t
        have shift : physicalT2ShiftEdge (t + z) e =
            physicalT2ShiftEdge z (physicalT2ShiftEdge t e) := by
          unfold physicalT2ShiftEdge selectedPatchFourierCoord
          apply Prod.ext
          · apply Prod.ext
            · simp only [Prod.fst_add]
              abel
            · simp only [Prod.snd_add, neg_add_rev]
              abel
          · rfl
        change row n a (fun i => x i + z) (t + z) = _
        dsimp only [row]
        rw [shift]
        exact hU z [physicalT2ShiftEdge t e] n a x }
  exact ⟨J, fun n a x => (hMass n a x).of_norm.hasSum⟩

/-- A joint test with zero source momentum is the same test of the
summed singleton kernel. The split keeps the first field as the UV pin. -/
theorem routeB_zeroTransferKernel_hasSum_of_joint
    {p : Fin 2 → ℝ × ℝ} (U : SourceWord → Raw) (J : JetKernel p)
    (e : Fin 3) (n : ℕ) (a : Fin (n+2) → JetLeg)
    (phase : (Fin (n+2) → Pt) → ℂ) (v : ℂ) :
    let s := nativeUVC3LatticeSlots (n+2) 1 (by omega)
    let x (y : RGAnchoredPositionTuple (n+2+1-1)) := fun i => y.val (s.symm (.inl i))
    let t (y : RGAnchoredPositionTuple (n+2+1-1)) := y.val (s.symm (.inr 0))
    (∀ y : RGAnchoredPositionTuple (n+1),
      HasSum (fun z : Pt => U [(selectedPatchFourierCoord z, e)] (n+2) a y.val)
        (J.value (n+2) a y.val)) →
    HasSum (fun y => U [(selectedPatchFourierCoord (t y), e)] (n+2) a (x y) * phase (x y)) v →
    HasSum (fun y : RGAnchoredPositionTuple (n+1) => J.value (n+2) a y.val * phase y.val) v := by
  intro s x t hJ hUV
  have hs : s 0 = .inl 0 := nativeUVC3LatticeSlots_zero (n+2) 1 (by omega)
  let E : RGAnchoredPositionTuple (n+2+1-1) ≃ RGAnchoredPositionTuple (n+1) × Pt :=
    { toFun := fun y =>
        (⟨x y, by
          change y.val (s.symm (.inl 0)) = 0
          rw [← hs, s.symm_apply_apply]
          exact y.property⟩, t y)
      invFun := fun y =>
        ⟨Sum.elim y.1.val (fun _ => y.2) ∘ s, by
          rw [Function.comp_apply, hs]
          exact y.1.property⟩
      left_inv := by
        intro y
        apply Subtype.ext
        funext i
        change Sum.elim (x y) (fun _ => t y) (s i) = y.val i
        cases hi : s i with
        | inl k => simpa [x, hi] using congrArg y.val (s.symm_apply_apply i)
        | inr k =>
          have hk : k = 0 := Subsingleton.elim _ _
          subst k
          simpa [t, hi] using congrArg y.val (s.symm_apply_apply i)
      right_inv := by
        intro y
        apply Prod.ext
        · apply Subtype.ext
          funext i
          change Sum.elim y.1.val (fun _ => y.2) (s (s.symm (.inl i))) = y.1.val i
          rw [s.apply_symm_apply] <;> rfl
        · change Sum.elim y.1.val (fun _ => y.2) (s (s.symm (.inr 0))) = y.2
          rw [s.apply_symm_apply] <;> rfl }
  have h := E.symm.hasSum_iff.mpr hUV
  have hSplit : HasSum (fun y : RGAnchoredPositionTuple (n+1) × Pt =>
      U [(selectedPatchFourierCoord y.2, e)] (n+2) a y.1.val * phase y.1.val) v := by
    refine h.congr_fun fun y => ?_
    have hEq := E.apply_symm_apply y
    symm
    change U [(selectedPatchFourierCoord (E (E.symm y)).2, e)] (n+2) a
        (E (E.symm y)).1.val * phase (E (E.symm y)).1.val = _
    rw [hEq]
  exact hSplit.prod_fiberwise fun y => (hJ y).mul_right (phase y.val)

/-- The joint UV Fourier test restricts to the Fourier test of the
summed field kernel when the source slot is assigned zero momentum. -/
theorem routeB_zeroTransferKernel_hasSum_of_jointFourier
    {p : Fin 2 → ℝ × ℝ} (U : SourceWord → Raw) (J : JetKernel p)
    (e : Fin 3) (n : ℕ) (a : Fin (n+2) → JetLeg)
    (q : Fin (n+2+1-1+1) → ℝ × ℝ) (v : ℂ) :
    let s := nativeUVC3LatticeSlots (n+2) 1 (by omega)
    let x (y : RGAnchoredPositionTuple (n+2+1-1)) := fun i => y.val (s.symm (.inl i))
    let t (y : RGAnchoredPositionTuple (n+2+1-1)) := y.val (s.symm (.inr 0))
    q (s.symm (.inr 0)) = 0 →
    (∀ y : RGAnchoredPositionTuple (n+1),
      HasSum (fun z : Pt => U [(selectedPatchFourierCoord z, e)] (n+2) a y.val)
        (J.value (n+2) a y.val)) →
    HasSum (fun y => U [(selectedPatchFourierCoord (t y), e)] (n+2) a (x y) *
      ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))) v →
    HasSum (fun y : RGAnchoredPositionTuple (n+1) => J.value (n+2) a y.val *
      ∏ i, o4WardSamplingPhase (q (s.symm (.inl i))) (rgIntegerDisplacement (y.val i))) v := by
  intro s x t hq hJ hUV
  let phase (y : Fin (n+2) → Pt) :=
    ∏ i, o4WardSamplingPhase (q (s.symm (.inl i))) (rgIntegerDisplacement (y i))
  apply routeB_zeroTransferKernel_hasSum_of_joint U J e n a phase v hJ
  refine hUV.congr_fun fun y => ?_
  congr 1
  symm
  let f (i : Fin (n+2+1-1+1)) := o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))
  change (∏ i, f i) = phase (x y)
  rw [Fintype.prod_equiv s f (f ∘ s.symm) (fun i => by simp),
    Fintype.prod_sum_type, Fin.prod_univ_one]
  change phase (x y) * o4WardSamplingPhase (q (s.symm (.inr 0))) _ = _
  simp [hq, o4WardSamplingPhase, momentumPairing]

end TiltedIsing.Impl.RG.Packet3
