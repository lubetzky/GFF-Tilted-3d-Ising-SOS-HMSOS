-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedRootSmearing
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceJointChart
import TiltedIsing.Impl.RG.JetKernelOrderedAbsoluteSums
import TiltedIsing.Impl.RG.CoefficientRgEndpointScaleShift

/-! # Pair anchor exchange with the first source pinned in the mass -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3
open scoped ENNReal

/-- A positive source radius in the endpoint mass pays the two-label
sector on the original ordered tuples, with one source pinned and the
second source freely summed at its prescribed colour. -/
theorem packet8RouteB_pair_origin_mass_of_endpointMass
    (U : SourceWord → Raw) (c : Fin 2 → Fin 3) {κ b s radius : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s) (hr : 0 < radius)
    (hMass : item5EndpointMass U κ b s radius < ⊤)
    (n : ℕ) (a : Fin n → JetLeg) :
    Summable (fun q : Pt × (Fin n → Pt) => ‖U [(0,c 0),(q.1,c 1)] n a q.2‖) := by
  let edge (v : Pt) : {l : Fin 2 → CoefficientRgEdge // anchor (l 0) = 0} :=
    ⟨![(0,c 0),(v,c 1)], rfl⟩
  let f (q : Pt × (Fin n → Pt)) : SourceJointIndex 1 0 :=
    ⟨n, edge q.1, a, q.2⟩
  have hf : Function.Injective f := by
    intro q r h
    have ht := (Sigma.mk.inj h).2.eq
    have he := congrArg (fun v => (v.1.val 1).1) ht
    have hx := congrArg (fun v => v.2.2) ht
    exact Prod.ext he hx
  have hSector : (∑' n, jointSectorMass U κ b s n 1) < ⊤ := by
    have h := (ENNReal.le_tsum (f := fun m : ℕ => ENNReal.ofReal (radius ^ (m+1)) *
      ∑' n, jointSectorMass U κ b s n m) 1).trans_lt hMass
    by_contra! hn
    rw [top_le_iff.mp hn, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne'] at h
    exact (lt_irrefl _) h
  have hJoint : Summable (fun i : SourceJointIndex 1 0 => ‖sourceJointCoefficient κ b s U i‖) := by
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    simpa only [ofReal_norm] using
      ((sourceJointCoefficient_tsum_le_jointMass (m := 1) (y := 0) κ hb.le hs U).trans_lt hSector).ne
  let C : ℝ := (b ^ n / n.factorial) * s ^ (-engineeringDimension n 2) * s ^ jetWordOrder a
  have hC : 0 < C := by dsimp [C]; positivity
  apply (summable_mul_left_iff hC.ne').mp
  refine (hJoint.comp_injective hf).of_nonneg_of_le
    (fun q => mul_nonneg hC.le (norm_nonneg (U _ _ _ _))) ?_
  intro q
  have hw : 1 ≤ Real.exp (κ * conditionalRGPositionTreeLength s
      (Fin.append q.2 (anchor ∘ (edge q.1).val))) :=
    Real.one_le_exp (mul_nonneg hκ (conditionalRGPositionTreeLength_nonneg _ _))
  have hWords : List.ofFn (edge q.1).val = [(0,c 0),(q.1,c 1)] := by
    simp [edge, List.ofFn_succ]
  simp only [Function.comp_apply, f, sourceJointCoefficient, hWords, norm_mul, Complex.norm_real]
  rw [Real.norm_of_nonneg (by unfold item5JointWeight; positivity)]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hw) (norm_nonneg _)

/-- The first profile fixes the common translation. A bounded second
profile is enough once the relative pair mass is absolute.
The independent labels of the two profiles are retained at coincidence. -/
theorem packet8RouteB_pair_smear_mass {p : Fin 2 → ℝ × ℝ}
    {U : SourceWord → Raw} (hU : PhysicalT2SourceCovariant p U)
    (A B : Pt → ℂ) (hA : Summable fun u => ‖A u‖)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ u, ‖B u‖ ≤ M)
    (c : Fin 2 → Fin 3) {n : ℕ} (a : Fin n → JetLeg)
    (hOrigin : Summable fun q : Pt × (Fin n → Pt) =>
      ‖U [(0,c 0),(q.1,c 1)] n a q.2‖) :
    Summable (fun q : (Pt × Pt) × (Fin n → Pt) =>
      ‖(A q.1.1 * B q.1.2) * U [(q.1.1,c 0),(q.1.2,c 1)] n a q.2‖) ∧
    Summable (fun x => ‖routeBSmear₂ A B c U n a x‖) := by
  let shift (u : Pt) : Pt × (Fin n → Pt) :=
    (u, fun _ => selectedPatchFourierCoord u)
  let g (q : Pt × (Fin n → Pt)) := ‖U [(0,c 0),(q.1,c 1)] n a q.2‖
  have hJoint := packet8RouteB_joint_translated_majorant shift
    (fun u => ‖A u‖ * M) g
    (fun _ => mul_nonneg (norm_nonneg _) hM) (fun _ => norm_nonneg _)
    (hA.mul_right M) hOrigin
  let E : (Pt × Pt) × (Fin n → Pt) ≃ Pt × (Pt × (Fin n → Pt)) := Equiv.prodAssoc _ _ _
  have hFull : Summable (fun q : (Pt × Pt) × (Fin n → Pt) =>
      ‖(A q.1.1 * B q.1.2) * U [(q.1.1,c 0),(q.1.2,c 1)] n a q.2‖) := by
    refine (hJoint.comp_injective E.injective).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro q
    let t := selectedPatchFourierCoord q.1.1
    have ht : selectedPatchFourierCoord t = q.1.1 := by
      ext <;> simp [t, selectedPatchFourierCoord]
    have h := hU.norm_translate t [(0,c 0),(q.1.2 - q.1.1,c 1)] n a (fun j => q.2 j - t)
    simp only [List.map_cons, List.map_nil, physicalT2ShiftEdge, ht, zero_add, sub_add_cancel] at h
    change _ ≤ (‖A q.1.1‖ * M) *
      ‖U [(0,c 0),(q.1.2 - q.1.1,c 1)] n a (fun j => q.2 j - t)‖
    simpa only [norm_mul, h] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hB q.1.2) (norm_nonneg (A q.1.1)))
      (norm_nonneg (U [(0,c 0),(q.1.2 - q.1.1,c 1)] n a (fun j => q.2 j - t)))
  refine ⟨hFull, ?_⟩
  exact jetOrdered_norm_tsum_summable
    (fun q : Pt × Pt => fun x : Fin n → Pt =>
      (A q.1 * B q.2) * U [(q.1,c 0),(q.2,c 1)] n a x) hFull

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
