-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedSplitOccurrenceExchange
import all TiltedIsing.Impl.RG.RouteBProjectedSplitOccurrenceExchange

/-! # Joint occurrence mass from the unsigned marked input -/

public section

namespace TiltedIsing.Impl.RG

/-- If the complete occurrence bound holds for the sum of the absolute
marked kernels, it holds jointly over the marked index and occurrence
positions. The other children may depend on a separate index, so two
independent source anchors can be restored in succession. -/
theorem sourceRGRawCompleteMajorant_joint_of_unsignedInput
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (mask : (i : Fin r) → (Fin (d.words i).length → JetLeg) → Prop)
    {I J : Type*} (K : I → Fin r → SourceRGRawKernel)
    (i : Fin r) (V : J → SourceRGRawKernel) (R : ℝ) (hR : 0 ≤ R)
    (hPoint : ∀ (a : Fin (d.words i).length → JetLeg) (x : Fin (d.words i).length → ℤ × ℤ),
      Summable (fun j => ‖V j (d.words i).length a x‖)) :
    let Y := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let sumV : SourceRGRawKernel := fun k a x => (∑' j, ‖V j k a x‖ : ℝ)
    let mass (u : I) (W : SourceRGRawKernel) (y : Y) :=
      jetKernelOneStepCompleteMajorant (q := q) (n := n) d g.value
        (sourceRGRawMaskedInput d mask (Function.update (K u) i W)) R (fun _ _ => 1) y
    Summable (fun z : I × Y => mass z.1 sumV z.2) →
    Summable (fun z : (I × Y) × J => mass z.1.1 (V z.2) z.1.2) := by
  intro Y sumV mass hMass
  have hNN (z : (I × Y) × J) : 0 ≤ mass z.1.1 (V z.2) z.1.2 := by
    obtain ⟨C, hC, hFac⟩ := completeMajorant_update_factor g d mask (K z.1.1) i R hR z.1.2
    unfold mass
    rw [hFac]
    exact mul_nonneg hC (norm_nonneg _)
  apply (summable_prod_of_nonneg hNN).mpr
  have hSummed (z : I × Y) :
      Summable (fun j => mass z.1 (V j) z.2) ∧
      (∑' j, mass z.1 (V j) z.2) = mass z.1 sumV z.2 := by
    obtain ⟨C, _, hFac⟩ := completeMajorant_update_factor g d mask (K z.1) i R hR z.2
    let a (l : Fin (d.words i).length) := (z.2 ((d.words i).get l)).1
    let x (l : Fin (d.words i).length) := (z.2 ((d.words i).get l)).2
    have hFac' (W : SourceRGRawKernel) :
        mass z.1 W z.2 = C * ‖W (d.words i).length a x‖ := hFac W
    refine ⟨((hPoint a x).mul_left C).congr (fun j => (hFac' (V j)).symm), ?_⟩
    simp only [hFac', sumV, tsum_mul_left, Complex.norm_real,
      Real.norm_of_nonneg (tsum_nonneg fun j => norm_nonneg (V j (d.words i).length a x))]
  exact ⟨fun z => (hSummed z).1, hMass.congr (fun z => (hSummed z).2.symm)⟩

end TiltedIsing.Impl.RG
