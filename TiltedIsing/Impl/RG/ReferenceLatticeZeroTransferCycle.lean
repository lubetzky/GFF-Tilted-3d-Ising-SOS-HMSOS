-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeHigherCycle
import TiltedIsing.Impl.RG.ReferenceLatticeCycleReindex
import Mathlib.Tactic

/-! # Zero-transfer higher cycles on a general lattice -/

public section

open Classical Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

/-- For a homogeneous chiral block with all transfers zero, each
cyclic order has the same one-loop trace. Its limit exists in degree
at least three, including when the limiting vacuum trace is nonzero. -/
theorem referenceLatticeGroupedCycleWeight_tendsto_of_zeroTransfers
    {A : Type*} [Fintype A] [DecidableEq A]
    (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (ω : Bool) (hlen : 3 ≤ Fintype.card A) (a : A) :
    let D := fun N (_ : A) => referenceLatticeCarrierDensityMatrix (referenceLatticeDatum profile B hB N) ω 0
    let G := fun N i => (referenceLatticeDatum profile B hB N).volume * (referenceLatticeDatum profile B hB N).multiplier
      (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) i).1 (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) i).2
    ∃ c : ℂ, Tendsto (fun N => referenceDensityGroupedCycleWeight (D N) (G N)) atTop (𝓝 c) := by
  intro D G
  let s := List.replicate (Fintype.card A) (0 : ℤ × ℤ)
  let F := fun N k => ((s.map fun b =>
    referenceLatticeRawPropagatorMultiplier profile B N ω (k + b))).prod
  let c : ℂ :=
    (∑ σ : {σ : Equiv.Perm A // ∀ i j, σ.SameCycle i j}, ((Equiv.Perm.sign σ.val : ℤ) : ℂ)) *
      ((referenceLatticeDatum profile B hB 0).volume⁻¹) ^ Fintype.card A
  have h (N : ℕ) : referenceDensityGroupedCycleWeight (D N) (G N) = c * ∑' k, F N k := by
    unfold referenceDensityGroupedCycleWeight
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have H (σ : {σ : Equiv.Perm A // ∀ i j, σ.SameCycle i j}) :
        (∑ b : A → Fin (Fintype.card (ReferenceLatticeCarrierFieldMode (referenceLatticeDatum profile B hB N))),
          ∏ i, D N i (b i) (b (σ.val i)) * G N (b i)) =
          ((referenceLatticeDatum profile B hB 0).volume⁻¹) ^ Fintype.card A * ∑' k, F N k := by
      rw [referenceLatticeCarrierCycleOrderWeight_eq_retained (referenceLatticeDatum profile B hB N) ω σ.val (fun _ : A => 0)]
      change (referenceLatticeVolume B : ℂ)⁻¹ ^ Fintype.card A *
        (∑ b : A → ReferenceLatticeRetainedMode profile B hB N,
          if ∀ i, (b i).val - (b (σ.val i)).val = 0 then
            ∏ i, referenceLatticePropagatorMultiplier profile B hB N ω (b i) else 0) = _
      rw [referenceLatticeCycleTrace_eq_singleLoop_of_offsets profile B hB N ω σ.val σ.property
          (fun _ : A => 0) (fun _ => 0) (fun _ => sub_zero _) a]
      congr 1
      apply tsum_congr
      intro k
      simp [F, s, List.map_replicate, List.prod_replicate]
    simp_rw [H, ← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
  simp_rw [h]
  exact ⟨_, (referenceLatticeCycleProduct_tendsto_uncut profile B hB ω s
    (by simp [s]; omega)).const_mul c⟩

end TiltedIsing.Impl.RG
