-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYAllocatedBranches
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedRoots
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceBranchSeries
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalProjection
import Mathlib.Tactic

/-! # Reindex the absolute branch mass to the original ordered roots -/

public section

namespace TiltedIsing.Impl.RG

open Packet3

/-- The joint mass on the allocated degree carrier controls the signed
branching root and all its retained positions. The reindexing keeps the
actual owner map and discards only diagrams with too few pairs to connect. -/
theorem orderedField_branchRoots_discMass_of_allocatedBranches
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : SourceWord → Raw) (l : SourceWord) (ζ : ℂ)
    {κ ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) :
    let I := Σ r : ℕ, (Fin l.length → Fin (r + 2)) × (Fin (r + 2) → ℕ)
    let Z (v : I) := Σ z : SourceRGBilinearOutgoingSector v.2.2,
      (Fin z.datum.external → JetLeg) × (Fin z.datum.external → ℤ × ℤ)
    (Summable fun v : Σ i, Z i =>
      if ∀ i, 2 ≤ v.1.2.2 i ∧ Even (v.1.2.2 i) then
        let D := v.2.1.datum
        let n := D.external
        sourceAllocationFactor v.1.2.1 * (hmsosSampledSourceDiscWeight κ ρ (s / 2) 0 ⟨n, v.2.2⟩ *
          ‖ζ⁻¹ ^ (n / 2) * ((v.1.1 + 2).factorial : ℂ)⁻¹ *
            sourceRGRawColorContraction g (v.1.1 + 2) D (fun i => V (subword l v.1.2.1 i))
              n v.2.2.1 v.2.2.2‖)
      else 0) →
    let J := Σ r : ℕ, Σ D : JetKernelOneStepColorDatum (r + 2),
      (Fin D.external → JetLeg) × (Fin D.external → ℤ × ℤ)
    Summable fun z : J =>
      let D := z.2.1
      let n := D.external
      hmsosSampledSourceDiscWeight κ ρ (s / 2) 0 ⟨n, z.2.2⟩ *
        ‖ζ⁻¹ ^ (n / 2) * orderedFieldRoot g V l (.inr (.inr ⟨z.1, D⟩)) n z.2.2.1 z.2.2.2‖ := by
  classical
  intro I Z h J
  let O (v : J) := Fin l.length → Fin (v.1 + 2)
  let active : Set (Σ v : J, O v) := {z | z.1.1 + 1 ≤ z.1.2.1.pairs}
  let count (z : active) : Σ i, Z i :=
    let v := z.val.1
    let c := sourceRGRescaledActiveBranchIndex_counted ⟨⟨v.1, v.2.1, 0, v.2.2⟩, z.property⟩
    ⟨⟨v.1, z.val.2, c.1.2.2⟩, c.2⟩
  let forget (z : Σ i, Z i) : Σ v : J, O v :=
    ⟨⟨z.1.1, z.2.1.datum, z.2.2⟩, z.1.2.1⟩
  have hleft (z : active) : forget (count z) = z.val := by
    rcases z with ⟨⟨⟨r, D, v⟩, o⟩, hD⟩
    cases D
    rfl
  have hinj : Function.Injective count := by
    intro a b hab
    exact Subtype.ext ((hleft a).symm.trans ((congrArg forget hab).trans (hleft b)))
  let A (z : Σ v : J, O v) :=
    let D := z.1.2.1
    let n := D.external
    sourceAllocationFactor z.2 * (hmsosSampledSourceDiscWeight κ ρ (s / 2) 0 ⟨n, z.1.2.2⟩ *
      ‖ζ⁻¹ ^ (n / 2) * ((z.1.1 + 2).factorial : ℂ)⁻¹ *
        sourceRGRawColorContraction g (z.1.1 + 2) D (fun i => V (subword l z.2 i))
          n z.1.2.2.1 z.1.2.2.2‖)
  have hActive : Summable (fun z : active => A z.val) := by
    apply (h.comp_injective hinj).congr
    intro z
    have hz (i) : 2 ≤ (count z).1.2.2 i ∧ Even ((count z).1.2.2 i) := by
      exact ⟨by change 2 ≤ z.val.1.2.1.degree i + 2; omega, z.val.1.2.1.even i⟩
    simp only [Function.comp_apply, if_pos (fun i => hz i)]
    change A (forget (count z)) = A z.val
    rw [hleft]
  have hA₀ (z) : 0 ≤ A z := by
    unfold A
    apply mul_nonneg (sourceAllocationFactor_le_one z.2).1
    unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity
  have hAll : Summable A := by
    refine ((summable_subtype_iff_indicator (s := active) (f := A)).mp hActive).congr ?_
    intro z
    by_cases h : z ∈ active
    · rw [Set.indicator_of_mem h]
    · have hp : z.1.2.1.pairs < z.1.1 + 1 := Nat.lt_of_not_ge h
      rw [Set.indicator_of_notMem h]
      simp only [A, sourceRGRawColorContraction_eq_zero_of_pairs_lt g _ hp,
        Pi.zero_apply, mul_zero, norm_zero]
  have hS := ((summable_sigma_of_nonneg hA₀).mp hAll).2
  simp only [tsum_fintype] at hS
  refine hS.of_nonneg_of_le (fun z => by
    unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity) ?_
  intro z
  let D := z.2.1
  let n := D.external
  let c : ℂ := ζ⁻¹ ^ (n / 2) * ((z.1 + 2).factorial : ℂ)⁻¹
  let w := hmsosSampledSourceDiscWeight κ ρ (s / 2) 0 ⟨n, z.2.2⟩
  let f (o : O z) := sourceRGRawColorContraction g (z.1 + 2) D (fun i => V (subword l o i))
    n z.2.2.1 z.2.2.2
  have hw : 0 ≤ w := by unfold w hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight; positivity
  have hAlloc : allocate l V (fun K => sourceRGRawColorContraction g (z.1 + 2) D K
      n z.2.2.1 z.2.2.2) = ∑ o : O z, (sourceAllocationFactor o : ℂ) * f o := by
    unfold allocate
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    rw [sourceAllocationFactor_eq_subword l o, mul_assoc]
  simp only [orderedFieldRoot, ← mul_assoc]
  change w * ‖c * allocate l V (fun K => sourceRGRawColorContraction g (z.1 + 2) D K
      n z.2.2.1 z.2.2.2)‖ ≤ _
  rw [hAlloc, Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw).trans_eq ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  rw [mul_left_comm c, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sourceAllocationFactor_le_one o).1]
  unfold A c w f
  ring

end TiltedIsing.Impl.RG
