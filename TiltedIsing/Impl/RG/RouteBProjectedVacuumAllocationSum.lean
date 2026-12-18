-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedVacuumAllocationMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceTranslation
import TiltedIsing.Impl.RG.RouteBProjectedPairStep
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningTranslation
import all TiltedIsing.Impl.RG.CriticalFlowNativeSourceTranslation
import all TiltedIsing.Impl.Transfer.HmsosSampledOneSourceWickLinearity

/-! # Summing the independently smeared vacuum allocations -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem pairProfile_summable_of_relative {I : Type*}
    (A B : Pt → ℂ) (hA : Summable (fun z => ‖A z‖)) (hB : Summable (fun z => ‖B z‖))
    (f : (Pt × Pt) → I → ℂ) (hTranslate : ∀ u v i, f (u,v) i = f (0,v-u) i)
    (hRel : Summable (fun z : Pt × I => ‖f (0,z.1) z.2‖)) :
    Summable (fun z : (Pt × Pt) × I => ‖(A z.1.1 * B z.1.2) * f z.1 z.2‖) := by
  let M : ℝ := ∑' z, ‖B z‖
  have hM : 0 ≤ M := tsum_nonneg (fun _ => norm_nonneg _)
  have hMajor : Summable (fun z : Pt × (Pt × I) =>
      (‖A z.1‖ * M) * ‖f (0,z.2.1) z.2.2‖) := by
    apply (summable_prod_of_nonneg (fun _ => mul_nonneg
      (mul_nonneg (norm_nonneg _) hM) (norm_nonneg _))).2
    refine ⟨fun u => hRel.mul_left (‖A u‖ * M), ?_⟩
    simpa only [tsum_mul_left, mul_assoc] using hA.mul_right (M * ∑' z : Pt × I,
      ‖f (0,z.1) z.2‖)
  let e (z : (Pt × Pt) × I) : Pt × (Pt × I) := (z.1.1,z.1.2 - z.1.1,z.2)
  have he : Function.Injective e := by
    intro u v h
    have h₁ : u.1.1 = v.1.1 := congrArg (fun z : Pt × (Pt × I) => z.1) h
    have h₂ : u.1.2 - u.1.1 = v.1.2 - v.1.1 := congrArg (fun z : Pt × (Pt × I) => z.2.1) h
    exact Prod.ext (Prod.ext h₁ (by simpa only [h₁, sub_left_inj] using h₂))
      (congrArg (fun z : Pt × (Pt × I) => z.2.2) h)
  refine (hMajor.comp_injective (i := e) he).of_nonneg_of_le (fun _ => norm_nonneg _) fun z => ?_
  change ‖(A z.1.1 * B z.1.2) * f (z.1.1,z.1.2) z.2‖ ≤
    (‖A z.1.1‖ * M) * ‖f (0,z.1.2-z.1.1) z.2‖
  rw [hTranslate, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hB.le_tsum z.1.2 fun _ _ => norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

/-- Absolute relative BBF mass permits collecting the allocation tests into
the smeared connected scalar, including coincident edges and both source
orderings. -/
theorem routeB_pairVacuum_smeared_eq_of_allocationTests
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (U V : SourceWord → Raw) (hCovU : PhysicalT2SourceCovariant p U) (hCovV : PhysicalT2SourceCovariant p V)
    (A B : Pt → ℂ) (hA : Summable (fun z => ‖A z‖)) (hB : Summable (fun z => ‖B z‖))
    (c : Fin 2 → Fin 3)
    (hU : Summable (fun z : Pt × BulkVacuumRowIndex 2 =>
      ‖bulkVacuumBBFRow g U [(0,c 0),(z.1,c 1)] z.2‖))
    (hV : Summable (fun z : Pt × BulkVacuumRowIndex 2 =>
      ‖bulkVacuumBBFRow g V [(0,c 0),(z.1,c 1)] z.2‖))
    (hAlloc : ∀ (r : ℕ) (d : SourceRGVacuumColorDatum (r+1)) (owner : Fin 2 → Fin (r+1)),
      let row (W : SourceWord → Raw) (z : Pt × Pt) :=
        (A z.1 * B z.2) * sourceRGVacuumContraction g (r + 1) d
          (fun i => W (subword [(z.1,c 0),(z.2,c 1)] owner i))
      (∑' z, row U z) = ∑' z, row V z) :
    (∑' z : Pt × Pt, A z.1 * B z.2 *
      (connectedScalar g U [(z.1,c 0),(z.2,c 1)] -
        connectedScalar g V [(z.1,c 0),(z.2,c 1)])) = 0 := by
  let I := Σ r : ℕ, Σ d : SourceRGVacuumColorDatum (r+1), Fin 2 → Fin (r+1)
  let weightAt (v : Pt) (i : I) : ℂ :=
    let ⟨r,d,owner⟩ := i
    (((r+1).factorial : ℂ)⁻¹ * ((2 : ℕ).factorial : ℂ)⁻¹ *
      ∏ l, (((subword [(0,c 0),(v,c 1)] owner l).length.factorial : ℕ) : ℂ))
  let weight := weightAt 0
  let alloc (W : SourceWord → Raw) (z : Pt × Pt) (i : I) :=
    let ⟨r,d,owner⟩ := i
    sourceRGVacuumContraction g (r+1) d (fun l => W (subword [(z.1,c 0),(z.2,c 1)] owner l))
  let row (W : SourceWord → Raw) (z : (Pt × Pt) × I) :=
    (A z.1.1 * B z.1.2) * (weight z.2 * alloc W z.1 z.2)
  have hTranslate (W : SourceWord → Raw) (hCov : PhysicalT2SourceCovariant p W)
      (u v : Pt) (i : I) : alloc W (u,v) i = alloc W (0,v-u) i := by
    rcases i with ⟨r,d,owner⟩
    let t := selectedPatchFourierCoord u
    have ht : selectedPatchFourierCoord t = u := by ext <;> simp [t, selectedPatchFourierCoord]
    apply sourceRGVacuumContraction_translate g t d
    intro l
    have he : (subword [(0,c 0),(v-u,c 1)] owner l).map (physicalT2ShiftEdge t) =
        subword [(u,c 0),(v,c 1)] owner l := by
      simp only [subword_pair_eq_owner_cases]
      split_ifs <;> simp [physicalT2ShiftEdge, ht, sub_add_cancel]
    rw [← he]
    exact hCov t _
  have hAssemble (W : SourceWord → Raw) (hCov : PhysicalT2SourceCovariant p W)
      (hW : Summable (fun z : Pt × BulkVacuumRowIndex 2 => ‖bulkVacuumBBFRow g W [(0,c 0),(z.1,c 1)] z.2‖)) :
      let F (z : Pt × Pt) := A z.1 * B z.2 * connectedScalar g W [(z.1,c 0),(z.2,c 1)]
      Summable F ∧ (∑' z, F z) = ∑' i, weight i * (∑' z, (A z.1 * B z.2) * alloc W z i) := by
    intro F
    obtain ⟨hRel,hRelRead⟩ := routeB_pairVacuumAllocation_relativeMass_of_BBFRows g W c hW
    have hWeight (v : Pt) (i : I) : weightAt v i = weight i := by
      rcases i with ⟨r,d,o⟩
      dsimp only [weight, weightAt]
      congr 1
      apply Finset.prod_congr rfl
      intro l _
      simp only [subword_pair_eq_owner_cases]
      split_ifs <;> rfl
    have hRel' : Summable (fun z : Pt × I => ‖weight z.2 * alloc W (0,z.1) z.2‖) := by
      refine hRel.congr (fun z => ?_)
      change ‖weightAt z.1 z.2 * alloc W (0,z.1) z.2‖ = _
      rw [hWeight]
    have hJoint : Summable (fun z => ‖row W z‖) :=
      pairProfile_summable_of_relative A B hA hB (fun z i => weight i * alloc W z i)
        (fun u v i => congrArg (weight i * ·) (hTranslate W hCov u v i)) hRel'
    have hConn (z : Pt × Pt) : connectedScalar g W [(z.1,c 0),(z.2,c 1)] =
        ∑' i, weight i * alloc W z i := by
      let t := selectedPatchFourierCoord z.1
      have ht : selectedPatchFourierCoord t = z.1 := by ext <;> simp [t, selectedPatchFourierCoord]
      have h := connectedScalar_translate_of_children g W t (physicalT2ShiftEdge t) (hCov t)
        [(0,c 0),(z.2-z.1,c 1)] (by simp)
      simp only [List.map_cons, List.map_nil, physicalT2ShiftEdge, ht, zero_add, sub_add_cancel] at h
      rw [h, hRelRead]
      apply tsum_congr
      intro i
      change weightAt (z.2-z.1) i * alloc W (0,z.2-z.1) i = _
      rw [hWeight, ← hTranslate W hCov z.1 z.2 i]
    have hF (z : Pt × Pt) : F z = ∑' i, row W (z,i) := by
      unfold F
      rw [hConn, ← tsum_mul_left]
    refine ⟨hJoint.of_norm.prod.congr (fun z => (hF z).symm), ?_⟩
    calc
      (∑' z, F z) = ∑' z, ∑' i, row W (z,i) := tsum_congr hF
      _ = ∑' i, ∑' z, row W (z,i) := sourceWick_tsum_comm _ hJoint
      _ = _ := by
        apply tsum_congr
        intro i
        simp only [row, mul_left_comm (A _ * B _) (weight i), tsum_mul_left]
  obtain ⟨h1,hSumU⟩ := hAssemble U hCovU hU
  obtain ⟨h2,hSumV⟩ := hAssemble V hCovV hV
  simp_rw [mul_sub]
  rw [h1.tsum_sub h2, hSumU, hSumV, sub_eq_zero]
  apply tsum_congr
  rintro ⟨r,d,o⟩
  exact congrArg (weight ⟨r,d,o⟩ * ·) (hAlloc r d o)

end TiltedIsing.Impl.RG.Packet3
