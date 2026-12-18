-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedVacuumAnchorExchange
import TiltedIsing.Impl.RG.RouteBProjectedSplitAnchorExchange

/-! # Absolute vacuum forest sums from the complete occurrence majorant -/

public section

namespace TiltedIsing.Impl.RG

open Packet3

/-- The complete occurrence majorant bounds the signed vacuum forest rows
jointly in the internal positions and the source-profile index. -/
theorem sourceRGVacuumForestRow_joint_summable_of_completeMajorant
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1)
    {r : ℕ} (d : SourceRGVacuumColorDatum r) {I : Type*} (K : I → Fin r → SourceRGRawKernel) :
    let q := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
      (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack
    let n := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
      (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .external
    (Summable (fun z : I × (Fin (q + q + n) → JetLeg × Pt) =>
      jetKernelOneStepCompleteMajorant (q := q) (n := n) d.family g.value
        (sourceRGRawMaskedInput (q := q) (n := n) d.family d.mask (K z.1))
        (Real.sqrt (cΓ*s)) (fun _ _ => 1) z.2)) →
    Summable (fun z : BulkVacuumOccurrences d × I => ‖sourceRGVacuumForestRow g d (K z.2) z.1‖) := by
  intro q n hMass
  let X := BulkVacuumOccurrences d
  let a : Fin n → JetLeg := fun i => (Fin.cast d.vacuum i).elim0
  let x : Fin n → Pt := fun i => (Fin.cast d.vacuum i).elim0
  let occ (z : X) := jetKernelOneStepOccurrences z a x
  let E (z : X × I) := (z.2, occ z.1)
  have hE : Function.Injective E := by
    intro u v h
    refine Prod.ext (funext fun i => ?_) (congrArg Prod.fst h)
    simpa only [E, occ, jetKernelOneStepOccurrences, Fin.append_left] using
      congrFun (congrArg Prod.snd h) (Fin.castAdd n i)
  letI : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
  letI := G.normedGroup
  letI := G.innerSpace
  have heven (i : Fin r) : Even (d.family.words i).length := by
    rw [d.length]
    exact d.even i
  refine (hMass.comp_injective hE).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  rintro ⟨z, i⟩
  let L := sourceRGRawMaskedInput (q := q) (n := n) d.family d.mask (K i)
  let R := Real.sqrt (cΓ*s)
  let C := jetKernelOneStepCovariance g.value z
  have hGram := jetKernelOneStep_cumulant_le_majorant d.family heven C
    (fun k => G.left (z (Fin.castAdd q k))) (fun k => G.right (z (Fin.natAdd q k)))
    R (Real.sqrt_nonneg _) (fun k l => G.gram _ _)
    (fun k => (G.left_bound _).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (pow_le_one₀ G.scale_pos.le hs)))
    (fun k => (G.right_bound _).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (pow_le_one₀ G.scale_pos.le hs)))
  change ‖sourceRGVacuumForestRow g d (K i) z‖ ≤
    jetKernelOneStepCompleteMajorant (q := q) (n := n) d.family g.value L R (fun _ _ => 1) (occ z)
  rw [show sourceRGVacuumForestRow g d (K i) z =
      jetKernelOneStepInputProduct d.family L (occ z) * renormalizedVertexCumulant d.family C by
    unfold sourceRGVacuumForestRow
    rw [renormalizedVertexCumulant_eq_forest d.family heven]]
  simp only [jetKernelOneStepCompleteMajorant, norm_mul, one_mul, occ,
    jetKernelOneStepOccurrences, Fin.append_left]
  exact mul_le_mul_of_nonneg_left hGram (norm_nonneg _)

end TiltedIsing.Impl.RG
