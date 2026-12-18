-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYAllocationMass
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceMarkedWickMass

/-! # Joint outgoing position mass of a family of marked allocations -/

public section

namespace TiltedIsing.Impl.RG

open Packet3

private theorem colorCumulant_le_shellMajorant
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} {g : JetKernelOneStepPairingData p}
    (d : JetKernelOneStepColorDatum (r+1)) {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1)
    (z : Fin (d.pairs + d.pairs) → JetLeg × Pt) :
    ‖renormalizedVertexCumulant d.family (jetKernelOneStepCovariance g.value z)‖ ≤
      jetKernelOneStepWickMajorant d.family (jetKernelOneStepCovariance g.value z)
        (Real.sqrt (cΓ * s)) := by
  let R := Real.sqrt (cΓ * s)
  let := G.normedGroup
  let := G.innerSpace
  have hEven (l : Fin (r+1)) : Even (d.family.words l).length := by
    rw [d.length]
    exact d.even l
  exact jetKernelOneStep_cumulant_le_majorant d.family hEven _
    (fun k => G.left (z (Fin.castAdd d.pairs k)))
    (fun k => G.right (z (Fin.natAdd d.pairs k))) R (Real.sqrt_nonneg _)
    (fun k l => G.gram _ _)
    (fun k => (G.left_bound _).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (pow_le_one₀ G.scale_pos.le hs)))
    (fun k => (G.right_bound _).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (pow_le_one₀ G.scale_pos.le hs)))

/-- A joint complete occurrence majorant pays the signed contractions
jointly in the family index and the outgoing positions at a fixed jet word. -/
theorem sourceRGRawColorContraction_joint_summable_of_completeMajorant
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} {g : JetKernelOneStepPairingData p}
    (d : JetKernelOneStepColorDatum (r+1)) {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1)
    {I : Type*} (K : I → Fin (r+1) → SourceRGRawKernel)
    (hMass : Summable (fun z : I × (Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt) =>
      jetKernelOneStepCompleteMajorant d.family g.value
        (sourceRGRawMaskedInput d.family d.mask (K z.1)) (Real.sqrt (cΓ*s)) (fun _ _ => 1) z.2))
    (n : ℕ) (α : Fin n → JetLeg) :
    Summable fun z : (Fin n → Pt) × I => ‖sourceRGRawColorContraction g (r+1) d (K z.2) n α z.1‖ := by
  classical
  by_cases hn : n = d.external
  · subst n
    let A (i : I) := sourceRGRawMaskedInput d.family d.mask (K i)
    let R := Real.sqrt (cΓ*s)
    let X := Fin d.external → Pt
    let Z := Fin (d.pairs + d.pairs) → JetLeg × Pt
    let M (z : I × (Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt)) :=
      jetKernelOneStepCompleteMajorant d.family g.value (A z.1) R (fun _ _ => 1) z.2
    change Summable M at hMass
    have hMajor (π : Equiv.Perm (Fin d.external)) :
        Summable (fun u : (X × Z) × I =>
          ‖jetKernelOneStepInputProduct d.family (A u.2)
              (jetKernelOneStepOccurrences u.1.2 (α ∘ π) (u.1.1 ∘ π)) *
            renormalizedVertexCumulant d.family (jetKernelOneStepCovariance g.value u.1.2)‖) := by
      let occurrence (u : (X × Z) × I) :=
        jetKernelOneStepOccurrences u.1.2 (α ∘ π) (u.1.1 ∘ π)
      let E (u : (X × Z) × I) := (u.2, occurrence u)
      have hE : Function.Injective E := by
        intro u v h
        apply Prod.ext _ (congrArg Prod.fst h)
        apply Prod.ext
        · funext i
          have hAt := congrArg (fun z => (z (Fin.natAdd (d.pairs+d.pairs) (π.symm i))).2) (congrArg Prod.snd h)
          simpa only [E, occurrence, jetKernelOneStepOccurrences, Fin.append_right, Function.comp_apply,
            Equiv.apply_symm_apply] using hAt
        · funext i
          have hAt := congrFun (congrArg Prod.snd h) (Fin.castAdd d.external i)
          simpa only [E, occurrence, jetKernelOneStepOccurrences, Fin.append_left] using hAt
      refine (hMass.comp_injective hE).of_nonneg_of_le (fun _ => norm_nonneg _) fun u => ?_
      have hC : (fun i => occurrence u (Fin.castAdd d.external i)) = u.1.2 := by
        funext i
        simp only [occurrence, jetKernelOneStepOccurrences, Fin.append_left]
      change ‖_ * _‖ ≤ M (E u)
      simp only [M, E, jetKernelOneStepCompleteMajorant, one_mul, norm_mul]
      change _ ≤ ‖jetKernelOneStepInputProduct d.family (A u.2) (occurrence u)‖ *
        jetKernelOneStepWickMajorant d.family
          (jetKernelOneStepCovariance g.value (fun i => occurrence u (Fin.castAdd d.external i))) R
      refine (mul_le_mul_of_nonneg_left (colorCumulant_le_shellMajorant d G hs u.1.2) (norm_nonneg _)).trans_eq ?_
      exact congrArg (fun z : Z => ‖jetKernelOneStepInputProduct d.family (A u.2) (occurrence u)‖ *
        jetKernelOneStepWickMajorant d.family (jetKernelOneStepCovariance g.value z) R) hC.symm
    have hRows := sourceRGAlternatingContraction_summable_rows_of_jointMass d.family g.value
      A α hMajor
    have hd : d.external =
        firstTreeRoleCount (jetKernelOneStepInputRole d.selection
          (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .external := rfl
    simp only [sourceRGRawColorContraction, sourceRGRawSector, dite_eq_left hd]
    exact hRows
  · change ¬ n = firstTreeRoleCount (jetKernelOneStepInputRole d.selection
      (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .external at hn
    simp only [sourceRGRawColorContraction, sourceRGRawSector, dite_eq_right hn, norm_zero,
      summable_zero]

end TiltedIsing.Impl.RG
