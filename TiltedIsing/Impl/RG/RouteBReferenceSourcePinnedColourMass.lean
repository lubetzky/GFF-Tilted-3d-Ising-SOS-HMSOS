-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceZeroTransferContraction
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceMarkedWickMass
import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import TiltedIsing.Impl.RG.DensityOrdinarySlot

/-! # Absolute source-pinned mass of one signed colour -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- At fixed colour and retained labels the complete Gram majorant
pays all source-pinned external positions. The residual determinant
stays inside the signed cumulant. -/
theorem routeB_rawColorContraction_sourcePinned_summable_of_discMass
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (g : JetKernelOneStepPairingData p)
    (d : JetKernelOneStepColorDatum (r+1)) {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1) (hρ : 0 < ρ)
    (U : SourceWord → Raw) (V : JetKernel p) (hOrd : U [] = V.value)
    (hV : V.FiniteAt κ ρ s) (root : Fin (r+1)) (e : CoefficientRgEdge)
    (hDisc : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U [e] i.1 i.2.1 i.2.2‖)
    (n : ℕ) (α : Fin n → JetLeg) :
    Summable fun x : Fin n → Pt =>
      ‖sourceRGRawColorContraction g (r+1) d (Function.update (fun _ => U []) root (U [e])) n α x‖ := by
  classical
  by_cases hn : n = d.external
  · subst n
    let A := sourceRGRawMaskedInput d.family d.mask (Function.update (fun _ => U []) root (U [e]))
    let R := Real.sqrt (cΓ*s)
    let X := Fin d.external → Pt
    let Z := Fin (d.pairs + d.pairs) → JetLeg × Pt
    let M := jetKernelOneStepCompleteMajorant d.family g.value A R (fun _ _ => 1)
    have hM : Summable M := by
      unfold M A
      rw [hOrd]
      exact sourceRGRawCompleteMajorant_of_finiteAt_children_and_markedDiscMass
        G hs hρ d root (fun _ => V) (fun _ _ => hV) (U [e]) hDisc R (Real.sqrt_nonneg _)
    have hW (z : Z) :
        ‖renormalizedVertexCumulant d.family (jetKernelOneStepCovariance g.value z)‖ ≤
          jetKernelOneStepWickMajorant d.family (jetKernelOneStepCovariance g.value z) R := by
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
    have hMajor (π : Equiv.Perm (Fin d.external)) :
        Summable (fun u : (X × Z) × Unit =>
          ‖jetKernelOneStepInputProduct d.family A
              (jetKernelOneStepOccurrences u.1.2 (α ∘ π) (u.1.1 ∘ π)) *
            renormalizedVertexCumulant d.family (jetKernelOneStepCovariance g.value u.1.2)‖) := by
      let E (u : (X × Z) × Unit) :=
        jetKernelOneStepOccurrences u.1.2 (α ∘ π) (u.1.1 ∘ π)
      have hE : Function.Injective E := by
        intro u v h
        apply Prod.ext _ (Subsingleton.elim _ _)
        apply Prod.ext
        · funext i
          have hAt := congrArg (fun z => (z (Fin.natAdd (d.pairs+d.pairs) (π.symm i))).2) h
          simpa only [E, jetKernelOneStepOccurrences, Fin.append_right, Function.comp_apply,
            Equiv.apply_symm_apply] using hAt
        · funext i
          have hAt := congrFun h (Fin.castAdd d.external i)
          simpa only [E, jetKernelOneStepOccurrences, Fin.append_left] using hAt
      refine (hM.comp_injective hE).of_nonneg_of_le (fun _ => norm_nonneg _) fun u => ?_
      have hC : (fun i => E u (Fin.castAdd d.external i)) = u.1.2 := by
        funext i
        simp only [E, jetKernelOneStepOccurrences, Fin.append_left]
      change ‖_ * _‖ ≤ M (E u)
      simp only [M, jetKernelOneStepCompleteMajorant, one_mul, norm_mul]
      change _ ≤ ‖jetKernelOneStepInputProduct d.family A (E u)‖ *
        jetKernelOneStepWickMajorant d.family
          (jetKernelOneStepCovariance g.value (fun i => E u (Fin.castAdd d.external i))) R
      refine (mul_le_mul_of_nonneg_left (hW u.1.2) (norm_nonneg _)).trans_eq ?_
      exact congrArg (fun z : Z => ‖jetKernelOneStepInputProduct d.family A (E u)‖ *
        jetKernelOneStepWickMajorant d.family (jetKernelOneStepCovariance g.value z) R) hC.symm
    have hRows := sourceRGAlternatingContraction_summable_rows_of_jointMass d.family g.value
      (fun _ : Unit => A) α hMajor
    have hInjective : Function.Injective (fun x : X => (x, ())) :=
      fun _ _ h => congrArg Prod.fst h
    have hRestrict := hRows.comp_injective hInjective
    have hd : d.external =
        firstTreeRoleCount (jetKernelOneStepInputRole d.selection
          (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .external := rfl
    simp only [sourceRGRawColorContraction, sourceRGRawSector, dite_eq_left hd]
    exact hRestrict
  · change ¬ n = firstTreeRoleCount (jetKernelOneStepInputRole d.selection
      (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .external at hn
    simp only [sourceRGRawColorContraction, sourceRGRawSector, dite_eq_right hn, norm_zero,
      summable_zero]

end TiltedIsing.Impl.RG.Packet3
