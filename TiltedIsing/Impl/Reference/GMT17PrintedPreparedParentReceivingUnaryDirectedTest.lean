-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingUnaryDirected
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedUnary
import TiltedIsing.Impl.RG.FatPatternResidualGramDeterminant
import Mathlib.Tactic

/-! # Ordered packet evaluation of the directed unary row -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open scoped ENNReal InnerProductSpace

private theorem unaryDetBound {κ s c₁ cΓ : ℝ}
    {g : JetKernelOneStepPairingData chartCellFermi} (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Fin (m + m) → JetLeg × Position,
      ‖(jetKernelOneStepCovariance g.value z).det‖ ≤ B := by
  let gramNormedGroup := S.normedGroup
  let gramInnerSpace := S.innerSpace
  let weight (l : JetLeg) := Real.sqrt (cΓ * s) * s ^ l.2.order
  let A := ∑ l : JetLeg, weight l
  have hw (l) : 0 ≤ weight l := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg S.scale_pos.le _)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun l _ => hw l)
  have hbound (l) : weight l ≤ A :=
    Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ l)
  refine ⟨A ^ m * A ^ m, by positivity, fun z => ?_⟩
  let f (i : Fin m) := S.left (z (Fin.castAdd m i))
  let b (i : Fin m) := S.right (z (Fin.natAdd m i))
  have he : jetKernelOneStepCovariance g.value z =
      Matrix.of fun i j => ⟪f i, b j⟫_ℂ := by
    ext i j
    exact S.gram _ _
  rw [he]
  refine (fatPatternGramHadamard f b).trans ?_
  have hpow : (∏ _ : Fin m, A) = A ^ m := by simp
  rw [← hpow]
  exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => (S.left_bound _).trans (hbound _)))
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => (S.right_bound _).trans (hbound _)))
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (Finset.prod_nonneg (fun _ _ => hA))

/-- Testing every canonical unary address at fixed fast and retained
valences gives a single jointly summable directed determinant row.
The displayed factor keeps the external packet factorial and both fast
ordering factorials explicit. -/
theorem printedPreparedUnaryValences_lowForm_eq_directed {m n : ℕ} (hm : 0 < m)
    (he : Even (n + 2)) (g : JetKernelOneStepPairingData chartCellFermi)
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (hreserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    (K : JetKernel chartCellFermi) (hK : K.FiniteAt Q.κ Q.ρ Q.s)
    {R : ℝ} (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst) :
    let N := n + 2
    let I := PrintedPreparedUnaryValences (m + m + N - 2) N
    let F (u : (Fin N → JetLeg × Position) × (Fin (m + m) → JetLeg × Position)) :=
      printedPreparedUnaryDirectedRow g K u.1 u.2 * ∏ i, φ.jetValue i (u.1 i).1 (u.1 i).2
    Summable F ∧
      (∑ i : I, (JetKernel.oneStepCanonicalSelf g i.val K).lowForm n φ) =
        printedPreparedFibreFactor N * (pairNormalization m / (m.factorial : ℂ)^2) * ∑' u, F u := by
  intro N I F
  obtain ⟨B, hB, hg⟩ := unaryDetBound S m
  have hF := printedPreparedUnaryDirectedRow_joint_summable g K hK
    S.kappa_nonneg Q.rho_pos Q.scale_pos hB hg φ hφ
  refine ⟨hF, ?_⟩
  let V (i : I) := JetKernel.oneStepCanonicalSelf g i.val K
  let T := Q.s / 2
  have hMass := inheritedUnary_fastMass g Q S S.kappa_nonneg hreserve (fun _ : Unit => K)
    (by simpa only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, JetKernel.FiniteAt] using hK)
  have hV (i : I) : (V i).FiniteAt Q.κ Q.ρ T :=
    (ENNReal.le_tsum (f := fun (v : JetKernelOneStepCanonicalSelfIndex × Unit) =>
      (JetKernel.oneStepCanonicalSelf g v.1 K).normAt Q.κ Q.ρ T) (i.val, ())).trans_lt hMass
  let packet (a : Fin N → JetLeg) (x : Fin N → Position) := ∏ j, φ.jetValue j (a j) (x j)
  have hOut (a : Fin N → JetLeg) (i : I) :
      Summable (fun x => (V i).value N a x * packet a x) :=
    ((hV i).lowForm_sector_summable S.kappa_nonneg Q.rho_pos (half_pos Q.scale_pos) n φ hφ a).of_norm
  let c := pairNormalization m / (m.factorial : ℂ)^2
  let E : (Fin N → JetLeg) × (Fin N → Position) ≃ (Fin N → JetLeg × Position) :=
    ⟨fun p j => (p.1 j, p.2 j), fun u => (fun j => (u j).1, fun j => (u j).2),
      fun _ => rfl, fun _ => rfl⟩
  change (∑ i : I, printedPreparedFibreFactor N *
    ∑ a : Fin N → JetLeg, ∑' x : Fin N → Position, (V i).value N a x * packet a x) =
      printedPreparedFibreFactor N * c * ∑' u, F u
  simp only [← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoeff (a : Fin N → JetLeg) (x : Fin N → Position) :
      (∑ i : I, (V i).value N a x * packet a x) =
        c * ∑' z, F (E (a, x), z) := by
    rw [← Finset.sum_mul]
    change (∑ i : I, (V i).value N a x) * _ = _
    have hh := printedPreparedUnaryValences_sum_value_of_finiteAt hm (by omega : 2 ≤ n + 2) he
      g K (E (a, x)) hK S.kappa_nonneg Q.rho_pos Q.scale_pos hB hg
    change (∑ i : I, (V i).value N a x) =
      c * ∑' z, printedPreparedUnaryDirectedRow g K (E (a, x)) z at hh
    rw [hh, mul_assoc, ← tsum_mul_right]
    rfl
  simp_rw [← Summable.tsum_finsetSum (fun i _ => hOut _ i), hcoeff, tsum_mul_left, ← Finset.mul_sum,
    mul_assoc]
  congr 2
  let G (p : (Fin N → JetLeg) × (Fin N → Position)) := ∑' z, F (E p, z)
  have hG : Summable G :=
    ((hF.hasSum.prod_fiberwise fun p => (hF.prod_factor p).hasSum).summable).comp_injective E.injective
  change (∑ a : Fin N → JetLeg, ∑' x : Fin N → Position, G (a, x)) = _
  calc
    _ = ∑' a : Fin N → JetLeg, ∑' x : Fin N → Position, G (a, x) := (tsum_fintype _).symm
    _ = ∑' p, G p := (hG.tsum_prod' hG.prod_factor).symm
    _ = ∑' u, F u :=
      (E.tsum_eq (fun v => ∑' z, F (v, z))).trans (hF.tsum_prod' hF.prod_factor).symm

end TiltedIsing.Impl.Reference.GMT17Printed
