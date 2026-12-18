-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBranchClasses
import TiltedIsing.Impl.RG.JetKernelOneStepWickDatumClasses
import TiltedIsing.Impl.RG.JetKernelOneStepWickPhysicalMass
import Mathlib.Tactic

/-! # Tested chart rows for the prepared children at a branching shell -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped InnerProductSpace

/-- The chart integrand on the complete occurrence tuple of a colour
datum, with the connected replica moment kept signed and the retained
packets in the indicated order. -/
@[expose] noncomputable def printedPreparedBranchPacketRow
    {p : Fin 2 → Momentum} {s : ℕ} (g : JetKernelOneStepPairingData p)
    (K : Fin s → JetKernel p) (A : JetKernelOneStepColorDatum s)
    {R : ℝ} (φ : JetLowFamily R A.external) (π : Equiv.Perm (Fin A.external))
    (v : Fin (A.pairs + A.pairs + A.external) → JetLeg × Position) : ℂ :=
  jetKernelOneStepInputProduct A.family (jetKernelOneStepMaskedInput A.family A.mask K) v *
    gaussianReplicaConnectedMoment A.family.blackVertex A.family.whiteVertex
      (jetKernelOneStepCovariance g.value (fun j => v (Fin.castAdd A.external j))) *
    ∏ j : Fin A.external, φ.jetValue (π j)
      (v (Fin.natAdd (A.pairs + A.pairs) j)).1 (v (Fin.natAdd (A.pairs + A.pairs) j)).2

/-- A finite-norm prepared child family gives the signed packet row of
each complete colour datum. The bound justifies its lattice sum at fixed
arity and valences. The complete connected moment is restored before
using the outer colour-datum sum. -/
theorem printedPreparedBranch_lowForm_eq_packetRows
    {p : Fin 2 → Momentum} {r n : ℕ} (g : JetKernelOneStepPairingData p)
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt Q.κ Q.ρ Q.s)
    (A : JetKernelOneStepColorDatum (r + 1)) (hA : A.external = n + 2)
    {R : ℝ} (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst) :
    let ψ : JetLowFamily R A.external := fun i => φ (Fin.cast hA i)
    let row := printedPreparedBranchPacketRow g K A ψ
    (∀ π, Summable (row π)) ∧
      ((JetKernel.oneStepColorContraction g (r + 1) A K).smul
        (((r + 1).factorial : ℂ)⁻¹)).lowForm n φ =
        ((((r + 1).factorial : ℂ)⁻¹ * ((n + 2).factorial : ℂ)⁻¹ *
          (∏ i, (((A.family.words i).length.factorial : ℕ) : ℂ))⁻¹) * A.family.wickSign) *
          ∑ π : Equiv.Perm (Fin A.external), (Equiv.Perm.sign π : ℂ) * ∑' v, row π v := by
  intro ψ row
  let gramNormedGroup := S.normedGroup
  let gramInnerSpace := S.innerSpace
  let B (l : JetLeg) := Real.sqrt (cΓ * Q.s) * Q.s ^ l.2.order
  have hB (l : JetLeg) : 0 ≤ B l :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg S.scale_pos.le _)
  let T := 1 + ∑ l, B l
  have hT : 0 < T := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun l _ => hB l)
  have hBT (l : JetLeg) : B l ≤ T :=
    (Finset.single_le_sum (f := B) (fun l _ => hB l) (Finset.mem_univ l)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hcov (x y : JetLeg × Position) : ‖g.value x y‖ ≤ T ^ 2 := by
    rw [S.gram, sq]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul ((S.left_bound x).trans (hBT x.1))
        ((S.right_bound y).trans (hBT y.1)) (norm_nonneg _) hT.le)
  have H := jetWickPhysical_pinned_majorant_summable A g S.left S.right Q.κ Q.ρ Q.s
    c₁ cΓ T Q.rho_pos S.kappa_nonneg S.scale_pos S.line_pos.le S.gram_pos
    hT.le S.gram S.left_bound S.right_bound S.line_summable S.line_bound K hK
  have hψ (l : JetLeg) : Summable (fun x => ‖ψ.jetValue (Fin.cast hA.symm 0) l x‖) := by
    simpa only [ψ, JetLowFamily.jetValue, Fin.cast_cast, Fin.cast_eq_self] using hφ l
  let heven (i : Fin (r + 1)) : Even (A.family.words i).length := (A.length i).symm ▸ A.even i
  let M := jetKernelOneStepMaskedInput A.family A.mask K
  let F σ v := jetWickMatchingTerm A.family g.value M σ v
  let P (π : Equiv.Perm (Fin A.external)) (v : Fin (A.pairs + A.pairs + A.external) → JetLeg × Position) :=
    ∏ j : Fin A.external, ψ.jetValue (π j)
      (v (Fin.natAdd (A.pairs + A.pairs) j)).1 (v (Fin.natAdd (A.pairs + A.pairs) j)).2
  have hpEq : Fin.cast hA.symm 0 = (⟨0, by
    have h := A.nonconstant
    change 2 ≤ A.external at h
    omega⟩ : Fin A.external) := Fin.ext rfl
  have hpin : Summable (fun v : {v : Fin (A.pairs + A.pairs + A.external) → JetLeg × Position //
      (v (Fin.natAdd (A.pairs + A.pairs) (Fin.cast hA.symm 0))).2 = 0} =>
        jetKernelOneStepCompleteMajorant A.family g.value M T (fun _ _ => 1) v.val) := by
    rw [hpEq]
    exact H
  have hF (π : Equiv.Perm (Fin A.external)) (σ : Equiv.Perm (Fin A.pairs)) :
      Summable (fun v => F σ v * P π v) := by
    suffices ∀ (N : ℕ) (hN : N = n + 2)
      (B : GaussianOccurrenceFamily (Fin (r + 1)) (A.pairs + A.pairs + N))
      (he : ∀ i, Even (B.words i).length)
      (mask : (i : Fin (r + 1)) → (Fin (B.words i).length → JetLeg) → Prop)
      (χ : JetLowFamily R N)
      (hχ : ∀ l, Summable (fun x => ‖χ.jetValue (Fin.cast hN.symm 0) l x‖))
      (hpin' : Summable (fun v : {v : Fin (A.pairs + A.pairs + N) → JetLeg × Position //
        (v (Fin.natAdd (A.pairs + A.pairs) (Fin.cast hN.symm 0))).2 = 0} =>
          jetKernelOneStepCompleteMajorant B g.value (jetKernelOneStepMaskedInput B mask K)
            T (fun _ _ => 1) v.val))
      (π' : Equiv.Perm (Fin N)),
        Summable (fun v : Fin (A.pairs + A.pairs + N) → JetLeg × Position =>
          jetWickMatchingTerm B g.value (jetKernelOneStepMaskedInput B mask K) σ v *
            ∏ j : Fin N, χ.jetValue (π' j)
              (v (Fin.natAdd (A.pairs + A.pairs) j)).1 (v (Fin.natAdd (A.pairs + A.pairs) j)).2) from
      this A.external hA A.family heven A.mask ψ hψ hpin π
    intro N hN B he mask χ hχ hpin' π'
    subst N
    have hh := jetWickMatchingTerm_permutedLowForm_summable B he g mask K σ T hT hcov χ
      (by intro l; simpa only [Fin.cast_eq_self] using hχ l) π'.symm hpin'
    apply (hh.congr ?_).of_norm
    intro v
    congr 2
    rw [← Equiv.prod_comp π']
    simp
  have hrow (π : Equiv.Perm (Fin A.external)) (v) :
      (∑ σ, F σ v * P π v) = row π v := by
    change (∑ σ, F σ v * P π v) =
      jetKernelOneStepInputProduct A.family M v *
        gaussianReplicaConnectedMoment A.family.blackVertex A.family.whiteVertex
          (jetKernelOneStepCovariance g.value (fun j => v (Fin.castAdd A.external j))) * P π v
    rw [diracReplicaConnectedMoment_wick_graph_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => rfl
  have hsum (π : Equiv.Perm (Fin A.external)) :
      (∑ σ, ∑' v, F σ v * P π v) = ∑' v, row π v := by
    calc
      _ = ∑' v, ∑ σ, F σ v * P π v :=
        (Summable.tsum_finsetSum (s := Finset.univ) (fun σ _ => hF π σ)).symm
      _ = _ := tsum_congr (hrow π)
  refine ⟨fun π => (summable_sum fun σ _ => hF π σ).congr (hrow π), ?_⟩
  haveI : Nonempty (Fin (r + 1)) := ⟨0⟩
  have hW := jetWick_output_wick_sum hA A.family A.nonconstant heven g A.mask K T hT hcov ψ hψ hpin
  have hback : (fun j => ψ (Fin.cast hA.symm j)) = φ := by funext j; simp [ψ]
  rw [hback] at hW
  change ((JetKernel.oneStepColorContraction g (r + 1) A K).smul
    (((r + 1).factorial : ℂ)⁻¹)).lowForm n φ = _
  rw [JetKernel.lowForm_smul]
  change (↑((r + 1).factorial) : ℂ)⁻¹ *
    (JetKernel.oneStepMaskedContraction g A.family A.nonconstant heven A.mask K).lowForm n φ = _
  let f := ((r + 1).factorial : ℂ)⁻¹
  let c := ((n + 2).factorial : ℂ)⁻¹
  let b := c * jetKernelOneStepDatumNormalization A.family * A.family.wickSign
  have hb : b = (∏ i, ((A.family.words i).length.factorial : ℂ))⁻¹ * A.family.wickSign := by
    have hn : ((n + 2).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n + 2)
    have hN := congrArg (fun k : ℕ => (k.factorial : ℂ)) hA
    change ((n + 2).factorial : ℂ)⁻¹ *
      ((A.external.factorial : ℂ) / ∏ i, ((A.family.words i).length.factorial : ℂ)) *
      A.family.wickSign = _
    rw [hN, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  calc
    _ = f * (c * ∑ π : Equiv.Perm (Fin A.external), (Equiv.Perm.sign π : ℂ) *
        (b * ∑ σ, ∑' v, F σ v * P π v)) := congrArg (f * ·) hW
    _ = _ := by
      simp only [hsum, hb, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by dsimp only [f, c]; ring

end TiltedIsing.Impl.Reference.GMT17Printed
