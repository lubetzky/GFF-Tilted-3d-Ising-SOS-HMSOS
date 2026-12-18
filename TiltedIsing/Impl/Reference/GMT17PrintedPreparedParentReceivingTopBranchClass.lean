-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopChildClass
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBranchClasses
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import Mathlib.Tactic

/-! # Substituting the sampled inherited children in the first positive branch -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The same line and Gram constants also give shell control at zero
spatial weight. This permits insertion of a finite sampled child
without requesting a new stretched-exponential estimate for it. -/
private noncomputable def receivingShellControl_zeroWeight
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) :
    JetKernelTreeShellControl g 0 s c₁ cΓ := by
  have hle (l m : JetLeg) (x : Position) :
      ‖g.value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight 0 s x ≤
        ‖g.value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ s x := by
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold jetKernelOneStepLineWeight
    rw [zero_mul, Real.exp_zero, Real.one_le_exp_iff]
    exact mul_nonneg S.kappa_nonneg (Real.sqrt_nonneg _)
  have hs (l m : JetLeg) := (S.line_summable l m).of_nonneg_of_le
    (fun x => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (hle l m)
  letI gramNorm := S.normedGroup
  letI gramInner := S.innerSpace
  exact ⟨S.gramSpace, S.left, S.right, le_rfl,
    S.scale_pos, S.line_pos, S.gram_pos, S.gram, S.left_bound, S.right_bound, hs,
    fun l m => ((hs l m).tsum_le_tsum (hle l m) (S.line_summable l m)).trans (S.line_bound l m)⟩

private def inheritedInsertFibreEquiv {I T : Type} (child : I → T) (τ : T) :
    {v : Unit ⊕ I // v.map id child = .inr τ} ≃ {i : I // child i = τ} where
  toFun
    | ⟨.inr v, h⟩ => ⟨v, Sum.inr.inj h⟩
    | ⟨.inl (), h⟩ => nomatch h
  invFun i := ⟨.inr i.val, congrArg Sum.inr i.property⟩
  left_inv := by rintro ⟨(v | v), h⟩ <;> first | rfl | cases h
  right_inv := by intro i; rfl

/-- In the first positive-shell branching fibre of inherited children,
the incoming chart roots can be replaced by the sampled printed
children. The signed total retains the branch insertion factorial. -/
theorem printedPreparedShellOne_inheritedBranch_hasSum_of_mass (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z : ℝ), |a| < r → |z| ≤ 1 / 96 →
      ∀ {k : ℕ} (trees : Fin (k + 2) → ShellTree 0) (d : ℕ) (q : Probe 2 (2 * (d + 1))),
      let R := printedPreparedShellOneSeed D a z
      let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
      let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
      let U := R.insert (preparedParentPrintedQuarticKernel D 1 (w : ℂ))
      let O := U.contract g
      let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
      let L (i : Fin (k + 2)) :=
        printedPreparedSampledChildKernel D a 0 past (bareCoordinate a) z (.inr (trees i))
      ∀ (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
        (_S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
        (_hreserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
        (x : ℝ) (_hx : 0 ≤ x) (_hsmall : (c₁ / cΓ) * x ≤ 1),
        (∑' v, (U.term v).normAt Q.κ Q.ρ Q.s) ≤ ENNReal.ofReal x →
        HasSum (fun v : {v : O.Ix // printedPreparedOutputTree (printedPreparedShellOneTree D a z) v =
            .inr (.inr ⟨k, fun i => .inr (trees i)⟩)} =>
          (O.term v.val).lowForm (2 * d) (preparedParentCellProbe D q))
          (∑' t : JetKernelOneStepColorDatum (k + 2),
            ((JetKernel.oneStepColorContraction g (k + 2) t L).smul
              (((k + 2).factorial : ℂ)⁻¹)).lowForm (2 * d) (preparedParentCellProbe D q)) := by
  obtain ⟨r, hr, hfibre⟩ := printedPreparedTopChild_chartFibre_lowEquivalent_sampled D
  refine ⟨r, hr, ?_⟩
  intro a w z ha hz k trees d q R s g U O past L Q c₁ cΓ S hreserve x hx hsmall hMass
  let child := printedPreparedShellOneTree D a z
  let Q₀ : JetKernelTreeNormParameters := { Q with κ := 0 }
  let S₀ : JetKernelTreeShellControl g Q₀.κ Q₀.s c₁ cΓ := receivingShellControl_zeroWeight S
  have hMass₀ : (∑' v, (U.term v).normAt Q₀.κ Q₀.ρ Q₀.s) ≤ ENNReal.ofReal x :=
    (ENNReal.tsum_le_tsum fun v =>
      (U.term v).normAt_le_of_spatialWeight_le Q.scale_pos.le S.kappa_nonneg).trans hMass
  have hL (i : Fin (k + 2)) : (L i).FiniteAt Q₀.κ Q₀.ρ Q₀.s :=
    printedPreparedSampledChildKernel_finiteAt_zero D a 0 past (by simp [past])
      (by simp [past, dressingDefined]) (bareCoordinate a) z (.inr (trees i)) Q.ρ Q.s
  have hguard : ‖KernelChart.z (preparedParentCellFiniteHistory s)‖ < 1 := by
    change ‖(z : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hz.trans_lt (by norm_num)
  have h := printedPreparedOutputBranch_hasSum_of_preparedClasses D s hguard R Q₀ S₀
    le_rfl hreserve x hx hsmall child (fun i => .inr (trees i)) L hL d q
  apply h hMass₀
  intro i
  let e := inheritedInsertFibreEquiv child (trees i)
  have he :
      JetKernel.tsum (fun v : {v : U.Ix // v.map id child = .inr (trees i)} => U.term v.val) =
        JetKernel.tsum (fun v : {v : R.Ix // child v = trees i} => R.term v.val) := by
    apply JetKernel.ext_value
    funext n a x
    change (∑' v : {v : Unit ⊕ R.Ix // v.map id child = .inr (trees i)},
      (U.term v.val).value n a x) =
      ∑' v : {v : R.Ix // child v = trees i}, (R.term v.val).value n a x
    refine (tsum_congr ?_).trans (e.tsum_eq (fun v => (R.term v.val).value n a x))
    rintro ⟨(v | v), hv⟩
    · cases hv
    · rfl
  change (JetKernel.tsum (fun v : {v : U.Ix // v.map id child = .inr (trees i)} =>
    U.term v.val)).LowEquivalent (chartCellSamplingRadius D 1) (L i)
  exact he.symm ▸ hfibre a z ha hz (trees i)

end TiltedIsing.Impl.Reference.GMT17Printed
