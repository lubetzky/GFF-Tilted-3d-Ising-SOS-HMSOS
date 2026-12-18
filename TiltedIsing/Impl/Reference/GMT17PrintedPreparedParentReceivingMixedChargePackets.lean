-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildLowForm
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedFastCharge
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentPacketNormalization
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCommonTest
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBalancedFibre
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTreeTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopChargeFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildProbe
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopChargeTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedPreparedResponse
import Mathlib.Tactic

/-! # Unbalanced packets of a prepared mixed branch -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem mixedBranch_pointSector_eq_zero {j k : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory (j + 1))
    (children : Fin (k + 2) → Unit ⊕ ShellTree j)
    (hchildren : ∀ i, match children i with | .inl _ => True | .inr τ => τ.OnlyInherited j)
    (hzero : (s 0).2 = 0) (hguard : ∀ i, ‖((s i).2 : ℂ)‖ < 1) (z : ℝ)
    (p : ShellTree.Positions (j + 1) (.inr ⟨k, children⟩)) (t : Position)
    (d : ℕ) (hd : 0 < d) (b : Fin (2 * (d + 1)) → Fin 4) (hb : ¬ InfraredBalancedLabels b)
    (φ : JetLowFamily (chartCellSamplingRadius D (j + 2)) (2 * (d + 1))) :
    let F := (ShellTree.words a (j + 1) s (.inr ⟨k, children⟩) 0 p).flatMap (prepareWord z)
    let I := {v : TreeWordPointIndex F // (F.get v.1).1 = d}
    let leg (v : I) (i : Fin (2 * (d + 1))) :=
      (v.val.2 (Fin.cast (congrArg (fun k => 2 * (k + 1)) v.property.symm) i)).val
    (∑ π : Equiv.Perm (Fin (2 * (d + 1))), (π.sign : ℂ) * ∑ v : I, v.val.coefficient *
      ∏ i, preparedParentCellPointTest (φ i (b i)) (leg v (π i)) t) = 0 := by
  classical
  intro F I leg
  let τ : ShellTree (j + 1) := .inr ⟨k, children⟩
  let L (i : Fin (2 * (d + 1))) : PlaneField →ₗ[ℂ] ℂ :=
    Finsupp.linearCombination ℂ fun u : Leg =>
      let y := chartChargeCoordinate (b i) u.1
      (φ i (b i)).value ⟨y.1, y.2⟩
  let T := (MultilinearMap.mkPiAlgebra ℂ (Fin (2 * (d + 1))) ℂ).compLinearMap L
  let A := MultilinearMap.alternatization
    (T.compLinearMap fun i => printedColorMap (printedChargeRow (b i)))
  let G := A.toMultilinearMap.compLinearMap (fun _ => printedFieldTranslate t)
  have hzero : TreeWords.response F d G = 0 := by
    have he := printedPreparedTreeWords_translate_response a (j + 1) s τ p t z d A.toMultilinearMap
    change TreeWords.response ((τ.words a (j + 1) s t p).flatMap (prepareWord z)) d
      A.toMultilinearMap = TreeWords.response (F.map (translatePrintedWord t)) d A.toMultilinearMap at he
    rw [response_map_translatePrintedWord] at he
    exact he.symm.trans (printedPreparedMixedBranch_response_eq_zero_of_pos a s children hchildren
      hzero hguard p t z d hd b hb T)
  rw [TreeWords.response_eq_sum_pointSector] at hzero
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun v _ => ?_).trans hzero
  calc
    _ = v.val.coefficient * ∑ π : Equiv.Perm (Fin (2 * (d + 1))), (π.sign : ℂ) *
        ∏ i, preparedParentCellPointTest (φ i (b i)) (leg v (π i)) t := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun π _ => by ring
    _ = _ := congrArg (v.val.coefficient * ·) ?_
  change _ = G (fun i => planeFieldAt (leg v i))
  simp only [G, MultilinearMap.compLinearMap_apply, AlternatingMap.coe_multilinearMap, A,
    MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply, T,
    MultilinearMap.mkPiAlgebra_apply, Units.smul_def,
    ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul]
  exact Finset.sum_congr rfl fun π _ => congrArg ((π.sign : ℂ) * ·)
    (Finset.prod_congr rfl fun i _ => (cellCharge_linear_test_eq_at (φ i (b i)) t (leg v (π i))).symm)

private theorem mixedBranch_chargePacket_tsum_eq_zero {j k : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory (j + 1))
    (hZ : ∀ i, 1 + (s i).2 ≠ 0) (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (children : Fin (k + 2) → Unit ⊕ ShellTree j)
    (hchildren : ∀ i, match children i with | .inl _ => True | .inr τ => τ.OnlyInherited j)
    (hzero : (s 0).2 = 0) (hguard : ∀ i, ‖((s i).2 : ℂ)‖ < 1) (w z : ℝ)
    (d : ℕ) (hd : 0 < d) (b : Fin (2 * (d + 1)) → Fin 4) (hb : ¬ InfraredBalancedLabels b)
    (φ : JetLowFamily (chartCellSamplingRadius D (j + 2)) (2 * (d + 1))) (hφ : φ.SummableFirst) :
    let τ : ShellTree (j + 1) := .inr ⟨k, children⟩
    let P := PrintedPreparedChildSector a (j + 1) s w z (.inr τ) (2 * d + 1)
    let leg (p : P) (i : Fin (2 * (d + 1))) :=
      branchPointLeg p.val (Fin.cast p.property.symm i)
    (∑ π : Equiv.Perm (Fin (2 * (d + 1))), (π.sign : ℂ) * ∑' p : P × Position,
      p.1.val.2.coefficient * ∏ i, preparedParentCellPointTest (φ i (b i)) (leg p.1 (π i)) p.2) = 0 := by
  classical
  intro τ P leg
  let F (p : τ.Positions (j + 1)) := (τ.words a (j + 1) s 0 p).flatMap (prepareWord z)
  let I (p : τ.Positions (j + 1)) := {v : TreeWordPointIndex (F p) // ((F p).get v.1).1 = d}
  let Q := Σ pt : Position × τ.Positions (j + 1), I pt.2
  let e : Q ≃ P × Position :=
    { toFun := fun ⟨⟨t, p⟩, v⟩ => (⟨⟨p, v.val⟩, by
        change 2 * (((F p).get v.val.1).1 + 1) = (2 * d + 1) + 1
        rw [v.property]
        rfl⟩, t)
      invFun := fun ⟨⟨⟨p, v⟩, h⟩, t⟩ => ⟨(t, p), ⟨v, by
        change 2 * (((F p).get v.1).1 + 1) = (2 * d + 1) + 1 at h
        change ((F p).get v.1).1 = d
        omega⟩⟩
      left_inv := by rintro ⟨⟨t,p⟩, v⟩; rfl
      right_inv := by rintro ⟨⟨⟨p,v⟩, h⟩, t⟩; rfl }
  let g (π : Equiv.Perm (Fin (2 * (d + 1)))) (p : P × Position) :=
    p.1.val.2.coefficient * ∏ i, preparedParentCellPointTest (φ i (b i)) (leg p.1 (π i)) p.2
  have hg (π : Equiv.Perm (Fin (2 * (d + 1)))) : Summable (g π) :=
    (printedPreparedInheritedChild_ordered_hasSum D a (j + 1) s hZ hD w z τ
      (2 * d + 1) b φ hφ π).2.summable
  change (∑ π : Equiv.Perm (Fin (2 * (d + 1))), (π.sign : ℂ) * ∑' p, g π p) = 0
  let f (π : Equiv.Perm (Fin (2 * (d + 1)))) (p : Q) := (π.sign : ℂ) * g π (e p)
  have hf (π : Equiv.Perm (Fin (2 * (d + 1)))) : Summable (f π) :=
    ((hg π).comp_injective e.injective).mul_left _
  have hrow (pt : Position × τ.Positions (j + 1)) : (∑ π, ∑ v : I pt.2, f π ⟨pt, v⟩) = 0 := by
    have he (π) : (∑ v : I pt.2, f π ⟨pt, v⟩) =
        (π.sign : ℂ) * ∑ v : I pt.2, g π (e ⟨pt, v⟩) := by
      rw [Finset.mul_sum]
    simp only [he]
    exact mixedBranch_pointSector_eq_zero D a s children hchildren hzero hguard z pt.2 pt.1 d hd b hb φ
  calc
    _ = ∑ π, ∑' p : Q, f π p := by
      apply Finset.sum_congr rfl
      intro π _
      rw [← e.tsum_eq (g π), ← tsum_mul_left]
    _ = ∑' pt : Position × τ.Positions (j + 1), ∑ π, ∑ v : I pt.2, f π ⟨pt, v⟩ := by
      have hπ (π) : (∑' p : Q, f π p) = ∑' pt : Position × τ.Positions (j + 1),
          ∑ v : I pt.2, f π ⟨pt, v⟩ :=
        (hf π).tsum_sigma.trans (tsum_congr fun _ => tsum_fintype _)
      have hπs (π) : Summable (fun pt : Position × τ.Positions (j + 1) =>
          ∑ v : I pt.2, f π ⟨pt, v⟩) :=
        (hf π).sigma.congr (fun _ => tsum_fintype _)
      simp_rw [hπ]
      rw [← Summable.tsum_finsetSum (fun π _ => hπs π)]
    _ = 0 := by simp only [hrow, tsum_zero]

/-- For a prepared mixed branching child, the point series on the
receiving plateau may include every charge sector in degrees at least
four. The exterior permutation sum cancels the unbalanced sectors
at each original placement and physical anchor. -/
theorem printedPreparedSampledMixedBranch_lowForm_eq_full_charge_sum_of_pos {j k : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory (j + 1))
    (hZ : ∀ i, 1 + (s i).2 ≠ 0) (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (children : Fin (k + 2) → Unit ⊕ ShellTree j)
    (hchildren : ∀ i, match children i with | .inl _ => True | .inr τ => τ.OnlyInherited j)
    (hzero : (s 0).2 = 0) (hguard : ∀ i, ‖((s i).2 : ℂ)‖ < 1) (w z : ℝ)
    (d : ℕ) (hd : 0 < d)
    (φ : JetLowFamily (chartCellSamplingRadius D (j + 2)) (2 * (d + 1))) (hφ : φ.SummableFirst) :
    let τ : ShellTree (j + 1) := .inr ⟨k, children⟩
    let P := PrintedPreparedChildSector a (j + 1) s w z (.inr τ) (2 * d + 1)
    let leg (p : P) (i : Fin (2 * (d + 1))) :=
      branchPointLeg p.val (Fin.cast p.property.symm i)
    (printedPreparedSampledChildKernel D a (j + 1) s w z (.inr τ)).lowForm (2 * d) φ =
      ((2 * (d + 1)).factorial : ℂ)⁻¹ *
        ∑ b : Fin (2 * (d + 1)) → Fin 4,
          ∑ π : Equiv.Perm (Fin (2 * (d + 1))), (π.sign : ℂ) *
            ∑' p : P × Position, p.1.val.2.coefficient *
              ∏ i, preparedParentCellPointTest (φ i (b i)) (leg p.1 (π i)) p.2 := by
  classical
  intro τ P leg
  rw [printedPreparedSampledChildKernel_lowForm_inherited D a (j + 1) s hZ hD w z τ (2 * d) φ hφ]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : InfraredBalancedLabels b
  · rw [ite_eq_left hb]
    let e : Equiv.Perm (Equiv.Perm (Fin (2 * (d + 1)))) :=
      ⟨fun π => π.symm, fun π => π.symm, Equiv.symm_symm, Equiv.symm_symm⟩
    refine Fintype.sum_equiv e _ _ fun π => ?_
    change (π.sign : ℂ) * (∑' p : P × Position, p.1.val.2.coefficient *
      ∏ i, preparedParentCellPointTest (φ i (b i)) (leg p.1 (π.symm i)) p.2) =
      (Equiv.Perm.sign π.symm : ℂ) * (∑' p : P × Position, p.1.val.2.coefficient *
        ∏ i, preparedParentCellPointTest (φ i (b i)) (leg p.1 (π.symm i)) p.2)
    rw [Equiv.Perm.sign_symm]
  · rw [ite_eq_right hb]
    exact (mixedBranch_chargePacket_tsum_eq_zero D a s hZ hD children hchildren hzero
      hguard w z d hd b hb φ hφ).symm

/-- On common printed probes the sampled mixed branch agrees with its
original torus fibre, including the external factorial. The argument
covers every probe in degree at least four and balanced probes in
degree two. -/
theorem printedPreparedSampledMixedBranch_lowForm_eq_printedFibre {j k : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory (j + 1))
    (hZ : ∀ i, 1 + (s i).2 ≠ 0) (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (children : Fin (k + 2) → Unit ⊕ ShellTree j)
    (hchildren : ∀ i, match children i with | .inl _ => True | .inr τ => τ.OnlyInherited j)
    (hzero : (s 0).2 = 0) (hguard : ∀ i, ‖((s i).2 : ℂ)‖ < 1) (w z : ℝ)
    (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) (hq : 0 < d ∨ InfraredBalancedLabels q.color) :
    let τ : ShellTree (j + 1) := .inr ⟨k, children⟩
    (printedPreparedSampledChildKernel D a (j + 1) s w z (.inr τ)).lowForm (2 * d)
      (preparedParentCellProbe D q) =
      printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        ∑' p : τ.Positions (j + 1), torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol ((τ.words a (j + 1) s 0 p).flatMap (prepareWord z)) d γ) := by
  classical
  intro τ
  let F (p : τ.Positions (j + 1)) := (τ.words a (j + 1) s 0 p).flatMap (prepareWord z)
  let φ := preparedParentCellProbe D q
  have hφ : φ.SummableFirst := preparedParentCellProbe_summableFirst D (by omega) q
  let P := PrintedPreparedChildSector a (j + 1) s w z (.inr τ) (2 * d + 1) × Position
  let leg (p : P) (i : Fin (2 * (d + 1))) :=
    branchPointLeg p.1.val (Fin.cast p.1.property.symm i)
  let g (π : Equiv.Perm (Fin (2 * (d + 1)))) (p : P) :=
    p.1.val.2.coefficient * ∏ i,
      preparedParentRestoredCellFieldTest D q p.2 i (planeFieldAt (leg p (π.symm i)))
  have htest :
      (printedPreparedSampledChildKernel D a (j + 1) s w z (.inr τ)).lowForm (2 * d) φ =
        ((2 * (d + 1)).factorial : ℂ)⁻¹ *
          ∑ π : Equiv.Perm (Fin (2 * (d + 1))), (Equiv.Perm.sign π : ℂ) * ∑' p, g π p := by
    rw [printedPreparedSampledChildKernel_lowForm_cellProbe_inherited
      D a (j + 1) s hZ hD w z τ (2 * d) q]
    split_ifs with hb
    · rfl
    · obtain hd | h := hq
      · suffices hsum : (∑ π : Equiv.Perm (Fin (2 * (d + 1))), (π.sign : ℂ) * ∑' p, g π p) = 0 by
          rw [hsum, mul_zero]
        have hsum := mixedBranch_chargePacket_tsum_eq_zero D a s hZ hD children hchildren
          hzero hguard w z d hd q.color hb φ hφ
        refine Eq.trans ?_ hsum
        let e : Equiv.Perm (Equiv.Perm (Fin (2 * (d + 1)))) :=
          ⟨fun π => π.symm, fun π => π.symm, Equiv.symm_symm, Equiv.symm_symm⟩
        refine Fintype.sum_equiv e _ _ fun π => ?_
        simp only [e, Equiv.coe_fn_mk, Equiv.Perm.sign_symm, g, φ,
          preparedParentCellPointTest_cellProbe, ite_true]
        rfl
      · exact (hb h).elim
  rw [htest]
  exact printedPreparedInheritedPointSum_eq_printedFibre D a s hZ hD τ w z d q

end TiltedIsing.Impl.Reference.GMT17Printed
