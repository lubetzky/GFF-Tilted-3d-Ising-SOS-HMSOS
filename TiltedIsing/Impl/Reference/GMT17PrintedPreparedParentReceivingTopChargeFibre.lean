-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingShellOneFibre
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildKernel
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopChargeTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildProbe
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredMass
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedPointIndex
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTreeSplit
import all TiltedIsing.Impl.Reference.GMT17PrintedRecursiveWords
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentFreshFibreNormalization
import TiltedIsing.Impl.RG.JetKernelOneStepWickClassSeries
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim
import Mathlib.Tactic

/-! # Incoming top child and its chart-root fibre on common printed packets -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem pointMass_mul_factorial_ge_symbolMass (F : TreeWords) (d : ℕ) :
    F.symbolMass d ≤ ((2 * (d + 1)).factorial : ℝ) * F.pointMass := by
  induction F with
  | nil => simp [TreeWords.symbolMass, TreeWords.pointMass]
  | cons M F ih =>
    obtain ⟨m, M⟩ := M
    simp only [TreeWords.symbolMass, TreeWords.pointMass, List.map_cons, List.sum_cons] at ih ⊢
    rw [mul_add ((2 * (d + 1)).factorial : ℝ)]
    refine add_le_add ?_ ih
    by_cases h : m = d
    · subst m
      rw [ite_eq_left rfl]
      exact le_of_eq (by ring)
    · rw [ite_eq_right h]
      exact mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _)
        (Finset.prod_nonneg fun i _ => fieldMass_nonneg (M.field i)))

private theorem anchorTest_cons (F : TreeWords) (M : WeightedWord) {j d : ℕ}
    (q : Probe j (2 * (d + 1))) (t : Position) :
    TreeWords.anchorTest (M :: F) q t =
      (if h : M.1 = d then M.2.weight *
        wordTest q (fun i => printedFieldTranslate t ((h ▸ M.2.field) i)) else 0) +
        F.anchorTest q t := by
  classical
  simp only [TreeWords.anchorTest, TreeWords.read, TreeWords.sumWords, List.map_cons,
    List.sum_cons, wordShape]
  split_ifs with h <;> simp [h]

private theorem TreeWords.anchorTest_chargeSum_eq_pointSector (D : InfraredShellData)
    (F : TreeWords) {j d : ℕ} (hj : 1 ≤ j) (q : Probe j (2 * (d + 1))) (t : Position) :
    let I := {v : TreeWordPointIndex F // (F.get v.1).1 = d}
    let leg (v : I) (i : Fin (2 * (d + 1))) :=
      (v.val.2 (Fin.cast (congrArg (fun k => 2 * (k + 1)) v.property.symm) i)).val
    (∑ γ : Fin (2 * (d + 1)) → Fin 4, F.anchorTest (preparedParentChargeProbe q γ) t) =
      ∑ π : Equiv.Perm (Fin (2 * (d + 1))), (Equiv.Perm.sign π : ℂ) *
        ∑ v : I, v.val.coefficient * ∏ i,
          preparedParentRestoredCellFieldTest D q t i (planeFieldAt (leg v (π.symm i))) := by
  classical
  intro I leg
  let u := MultilinearMap.mkPiAlgebra ℂ (Fin (2 * (d + 1))) ℂ
  let T (π : Equiv.Perm (Fin (2 * (d + 1)))) := u.compLinearMap
    (fun i => preparedParentRestoredCellFieldTest D q t (π i))
  have ht (π : Equiv.Perm (Fin (2 * (d + 1)))) (V : Fin (2 * (d + 1)) → PlaneField) :
      T π V = ∏ i, preparedParentRestoredCellFieldTest D q t i (V (π.symm i)) := by
    simpa only [T, u, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      Equiv.symm_apply_apply] using
      Equiv.prod_comp π (fun i => preparedParentRestoredCellFieldTest D q t i (V (π.symm i)))
  have hword (V : Fin (2 * (d + 1)) → PlaneField) :
      (∑ γ : Fin (2 * (d + 1)) → Fin 4,
        wordTest (preparedParentChargeProbe q γ) (fun i => printedFieldTranslate t (V i))) =
      ∑ π : Equiv.Perm (Fin (2 * (d + 1))), (Equiv.Perm.sign π : ℂ) * T π V := by
    rw [preparedParent_wordTest_chargeSum D hj, Matrix.det_apply']
    let inv : Equiv.Perm (Equiv.Perm (Fin (2 * (d + 1)))) :=
      ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩
    refine Fintype.sum_equiv inv _ _ fun π => ?_
    simp only [inv, Equiv.coe_fn_mk, Matrix.of_apply, ht, Equiv.Perm.inv_def,
      Equiv.Perm.sign_symm, Equiv.symm_symm]
  have hresp :
      (∑ γ : Fin (2 * (d + 1)) → Fin 4, F.anchorTest (preparedParentChargeProbe q γ) t) =
      ∑ π : Equiv.Perm (Fin (2 * (d + 1))), (Equiv.Perm.sign π : ℂ) * F.response d (T π) := by
    induction F with
    | nil => simp [TreeWords.anchorTest, TreeWords.read, TreeWords.sumWords, TreeWords.response]
    | cons M F ih =>
      obtain ⟨m, M⟩ := M
      simp only [anchorTest_cons]
      by_cases hm : m = d
      · subst m
        simp only [TreeWords.response, List.map_cons, List.sum_cons,
          eq_self, dite_true] at ih ⊢
        simp only [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, hword, ih]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun π _ => by ring
      · simp only [TreeWords.response, List.map_cons, List.sum_cons,
          dite_eq_right hm, zero_add] at ih ⊢
        exact ih
  rw [hresp]
  exact Finset.sum_congr rfl fun π _ => congrArg ((Equiv.Perm.sign π : ℂ) * ·) (by
    rw [TreeWords.response_eq_sum_pointSector]
    simp only [ht]
    rfl)

/-- On common printed packets the top-child sampled coefficient agrees
with the original signed torus fibre, with the external factorial once. -/
theorem printedPreparedSampledTopChild_lowForm_eq_printedFibre
    (D : InfraredShellData) (a w z : ℝ) (τ : ShellTree 0) (d : ℕ)
    (q : Probe 1 (2 * (d + 1))) :
    let s : ShellHistory 0 := fun _ => (w, 0)
    let F (p : τ.Positions 0) := (τ.words a 0 s 0 p).flatMap (prepareWord z)
    (printedPreparedSampledChildKernel D a 0 s w z (.inr τ)).lowForm (2 * d)
      (preparedParentCellProbe D q) =
      printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol (F p) d γ) := by
  classical
  intro s F
  have hZ (i : Fin 1) : 1 + (s i).2 ≠ 0 := by simp [s]
  have hD (i : Fin 1) : dressingDefined i.val (s i).2 := by simp [s, dressingDefined]
  let φ := preparedParentCellProbe D q
  let P := PrintedPreparedChildSector a 0 s w z (.inr τ) (2 * d + 1) × Position
  let leg (p : P) (i : Fin (2 * (d + 1))) :=
    branchPointLeg p.1.val (Fin.cast p.1.property.symm i)
  let g (π : Equiv.Perm (Fin (2 * (d + 1)))) (p : P) :=
    p.1.val.2.coefficient * ∏ i,
      preparedParentRestoredCellFieldTest D q p.2 i (planeFieldAt (leg p (π.symm i)))
  have hg (π : Equiv.Perm (Fin (2 * (d + 1)))) : Summable (g π) := by
    have H := (printedPreparedInheritedChild_ordered_hasSum D a 0 s hZ hD w z τ
      (2 * d + 1) q.color φ (preparedParentCellProbe_summableFirst D (by decide) q) π.symm).2
    exact H.summable.congr fun p => by
      simp only [g, φ, preparedParentCellPointTest_cellProbe, ite_true]
      rfl
  have htest :
      (printedPreparedSampledChildKernel D a 0 s w z (.inr τ)).lowForm (2 * d) φ =
        ((2 * (d + 1)).factorial : ℂ)⁻¹ *
          ∑ π : Equiv.Perm (Fin (2 * (d + 1))), (Equiv.Perm.sign π : ℂ) * ∑' p, g π p := by
    rw [printedPreparedSampledTopChild_lowForm_eq_full_charge_sum D a w z τ d φ
      (preparedParentCellProbe_summableFirst D (by decide) q)]
    congr 1
    refine (Finset.sum_eq_single q.color ?_ ?_).trans ?_
    · intro α _ hα
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hα
      apply Finset.sum_eq_zero
      intro π _
      have hz (p : P) :
          ∏ i, preparedParentCellPointTest (φ i (α i)) (leg p (π.symm i)) p.2 = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [φ, preparedParentCellPointTest_cellProbe, Ne.symm hi]
      change (Equiv.Perm.sign π : ℂ) * (∑' p : P, p.1.val.2.coefficient * ∏ i,
        preparedParentCellPointTest (φ i (α i)) (leg p (π.symm i)) p.2) = 0
      simp only [hz, mul_zero, tsum_zero]
    · simp
    · simp only [g, φ, preparedParentCellPointTest_cellProbe, ite_true]
      rfl
  rw [htest]
  change ((2 * (d + 1)).factorial : ℂ)⁻¹ * _ = ((2 * (d + 1)).factorial : ℂ)⁻¹ * _
  congr 1
  let I (p : τ.Positions 0) := {v : TreeWordPointIndex (F p) // ((F p).get v.1).1 = d}
  let Q := Σ p : τ.Positions 0 × Position, I p.1
  let e : Q ≃ P :=
    { toFun := fun ⟨⟨p, t⟩, v⟩ => (⟨⟨p, v.val⟩, by
        change 2 * (((F p).get v.val.1).1 + 1) = (2 * d + 1) + 1
        rw [v.property]
        rfl⟩, t)
      invFun := fun ⟨⟨⟨p, v⟩, h⟩, t⟩ => ⟨(p, t), ⟨v, by
        change 2 * (((F p).get v.1).1 + 1) = (2 * d + 1) + 1 at h
        change ((F p).get v.1).1 = d
        omega⟩⟩
      left_inv := by rintro ⟨⟨p, t⟩, v⟩; rfl
      right_inv := by rintro ⟨⟨⟨p, v⟩, h⟩, t⟩; rfl }
  let f (π : Equiv.Perm (Fin (2 * (d + 1)))) (p : Q) := (Equiv.Perm.sign π : ℂ) * g π (e p)
  have hf (π) : Summable (f π) := ((hg π).comp_injective e.injective).mul_left _
  have hm : Summable fun p => TreeWords.symbolMass (F p) d :=
    ((τ.preparedPointMass_summable a 0 s hZ hD z 0).mul_left
      ((2 * (d + 1)).factorial : ℝ)).of_nonneg_of_le
      (fun p => TreeWords.symbolMass_nonneg (F p) d) fun p =>
        pointMass_mul_factorial_ge_symbolMass (F p) d
  let G (γ : Fin (2 * (d + 1)) → Fin 4) (p : τ.Positions 0 × Position) :=
    TreeWords.anchorTest (F p.1) (preparedParentChargeProbe q γ) p.2
  have hG (γ) : Summable (G γ) :=
    (TreeWords.summable_joint_anchorTest_of_symbolMass F (preparedParentChargeProbe q γ) hm).of_norm
  have hrow (p : τ.Positions 0 × Position) : (∑ π, ∑ v : I p.1, f π ⟨p, v⟩) = ∑ γ, G γ p := by
    rw [TreeWords.anchorTest_chargeSum_eq_pointSector D (F p.1) (by decide) q p.2]
    exact Finset.sum_congr rfl fun π _ => by rw [Finset.mul_sum]; rfl
  calc
    _ = ∑ π, ∑' p : Q, f π p := by
      apply Finset.sum_congr rfl
      intro π _
      rw [← e.tsum_eq (g π), ← tsum_mul_left]
    _ = ∑' p : τ.Positions 0 × Position, ∑ γ, G γ p := by
      have hπ (π) : (∑' p : Q, f π p) = ∑' p : τ.Positions 0 × Position,
          ∑ v : I p.1, f π ⟨p, v⟩ :=
        (hf π).tsum_sigma.trans (tsum_congr fun _ => tsum_fintype _)
      have hπs (π) : Summable (fun p : τ.Positions 0 × Position =>
          ∑ v : I p.1, f π ⟨p, v⟩) :=
        (hf π).sigma.congr (fun _ => tsum_fintype _)
      simp_rw [hπ]
      rw [← Summable.tsum_finsetSum (fun π _ => hπs π)]
      exact tsum_congr hrow
    _ = _ := by
      rw [Summable.tsum_finsetSum (fun γ _ => hG γ)]
      apply Finset.sum_congr rfl
      intro γ _
      rw [(hG γ).tsum_prod]
      exact tsum_congr fun p =>
        (TreeWords.hasSum_anchorTest (F p) (preparedParentChargeProbe q γ)).tsum_eq

/-- The inherited chart-root fibre at shell one and the sampled original
child agree on every common printed probe. The normal series is evaluated
using the shell-one joined mass, with the radius chosen before the tree
and the external degree. -/
theorem printedPreparedTopChild_chartFibre_lowForm_eq_sampled (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a z : ℝ), |a| < r → |z| ≤ 1 / 96 →
      ∀ (τ : ShellTree 0) (d : ℕ) (q : Probe 1 (2 * (d + 1))),
        let S := printedPreparedShellOneSeed D a z
        let w := bareCoordinate a
        let s : ShellHistory 0 := fun _ => (w, 0)
        let C := JetKernel.tsum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
          S.term i.val)
        C.lowForm (2 * d) (preparedParentCellProbe D q) =
          (printedPreparedSampledChildKernel D a 0 s w z (.inr τ)).lowForm (2 * d)
            (preparedParentCellProbe D q) := by
  obtain ⟨rF, hrF, hF⟩ := printedPreparedShellOneSeed_hasSum_fibre D
  obtain ⟨κ, b, hκ, hb, hM⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨A, rM, _, hrM, hm⟩ := hM κ b hκ le_rfl le_rfl
  refine ⟨min rF rM, lt_min hrF hrM, ?_⟩
  intro a z ha hz τ d q S w s C
  let l := infraredScale D 1
  have hl : 0 < l := div_pos D.dStar.property (by positivity)
  have hmass : (∑' i, (S.term i).normAt κ b l) < ⊤ :=
    ((ENNReal.tsum_le_tsum fun i => wickNormAt_le_joinedNormAt _ _ _ _ hκ.le hl.le).trans
      (hm a z (ha.trans_le (min_le_right _ _)) hz).2.2).trans_lt ENNReal.ofReal_lt_top
  have hC :
      (∑' i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ},
        (S.term i.val).normAt κ b l) < ⊤ :=
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans_lt hmass
  calc
    _ = ∑' i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ},
        (S.term i.val).lowForm (2 * d) (preparedParentCellProbe D q) :=
      JetKernel.lowForm_tsum_of_norms _ hκ.le (zero_lt_one.trans_le hb) hl hC _ _
        (preparedParentCellProbe_summableFirst D (by decide) q)
    _ = _ := (hF a z (ha.trans_le (min_le_left _ _)) hz d q τ).tsum_eq.trans
      (printedPreparedSampledTopChild_lowForm_eq_printedFibre D a w z τ d q).symm

private theorem lowForm_cellPackets_eq_sum_probes (D : InfraredShellData) {j : ℕ}
    (K : JetKernel chartCellFermi) (m : ℕ) (b : Fin (m + 2) → Fin 4 → Packet j) :
    K.lowForm m (fun i α => preparedParentCellPacket D (b i α) α) =
      ∑ color : Fin (m + 2) → Fin 4,
        K.lowForm m (preparedParentCellProbe D ⟨color, fun i => b i (color i)⟩) := by
  classical
  let φ : JetLowFamily (chartCellSamplingRadius D j) (m + 2) :=
    fun i α => preparedParentCellPacket D (b i α) α
  let ψ (color : Fin (m + 2) → Fin 4) :=
    preparedParentCellProbe D ⟨color, fun i => b i (color i)⟩
  change K.lowForm m φ = ∑ color, K.lowForm m (ψ color)
  simp only [JetKernel.lowForm, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  let color (i : Fin (m + 2)) := (α i).1
  rw [Finset.sum_eq_single_of_mem color (Finset.mem_univ color)]
  · simp only [φ, ψ, color, preparedParentCellProbe, JetLowFamily.jetValue, ite_true]
  · intro c _ hc
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
    have hz (x : Fin (m + 2) → Position) :
        ∏ i, (ψ c).jetValue i (α i) (x i) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      change ((ψ c i (α i).1).jet (α i).2).value (jetShellSite (x i)) = 0
      have hn : c i ≠ (α i).1 := hi
      simpa only [ψ, preparedParentCellProbe, ite_eq_right hn] using
        freshPacket_zero_value D j (α i).1 (α i).2 (x i)
    simp only [hz, mul_zero, tsum_zero]

/-- The shell-one chart-root comparison permits an independent printed
packet for each charge at each slot. This covers products of mixed charge
packets once their individual densities are realized in the printed
incoming support. -/
theorem printedPreparedTopChild_chartFibre_lowForm_eq_sampled_cellPackets
    (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a z : ℝ), |a| < r → |z| ≤ 1 / 96 →
      ∀ (τ : ShellTree 0) (d : ℕ) (b : Fin (2 * (d + 1)) → Fin 4 → Packet 1),
        let S := printedPreparedShellOneSeed D a z
        let w := bareCoordinate a
        let s : ShellHistory 0 := fun _ => (w, 0)
        let C := JetKernel.tsum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
          S.term i.val)
        let φ (i : Fin (2 * (d + 1))) (α : Fin 4) := preparedParentCellPacket D (b i α) α
        C.lowForm (2 * d) φ =
          (printedPreparedSampledChildKernel D a 0 s w z (.inr τ)).lowForm (2 * d) φ := by
  obtain ⟨r, hr, h⟩ := printedPreparedTopChild_chartFibre_lowForm_eq_sampled D
  refine ⟨r, hr, ?_⟩
  intro a z ha hz τ d b S w s C φ
  change C.lowForm (2 * d) (fun i α => preparedParentCellPacket D (b i α) α) =
    (printedPreparedSampledChildKernel D a 0 s w z (.inr τ)).lowForm (2 * d)
      (fun i α => preparedParentCellPacket D (b i α) α)
  simp only [lowForm_cellPackets_eq_sum_probes]
  exact Finset.sum_congr rfl fun color _ =>
    h a z ha hz τ d ⟨color, fun i => b i (color i)⟩

end TiltedIsing.Impl.Reference.GMT17Printed
