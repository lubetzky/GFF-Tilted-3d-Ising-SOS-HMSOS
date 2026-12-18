-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshChildValue
public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticVertex
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshChildValue
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildLowTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildLowForm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshSelf
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentFreshFibreNormalization
import all TiltedIsing.Impl.Reference.GMT17NativeChartQuarticReinsertion
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCommonTest
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPacketLimit
import Mathlib.Tactic

/-! # Low-form equivalence of the sampled and inserted fresh children -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG
open scoped ENNReal

private theorem freshSample_eval (D : InfraredShellData) (j : ℕ) (α : Fin 4)
    (φ : JetLowFunction (chartCellSamplingRadius D (j + 1)) α) (t : Position) :
    HasSum (fun x : Position =>
      preparedParentCellSample (chartCellSamplingRadius D (j + 1))
        (preparedParentChargeCellSite α (chartCellDisplacement t)) ![x.1, x.2] *
      φ.value (jetShellSite x))
      (φ.value (preparedParentChargeCellSite α (chartCellDisplacement t))) := by
  let R := chartCellSamplingRadius D (j + 1)
  let y := preparedParentChargeCellSite α (chartCellDisplacement t)
  have hπ : 2 * R < Real.pi := by linarith [chartCellSamplingRadius_lt D (j + 1)]
  have H := φ.jet_sampling_circularRadius (chartCellSamplingRadius_pos D (j + 1))
    le_rfl hπ JetMultiIndex.zero y
  apply (finTwoArrowEquiv ℤ).hasSum_iff.mp
  refine H.congr_fun fun x => ?_
  change _ = preparedParentCellSample R y ![x 0, x 1] *
    φ.value ⟨(x 0 : ℝ), (x 1 : ℝ)⟩
  simp only [preparedParentCellSample, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

private theorem freshSample_site (α : Fin 4) (t : Position) :
    preparedParentChargeCellSite α (chartCellDisplacement t) =
      jetShellSite t + if α.val % 2 = 0 then 0 else preparedParentCarryWhiteOffset := by
  rcases t with ⟨x,y⟩
  fin_cases α <;> apply Complex.ext <;>
    norm_num [preparedParentChargeCellSite, chartChargeCoordinate, chartCellMomentum,
      chartCellDisplacement, jetShellSite, preparedParentCarryWhiteOffset] <;> ring

private theorem freshSampled_orderedTest (D : InfraredShellData) (a : ℝ) (j : ℕ)
    (s : ShellHistory j) (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (φ : JetLowFamily (chartCellSamplingRadius D (j + 1)) 4)
    (hφ : φ.SummableFirst) :
    let K := printedPreparedSampledChildKernel D a j s w z (.inl ())
    (∑' x : Fin 4 → Position, K.value 4 jetQuarticWord x *
      ∏ i, (φ i i).value (jetShellSite (x i))) =
      (w / 2 : ℂ) * ∑' t : Position,
        ∏ i, (φ i i).value (preparedParentChargeCellSite i (chartCellDisplacement t)) := by
  classical
  intro K
  let S (t : Position) (x : Fin 4 → Position) := ∏ i,
    preparedParentCellSample (chartCellSamplingRadius D (j + 1))
      (preparedParentChargeCellSite i (chartCellDisplacement t)) ![(x i).1, (x i).2] *
      (φ i i).value (jetShellSite (x i))
  let π := Equiv.swap (1 : Fin 4) 2
  let ψ : JetLowFamily (chartCellSamplingRadius D (j + 1)) 4 := fun i => φ (π i)
  have hπ : π 0 = 0 := by decide
  have hψ : ψ.SummableFirst := by
    intro l
    simpa only [ψ, JetLowFamily.jetValue, hπ] using hφ l
  have hdiag : (∏ i : Fin 4, chartMajoranaInverseEntry i (π i)) = - (1 / 16) := by
    have h1 : π 1 = 2 := by decide
    have h2 : π 2 = 1 := by decide
    have h3 : π 3 = 3 := by decide
    rw [Fin.prod_univ_four, hπ, h1, h2, h3]
    norm_num [chartMajoranaInverseEntry, chartMajoranaEntry, infraredLabelFlavor,
      Complex.star_def, Complex.I_mul_I]
    ring_nf
    norm_num [Complex.I_sq]
  have hsum : Summable (fun p : Position × (Fin 4 → Position) => ‖S p.1 p.2‖) := by
    have h := incomingChild_coset_summable (P := Unit) D j 3 π ψ hψ
      (fun _ (i : Fin 4) => (0, i)) (fun _ => (-16 : ℂ)) (hasSum_fintype _).summable 0
    let E (p : Position × (Fin 4 → Position)) : (Unit × Position) × (Fin 4 → Position) :=
      (((), p.1), p.2 ∘ π)
    have hE : Function.Injective E := fun u v h => Prod.ext
      (congrArg (fun q : (Unit × Position) × (Fin 4 → Position) => q.1.2) h)
      (funext fun i => by
        have h' := congrFun (congrArg (fun q : (Unit × Position) × (Fin 4 → Position) => q.2) h)
          (π.symm i)
        simpa only [E, Function.comp_apply, Equiv.apply_symm_apply] using h')
    refine (h.comp_injective hE).congr fun p => congrArg norm ?_
    change printedPreparedUnpinnedPointRow D (j + 1) (fun i : Fin 4 => (0, i))
      π (-16) (0 + chartCellDisplacement p.1) (p.2 ∘ π) *
      (∏ i, ψ.jetValue i (π i, JetMultiIndex.zero) (p.2 (π i))) = S p.1 p.2
    have hrow := fresh_pointRow D j (-16) π (p.2 ∘ π) p.1
    rw [hdiag] at hrow
    norm_num at hrow
    simp only [zero_add, hrow, JetLowFamily.jetValue, JetLowFunction.jet_zero, ψ]
    let b (i : Fin 4) := preparedParentCellSample (chartCellSamplingRadius D (j + 1))
      (preparedParentChargeCellSite i (chartCellDisplacement p.1)) ![(p.2 i).1, (p.2 i).2]
    let f (i : Fin 4) := (φ i i).value (jetShellSite (p.2 i))
    change ((∏ i, b (π i)) * ∏ i, f (π i)) = ∏ i, b i * f i
    rw [Equiv.prod_comp π b, Equiv.prod_comp π f, Finset.prod_mul_distrib]
  have hval (x : Fin 4 → Position) : K.value 4 jetQuarticWord x *
      (∏ i, (φ i i).value (jetShellSite (x i))) =
        (w / 2 : ℂ) * ∑' t : Position, S t x := by
    have hv := printedPreparedSampledFresh_value_four D a j s hZ hD w z id x
    dsimp only at hv
    simp only [id_eq] at hv
    change K.value 4 jetQuarticWord x = _ at hv
    rw [hv, chartMajoranaInverseEntry_det, mul_assoc, ← tsum_mul_right,
      ← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr fun t => by simp only [S, Finset.prod_mul_distrib]; ring
  simp_rw [hval, tsum_mul_left]
  congr 1
  rw [Summable.tsum_comm (f := S) hsum.of_norm]
  apply tsum_congr
  intro t
  exact ((hasSum_ordered_product _ _ (fun i => freshSample_eval D j i (φ i i) t))).tsum_eq

private theorem freshInserted_orderedTest (D : InfraredShellData) (j : ℕ) (w : ℝ)
    (φ : JetLowFamily (chartCellSamplingRadius D (j + 1)) 4)
    (hφ : φ.SummableFirst) :
    let K := preparedParentPrintedQuarticKernel D (j + 1) (w : ℂ)
    (∑' x : Fin 4 → Position, K.value 4 jetQuarticWord x *
      ∏ i, (φ i i).value (jetShellSite (x i))) =
      (w / 2 : ℂ) * ∑' t : Position,
        ∏ i, (φ i i).value (preparedParentChargeCellSite i (chartCellDisplacement t)) := by
  classical
  intro K
  let F (x : Fin 4 → Position) := K.value 4 jetQuarticWord x *
    ∏ i, (φ i i).value (jetShellSite (x i))
  let e (u : Position × (Position × Position)) : Fin 4 → Position :=
    fun i => (preparedParentCarryTuple u.2).val i + u.1
  have he : Function.Injective e := by
    rintro ⟨t, x, y⟩ ⟨t', x', y'⟩ h
    have ht : t = t' := by simpa [e, preparedParentCarryTuple] using congrFun h 0
    subst t'
    have hx : x = x' := by simpa [e, preparedParentCarryTuple] using congrFun h 1
    have hy : y = y' := by simpa [e, preparedParentCarryTuple] using congrFun h 3
    simp [hx, hy]
  have hr : Function.support F ⊆ Set.range e := by
    intro x hx
    have h : x 2 = x 0 := by
      by_contra hn
      exact hx (by simp [F, K, freshQuartic_value_zero_of_black_ne D (j + 1) w x hn])
    refine ⟨(x 0, x 0 - x 1, x 0 - x 3), funext fun i => ?_⟩
    fin_cases i <;> simp [e, preparedParentCarryTuple, h, sub_eq_add_neg, add_comm]
  change (∑' x, F x) = _
  rw [← he.tsum_eq hr]
  obtain ⟨C, κ, _, hκ, hmass⟩ := preparedParentPrintedQuarticKernel_normAt_le
  let s := infraredScale D (j + 1)
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hK : K.FiniteAt κ 1 s :=
    (hmass D _ (Nat.succ_pos j) κ 1 le_rfl w).trans_lt ENNReal.ofReal_lt_top
  have hF : Summable (F ∘ e) := by
    have h := (hK.lowForm_sector_summable hκ.le zero_lt_one hs 2 φ hφ jetQuarticWord).of_norm
    exact (h.comp_injective he).congr (fun _ => by
      simp only [Function.comp_apply, F, JetLowFamily.jetValue, jetQuarticWord,
        JetLowFunction.jet_zero, jetShellSite])
  change (∑' p, (F ∘ e) p) = _
  rw [hF.tsum_prod' (fun t => hF.prod_factor t), ← tsum_mul_left]
  apply tsum_congr
  intro t
  have hrow (xy : Position × Position) :
      F (e (t, xy)) =
      ((φ 0 0).value (jetShellSite t) * (φ 2 2).value (jetShellSite t)) *
        (K.value 4 jetQuarticWord (preparedParentCarryTuple xy).val *
          ((φ 1 1).value (jetShellSite (t - xy.1)) * (φ 3 3).value (jetShellSite (t - xy.2)))) := by
    have hv := K.translate 4 jetQuarticWord (preparedParentCarryTuple xy).val t
    rw [jetQuarticWord_momentum] at hv
    simp [renormalizedLatticeCharacter, sourceMomentumDot] at hv
    change K.value 4 jetQuarticWord (e (t, xy)) = _ at hv
    unfold F
    rw [hv, Fin.prod_univ_four]
    have h0 : e (t, xy) 0 = t := zero_add _
    have h1 : e (t, xy) 1 = t - xy.1 := by change -xy.1 + t = t - xy.1; abel
    have h2 : e (t, xy) 2 = t := zero_add _
    have h3 : e (t, xy) 3 = t - xy.2 := by change -xy.2 + t = t - xy.2; abel
    rw [h0, h1, h2, h3]
    ring
  simp_rw [Function.comp_apply, hrow, tsum_mul_left]
  rw [(preparedParentPrintedQuarticKernel_hasSum_whitePair D (j + 1) le_rfl w t
    (φ 1 1) (φ 3 3)).tsum_eq]
  simp only [freshSample_site, Fin.prod_univ_four]
  norm_num
  ring

private theorem fresh_four_sector_eq (D : InfraredShellData) (a : ℝ) (j : ℕ)
    (s : ShellHistory j) (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (φ : JetLowFamily (chartCellSamplingRadius D (j + 1)) 4)
    (hφ : ∀ π : Equiv.Perm (Fin 4), JetLowFamily.SummableFirst (fun i => φ (π i)))
    (b : Fin 4 → JetLeg) :
    let K := preparedParentPrintedQuarticKernel D (j + 1) (w : ℂ)
    let L := printedPreparedSampledChildKernel D a j s w z (.inl ())
    (∑' x : Fin 4 → Position, K.value 4 b x * ∏ i, φ.jetValue i (b i) (x i)) =
      ∑' x : Fin 4 → Position, L.value 4 b x * ∏ i, φ.jetValue i (b i) (x i) := by
  classical
  intro K L
  by_cases hb : ∃ π : Equiv.Perm (Fin 4), b ∘ π = jetQuarticWord
  · obtain ⟨π, hπ⟩ := hb
    let ψ : JetLowFamily (chartCellSamplingRadius D (j + 1)) 4 := fun i => φ (π i)
    have He := (freshInserted_orderedTest D j w ψ (hφ π)).trans
      (freshSampled_orderedTest D a j s hZ hD w z ψ (hφ π)).symm
    let E := jetOccurrencePermute (A := Position) π
    have he (M : JetKernel chartCellFermi) :
        (∑' x : Fin 4 → Position, M.value 4 b x * ∏ i, φ.jetValue i (b i) (x i)) =
          (Equiv.Perm.sign π : ℂ) *
            ∑' x : Fin 4 → Position,
              M.value 4 jetQuarticWord x * ∏ i, (ψ i i).value (jetShellSite (x i)) := by
      rw [← E.symm.tsum_eq, ← tsum_mul_left]
      apply tsum_congr
      intro x
      let y := E.symm x
      have hx : y ∘ π = x := by funext i; simp [y, E, jetOccurrencePermute]
      have hM := M.antisymmetric 4 b y π
      rw [hπ, hx] at hM
      have hsign : (Equiv.Perm.sign π : ℂ) * (Equiv.Perm.sign π : ℂ) = 1 := by
        rw [← Int.cast_mul, ← Units.val_mul, ← pow_two, Int.units_sq, Units.val_one, Int.cast_one]
      have hval := congrArg ((Equiv.Perm.sign π : ℂ) * ·) hM
      rw [← mul_assoc, hsign, one_mul] at hval
      have hp := (Equiv.prod_comp π (fun i => φ.jetValue i (b i) (y i))).symm
      change M.value 4 b y * _ = _
      rw [← hval, hp, mul_assoc]
      apply congrArg ((Equiv.Perm.sign π : ℂ) * ·)
      apply congrArg (M.value 4 jetQuarticWord x * ·)
      apply Finset.prod_congr rfl
      intro i _
      change φ.jetValue (π i) ((b ∘ π) i) ((y ∘ π) i) = _
      rw [hπ, hx]
      rfl
    rw [he K, he L, He]
  · have hk (x : Fin 4 → Position) : K.value 4 b x = 0 :=
      freshQuartic_value_eq_zero_of_no_perm D (j + 1) w b x (fun π h => hb ⟨π, h⟩)
    have hl (x : Fin 4 → Position) : L.value 4 b x = 0 := by
      by_cases hz : ∀ i, (b i).2 = JetMultiIndex.zero
      · let α (i : Fin 4) := (b i).1
        have ha : ¬ Function.Injective α := by
          intro h
          let e := Equiv.ofBijective α ((Fintype.bijective_iff_injective_and_card _).mpr ⟨h, rfl⟩)
          apply hb
          refine ⟨e.symm, funext fun i => Prod.ext (e.apply_symm_apply i) (hz (e.symm i))⟩
        obtain ⟨u, v, huv, hne⟩ := Function.not_injective_iff.mp ha
        have hd : (Matrix.of fun i k : Fin 4 => chartMajoranaInverseEntry i (α k)).det = 0 :=
          Matrix.det_zero_of_column_eq hne (fun i => by simp only [Matrix.of_apply, huv])
        rw [show b = fun i => (α i, JetMultiIndex.zero) from
          funext fun i => Prod.ext rfl (hz i)]
        change L.value 4 (fun i => (α i, JetMultiIndex.zero)) x = 0
        rw [printedPreparedSampledFresh_value_four D a j s hZ hD w z]
        simp only [hd, mul_zero, zero_mul, tsum_zero]
      · exact sampledChild_value_zero_of_jet D a j s w z (.inl ()) 2 b hz x
    simp only [hk, hl, zero_mul, tsum_zero]

/-- On the full positive-shell incoming plateau, the assembled fresh
point child can replace the inserted quartic in both the fast and slow
packets. The even-coset factor and inverse Majorana determinant combine
to the per-cell coefficient (w/2). -/
theorem printedPreparedFresh_lowEquivalent_sampled
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2) (w z : ℝ) :
    (preparedParentPrintedQuarticKernel D (j + 1) (w : ℂ)).LowEquivalent
      (chartCellSamplingRadius D (j + 1))
      (printedPreparedSampledChildKernel D a j s w z (.inl ())) := by
  intro n φ hφ
  by_cases hn : n = 2
  · subst n
    let K := preparedParentPrintedQuarticKernel D (j + 1) (w : ℂ)
    let L := printedPreparedSampledChildKernel D a j s w z (.inl ())
    let k := infraredScale D (j + 1)
    have hk : 0 < k := div_pos D.dStar.property (by positivity)
    obtain ⟨C, κ, _, hκ, hm⟩ := preparedParentPrintedQuarticKernel_normAt_le
    have hK : K.FiniteAt κ 1 k :=
      (hm D _ (Nat.succ_pos j) κ 1 le_rfl w).trans_lt ENNReal.ofReal_lt_top
    have hL : L.FiniteAt 0 1 k :=
      printedPreparedSampledChildKernel_finiteAt_zero D a j s hZ hD w z (.inl ()) 1 k
    have hK' := fun b => hK.pinned_summable hκ.le zero_lt_one hk 2 b
    have hL' := fun b => hL.pinned_summable le_rfl zero_lt_one hk 2 b
    apply printedPrepared_lowForm_eq_of_interior_anchor
      (chartCellSamplingRadius_pos D _) ((chartCellSamplingRadius_lt D _).trans
        (by linarith [Real.pi_pos])) hK' hL' _ φ hφ
    apply printedPrepared_symbol_eq_of_cellPackets D (Nat.succ_pos j) 2 hK' hL'
    intro packets
    let ψ (i : Fin 4) (α : Fin 4) := preparedParentCellPacket D (packets i α) α
    have hψ (π : Equiv.Perm (Fin 4)) : JetLowFamily.SummableFirst (fun i => ψ (π i)) := by
      intro l
      let q : Probe (j + 1) 1 := ⟨fun _ => l.1, fun _ => packets (π 0) l.1⟩
      simpa only [ψ, q, JetLowFamily.jetValue, preparedParentCellProbe, ite_true] using
        (preparedParentCellProbe_summableFirst D (Nat.succ_pos j) q l)
    unfold JetKernel.lowForm
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun b _ =>
      fresh_four_sector_eq D a j s hZ hD w z ψ hψ b)
  · have hdeg : n + 2 ≠ 4 := by omega
    simp only [JetKernel.lowForm, freshQuartic_degree D (j + 1) (w : ℂ) _ _ _ hdeg,
      printedPreparedSampledFresh_value_of_degree_ne D a j s w z _ _ _ hdeg, zero_mul, tsum_zero,
      Finset.sum_const_zero, mul_zero]

end TiltedIsing.Impl.Reference.GMT17Printed
