-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareRawTransport
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuarticGerm
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeGerm
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePrintedAnchor
import all TiltedIsing.Impl.Reference.GMT17NativeChartQuarticReinsertion
import TiltedIsing.Impl.Reference.GMT17PrintedTopPlacedGerms
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutLinearity
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim
import Mathlib.Tactic

/-! # The quartic collapse of each fast unary bare contour -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Filter
open scoped ENNReal Topology

private theorem chargeQuarticDensity_zero (F : (Fin 4 → Fin 4) → (Fin 4 → Momentum) → ℂ)
    (hPerm : ∀ σ : Equiv.Perm (Fin 4), F σ 0 = (Equiv.Perm.sign σ : ℂ) * F id 0)
    (hRep : ∀ γ : Fin 4 → Fin 4, ¬ Function.Injective γ → F γ 0 = 0) :
    preparedParentChargeDensity id F 0 = F id 0 / 4 := by
  let E : Equiv.Perm (Fin 4) ≃ {γ : Fin 4 → Fin 4 // Function.Injective γ} :=
    { toFun := fun σ => ⟨σ, σ.injective⟩
      invFun := fun γ => Equiv.ofBijective γ.val γ.property.bijective_of_finite
      left_inv := fun σ => Equiv.ext fun _ => rfl
      right_inv := fun γ => Subtype.ext rfl }
  let A := Matrix.of fun γ α : Fin 4 => chartMajoranaInverseEntry γ α
  let W (γ : Fin 4 → Fin 4) :=
    if ∃ m : Position, ∑ i, fermiPoint (γ i) = momentumShift m then
      F γ 0 * ∏ i, A (γ i) i else 0
  have hw (σ : Equiv.Perm (Fin 4)) : W σ =
      F id 0 * ((Equiv.Perm.sign σ : ℂ) * ∏ i, A (σ i) i) := by
    have hm : (∑ i, fermiPoint (σ i)) = momentumShift (1,1) :=
      (Equiv.sum_comp σ fermiPoint).trans sum_fermiPoint_quartic
    rw [show W σ = F σ 0 * ∏ i, A (σ i) i from ite_eq_left ⟨_, hm⟩,
      hPerm]
    ring
  have hsum : (∑ γ, W γ) = ∑ γ : {γ : Fin 4 → Fin 4 // Function.Injective γ}, W γ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Function.Injective W]
    have hz : (∑ γ ∈ Finset.univ.filter (fun γ => ¬ Function.Injective γ), W γ) = 0 := by
      apply Finset.sum_eq_zero
      intro γ hγ
      have h := (Finset.mem_filter.mp hγ).2
      simp [W, hRep γ h]
    rw [hz, add_zero]
    exact Finset.sum_subtype _ (by simp) _
  change (∑ γ, _) = _
  have hW (γ : Fin 4 → Fin 4) :
      (if ∃ m : Position, ∑ i, fermiPoint (γ i) = momentumShift m then
        F γ 0 * ∏ i, (chartMajoranaInverseEntry (γ i) (id i) * positionCharacter ((0 : Fin 4 → Momentum) i)
          (chartCellSite (id i) 0)) else 0) = W γ := by
    simp [W, A, positionCharacter]
  simp only [hW]
  rw [hsum, ← E.sum_comp, show (fun σ : Equiv.Perm (Fin 4) => W (E σ).val) =
    (fun σ : Equiv.Perm (Fin 4) => W σ) from rfl]
  simp_rw [hw, ← Finset.mul_sum, ← Matrix.det_apply']
  rw [show A.det = 1 / 4 from chartMajoranaInverseEntry_det]
  ring

private theorem bareWord_quartic_zero_permute (M : Fin 4 → PlaneField) (σ : Equiv.Perm (Fin 4)) :
    wordSymbol M σ 0 = (Equiv.Perm.sign σ : ℂ) * wordSymbol M id 0 := by
  let A := Matrix.of fun i γ : Fin 4 => fieldSymbol γ 0 (M i)
  change (A.submatrix id σ).det = _ * A.det
  rw [Matrix.det_permute']

private theorem bareWord_quartic_zero_of_repeat (M : Fin 4 → PlaneField)
    (γ : Fin 4 → Fin 4) (hγ : ¬ Function.Injective γ) : wordSymbol M γ 0 = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hγ
  apply Matrix.det_zero_of_column_eq hne
  intro k
  simp [hij]

private theorem bareTopChargeDensity_quartic_zero (a : ℝ) (e : BareEndpoint) :
    let F := topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) 1
    preparedParentChargeDensity id F 0 = F id 0 / 4 := by
  intro F
  apply chargeQuarticDensity_zero F
  · intro σ
    dsimp only [F]
    rw [printedBareUnaryTopSymbol, printedBareUnaryTopSymbol a e 1 id]
    simp_rw [bareWord_quartic_zero_permute, mul_left_comm (printedPreparedBareUnaryFastWeight e 1 _),
      ← Finset.mul_sum]
    ring
  · intro γ hγ
    dsimp only [F]
    rw [printedBareUnaryTopSymbol]
    simp [bareWord_quartic_zero_of_repeat _ γ hγ]

private theorem bareTerm_value_eq_zero_of_derivative {n : ℕ} (a : ℝ) (e : BareEndpoint)
    (b : Fin n → JetLeg) (x : Fin n → Position) (i : Fin n) (hi : (b i).2 ≠ JetMultiIndex.zero) :
    (printedPreparedBareTerm a e).value n b x = 0 := by
  have h : ¬ ∀ k, (b k).2 = JetMultiIndex.zero := fun H => hi (H i)
  simp [printedPreparedBareTerm, chartCellBare, h]

private theorem topUnary_quartic_value_eq_zero_of_derivative (D : InfraredShellData)
    (a : ℝ) (e : BareEndpoint) (i : PrintedPreparedBareUnarySector e 1) (he : 1 < e.degree)
    (m : Fin 4 → JetMultiIndex) (hm : m ≠ (fun _ => JetMultiIndex.zero)) (x : Fin 4 → Position) :
    ((printedPreparedTopOutput D a).term (.inr (.inl (i.val, e)))).value 4 (fun j => (j, m j)) x = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hm
  have hex : i.val.datum.external = 4 := (i.degrees he).1
  let b (k : Fin i.val.datum.external) := ((Fin.cast hex k), m (Fin.cast hex k))
  have ht := printedPreparedTopUnary_normalized_value D a 0 e i.val b (fun k => x (Fin.cast hex k))
  dsimp only at ht
  have hz (π : Equiv.Perm (Fin i.val.datum.external))
      (f : Fin (i.val.datum.pairs + i.val.datum.pairs) → JetLeg × Position) :
      let v := jetKernelOneStepOccurrences f (b ∘ π) ((x ∘ Fin.cast hex) ∘ π)
      (printedPreparedBareTerm a e).value _ (fun k => (v k).1) (fun k => (v k).2) = 0 := by
    intro v
    let u := Fin.natAdd (i.val.datum.pairs + i.val.datum.pairs) (π.symm (Fin.cast hex.symm j))
    apply bareTerm_value_eq_zero_of_derivative a e _ _ u
    simpa [u, v, jetKernelOneStepOccurrences, b] using hj
  have hR : (((printedPreparedTopOutput D a).term (.inr (.inl (i.val, e)))).normalize
      (1 + ((0 : ℝ) : ℂ))).value i.val.datum.external b (fun k => x (Fin.cast hex k)) = 0 := by
    rw [ht]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro π _
    apply mul_eq_zero_of_right
    calc
      _ = ∑' _ : Fin (i.val.datum.pairs + i.val.datum.pairs) → JetLeg × Position, (0 : ℂ) := by
        apply tsum_congr
        intro f
        have hf := hz π f
        dsimp only at hf ⊢
        split_ifs
        · exact mul_eq_zero_of_left hf _
        · rfl
      _ = 0 := tsum_zero
  let U := (printedPreparedTopOutput D a).term (.inr (.inl (i.val, e)))
  have hCast (N : ℕ) (hN : N = 4) :
      U.value N (fun k => (Fin.cast hN k, m (Fin.cast hN k))) (fun k => x (Fin.cast hN k)) =
        U.value 4 (fun j => (j, m j)) x := by
    subst N
    rfl
  have h := hCast _ hex
  change (U.normalize (1 + ((0 : ℝ) : ℂ))).value _ _ _ = 0 at hR
  simp only [Complex.ofReal_zero, add_zero, JetKernel.normalize, inv_one, one_pow, one_mul] at hR
  exact h.symm.trans hR

private theorem quartic_finSum_lowForm {I : Type*} [Fintype I]
    (K : I → JetKernel chartCellFermi) {κ b s R : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s) (hK : ∀ i, (K i).FiniteAt κ b s)
    (φ : JetLowFamily R 4) (hφ : φ.SummableFirst) :
    (JetKernel.finSum K).lowForm 2 φ = ∑ i, (K i).lowForm 2 φ := by
  have he : JetKernel.finSum K = JetKernel.tsum K := by
    apply JetKernel.ext_value
    funext n a x
    change (∑ i, (K i).value n a x) = ∑' i, (K i).value n a x
    rw [tsum_fintype]
  have hn : (∑' i, (K i).normAt κ b s) < ⊤ := by
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr (fun i _ => hK i)
  rw [he, JetKernel.lowForm_tsum_of_norms K hκ hb hs hn 2 φ hφ, tsum_fintype]

/-- The signed sum of the normalized cell quartic readouts is half of
the normalized printed zero mode of the same contour. The two germs
are identified through their common ordered slow tests. -/
theorem printedPreparedBare_unaryQuartic_collapse (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a z : ℝ), |a| < r → ∀ (e : BareEndpoint), 1 < e.degree →
      let O := printedPreparedTopOutput D a
      2 * (∑ i : PrintedPreparedBareUnarySector e 1,
        (((O.term (.inr (.inl (i.val, e)))).normalize (1 + (z : ℂ))).localReadout
          (infraredScale D 1)).quartic) =
        rescaleEven z 1 *
          topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) 1 id 0 := by
  obtain ⟨r₀, hr₀, hRaw⟩ := printedPreparedBare_sum_lowerSector_printedFast D
  obtain ⟨κ, b, hκ, hb, hseed⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨A, r₁, _, hr₁, hseed⟩ := hseed κ b hκ le_rfl le_rfl
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
  intro a z ha e he O
  let t := infraredScale D 1
  let s := infraredScale D 0
  let K (i : PrintedPreparedBareUnarySector e 1) := O.term (.inr (.inl (i.val, e)))
  let U := JetKernel.finSum K
  let F := topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) 1
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hK (i : PrintedPreparedBareUnarySector e 1) : (K i).FiniteAt κ b t := by
    have h := (hseed a 0 (ha.trans_le (min_le_right _ _)) (by norm_num)).1 (.inr (.inl (i.val,e)))
    have hnorm : (K i).normalize (1 + ((0 : ℝ) : ℂ)) = K i := by
      apply JetKernel.ext_value
      funext n q x
      simp [JetKernel.normalize]
    change (wickJoinedReweight ((K i).normalize (1 + ((0 : ℝ) : ℂ))) κ s).pretrimNorm κ b s < ⊤ at h
    rw [hnorm] at h
    have hKn : wickJoinedNormAt (K i) κ b t ≤ (wickJoinedReweight (K i) κ s).pretrimNorm κ b s := by
      rw [show t = s / 2 from infraredScale_succ D 0]
      exact wickJoinedNormAt_half_le_reweight_pretrim (K i) κ b s hκ.le hs
    exact (wickNormAt_le_joinedNormAt (K i) κ b t hκ.le ht.le).trans_lt (hKn.trans_lt h)
  have hU : U.FiniteAt κ b t := (JetKernel.finSum_normAt_le K κ b t ht.le).trans_lt
    (ENNReal.sum_lt_top.mpr (fun i _ => hK i))
  have hjet (m : Fin 4 → JetMultiIndex) (hm : m ≠ (fun _ => JetMultiIndex.zero)) (x : Fin 4 → Position) :
      U.value 4 (fun i => (i, m i)) x = 0 :=
    Finset.sum_eq_zero fun i _ => topUnary_quartic_value_eq_zero_of_derivative D a e i he m hm x
  have hform (q : Probe 1 4) : U.lowForm 2 (preparedParentCellProbe D q) =
      printedPreparedFibreFactor 4 * ∑ γ : Fin 4 → Fin 4, torusPairing (preparedParentChargeProbe q γ) (F γ) := by
    rw [quartic_finSum_lowForm K hκ.le hb' ht hK _ (preparedParentCellProbe_summableFirst D le_rfl q)]
    exact hRaw a (ha.trans_le (min_le_left _ _)) e 1 he q
  have hChart := preparedParent_quartic_hasConservingGerm D (j := 1) le_rfl U hjet
    (hU.pinned_summable hκ.le hb' ht 2 jetQuarticWord)
  have hNative := preparedParent_charge_hasConservingGerm (j := 1) (n := 3) id F
    (continuous_topPlacementFastSymbol a _ _ 1)
  have hNative' : HasConservingGerm (fun q : Probe 1 4 => U.lowForm 2 (preparedParentCellProbe D q))
      id (fun p => printedPreparedFibreFactor 4 * preparedParentChargeDensity id F (conservingMomenta p)) := by
    obtain ⟨δ, hδ, hcont, hpair⟩ := hNative
    refine ⟨δ, hδ, hcont.const_mul _, fun q hq hqs => ?_⟩
    change U.lowForm 2 (preparedParentCellProbe D q) = _
    have h := hpair q hq hqs
    dsimp only at h
    rw [hform q, h]
    unfold conservingPairing
    simp_rw [Function.comp_apply, mul_assoc, MeasureTheory.integral_const_mul]
    ring
  have hzero := Filter.EventuallyEq.eq_of_nhds (hChart.eventuallyEq hNative')
  simp only [Function.comp_apply, conservingMomenta_zero, preparedParentQuarticDensity_zero U t] at hzero
  have hF₀ : preparedParentChargeDensity id F 0 = F id 0 / 4 :=
    bareTopChargeDensity_quartic_zero a e
  rw [hF₀] at hzero
  have hcollapse : 2 * (U.localReadout t).quartic = F id 0 := by
    rw [printedPreparedFibreFactor_four] at hzero
    linear_combination 96 * hzero
  have hread := jetPropagatorMark_readout_finSum K (fun _ => 1) κ b t t hκ hb' ht hK
  simp only [JetKernel.oneStep_smul_one, one_smul] at hread
  have hread' : (U.localReadout t).quartic = ∑ i, ((K i).localReadout t).quartic := by
    have h := congrArg (fun v => v.2.2) hread
    simpa [U, jetFlowLocalEncode, Prod.snd_sum] using h
  have hnorm (i : PrintedPreparedBareUnarySector e 1) :
      (((K i).normalize (1 + (z : ℂ))).localReadout t).quartic =
        rescaleEven z 1 * ((K i).localReadout t).quartic := by
    change ((K i).normalize (1 + (z : ℂ))).symbol 3 id 0 = _ * (K i).symbol 3 id 0
    rw [JetKernel.symbol_normalize]
    simp [rescaleEven, inv_pow, Complex.ofReal_add]
  change 2 * (∑ i, (((K i).normalize (1 + (z : ℂ))).localReadout t).quartic) = _
  simp_rw [hnorm, ← Finset.mul_sum, ← hread']
  rw [mul_left_comm, hcollapse]

end TiltedIsing.Impl.Reference.GMT17Printed
