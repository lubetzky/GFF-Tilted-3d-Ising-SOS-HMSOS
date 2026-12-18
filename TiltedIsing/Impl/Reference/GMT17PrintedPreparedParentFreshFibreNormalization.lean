-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCommonTest
public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticVertex
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCommonTest
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarrySymbol
import Mathlib.Tactic

/-! # Packet normalization of the uncontracted printed quartic -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG
open scoped BigOperators

private theorem freshPacket_zero_value (D : InfraredShellData) (j : ℕ)
    (α : Fin 4) (m : JetMultiIndex) (x : Position) :
    (((preparedParentCellPacket D (j := j) ⟨0, contDiff_const, by simp⟩ α).jet m).value
      (jetShellSite x)) = 0 := by
  unfold preparedParentCellPacket
  rw [JetLowFunction.ofSmoothDensity_jet_value]
  · simp [preparedParentCellDensity, shellInverseFourierInterpolation]
  · simp [preparedParentCellDensity]

private theorem freshQuartic_value_zero_of_jet (D : InfraredShellData) (l : ℕ)
    (w : ℂ) (a : Fin 4 → JetLeg) (x : Fin 4 → Position)
    (hm : ∃ i, (a i).2 ≠ JetMultiIndex.zero) :
    (preparedParentPrintedQuarticKernel D l w).value 4 a x = 0 := by
  have hn : ∀ π : Equiv.Perm (Fin 4), a ∘ π ≠ jetQuarticWord := by
    rintro π h
    obtain ⟨i, hi⟩ := hm
    exact hi (by simpa [jetQuarticWord] using congrArg Prod.snd (congrFun h (π.symm i)))
  have hδ : jetWordDelta jetQuarticWord a = 0 := by
    by_contra h
    obtain ⟨π, hπ⟩ := jetWordDelta_nonzero _ _ h
    exact hn π hπ
  have hc : (preparedParentCarryKernel (chartCellSamplingRadius D l) w).value 4 a x = 0 := by
    change jetAntisymmetrize
      (jetRestoreRelative chartCellFermi (preparedParentCarryRelative (chartCellSamplingRadius D l) w)) 4 a x = 0
    unfold jetAntisymmetrize
    simp [jetRestoreRelative, preparedParentCarryRelative, hn]
  change (jetLocalQuartic chartCellFermi (w / 2)).value 4 a x + _ = 0
  rw [hc, add_zero, jetLocalQuartic, JetKernel.onsite_value]
  simp [hδ]

private theorem freshQuartic_value_zero_of_black_ne (D : InfraredShellData) (l : ℕ)
    (w : ℂ) (x : Fin 4 → Position) (hx : x 2 ≠ x 0) :
    (preparedParentPrintedQuarticKernel D l w).value 4 jetQuarticWord x = 0 := by
  let y : RGAnchoredPositionTuple 3 := ⟨fun i => x i - x 0, sub_self _⟩
  let K := preparedParentCarryKernel (chartCellSamplingRadius D l) w
  have he : (fun i => y.val i + x 0) = x := by funext i; exact sub_add_cancel _ _
  have hv := K.translate 4 jetQuarticWord y.val (x 0)
  rw [he, jetQuarticWord_momentum] at hv
  simp [renormalizedLatticeCharacter, sourceMomentumDot] at hv
  have hy : y.val 2 ≠ 0 := sub_ne_zero.mpr hx
  have hz : K.value 4 jetQuarticWord y.val = 0 := by
    unfold K
    exact (carryPosValue _ _ (fun _ => JetMultiIndex.zero) y).trans (by simp [hy])
  change (jetLocalQuartic chartCellFermi (w / 2)).value 4 jetQuarticWord x + K.value 4 jetQuarticWord x = 0
  rw [hv, hz, add_zero, jetLocalQuartic, JetKernel.onsite_value]
  simp [show ¬ (∀ i j, x i = x j) from fun h => hx (h 2 0)]

/-- The quartic carry tested by the actual one-charge-per-slot packets
retains the exterior factorial in `JetKernel.lowForm`. -/
theorem printedPreparedFresh_lowForm_eq_evenAnchors (D : InfraredShellData)
    {l m : ℕ} (hl : 1 ≤ l) (hm : 1 ≤ m) (hml : chartCellSamplingRadius D m ≤ chartCellSamplingRadius D l)
    (w : ℂ) (q : Probe m 4) (hq : q.color = id) :
    let K := preparedParentPrintedQuarticKernel D l w
    K.lowForm 2 (preparedParentCellProbe D q) =
      (24 : ℂ)⁻¹ * (w / 2 * ∑' t : Position,
        ∏ i, packetAt (q.packet i) (chartCellDisplacement t - chartCellSite i 0)) := by
  classical
  intro K
  let φ := preparedParentCellProbe D q
  let f (x : Fin 4 → Position) := K.value 4 jetQuarticWord x *
    ∏ i, φ.jetValue i (jetQuarticWord i) (x i)
  have hlabel (a : Fin 4 → JetLeg) (ha : a ≠ jetQuarticWord) (x : Fin 4 → Position) :
      K.value 4 a x * (∏ i, φ.jetValue i (a i) (x i)) = 0 := by
    by_cases hc : ∀ i, (a i).1 = i
    · have hj : ∃ i, (a i).2 ≠ JetMultiIndex.zero := by
        by_contra! hj
        exact ha (funext fun i => Prod.ext (hc i) (hj i))
      rw [freshQuartic_value_zero_of_jet D l w a x hj, zero_mul]
    · obtain ⟨i, hi⟩ := not_forall.mp hc
      have hh : φ.jetValue i (a i) (x i) = 0 := by
        change (((preparedParentCellPacket D
          (if q.color i = (a i).1 then q.packet i else _) _).jet _).value (jetShellSite _)) = 0
        rw [hq, id_eq, ite_eq_right (Ne.symm hi)]
        exact freshPacket_zero_value D m _ _ _
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hh, mul_zero]
  change (Nat.factorial 4 : ℂ)⁻¹ * (∑ a : Fin 4 → JetLeg,
    ∑' x, K.value 4 a x * ∏ i, φ.jetValue i (a i) (x i)) = _
  rw [Finset.sum_eq_single jetQuarticWord _ (fun h => False.elim (h (Finset.mem_univ _)))]
  swap
  · intro a _ ha
    simp only [hlabel a ha, tsum_zero]
  change (24 : ℂ)⁻¹ * (∑' x, f x) = _
  let e (u : Position × (Position × Position)) : Fin 4 → Position :=
    fun i => (preparedParentCarryTuple u.2).val i + u.1
  have he : Function.Injective e := by
    rintro ⟨t, x, y⟩ ⟨t', x', y'⟩ h
    have ht : t = t' := by simpa [e, preparedParentCarryTuple] using congrFun h 0
    subst t'
    have hx : x = x' := by simpa [e, preparedParentCarryTuple] using congrFun h 1
    have hy : y = y' := by simpa [e, preparedParentCarryTuple] using congrFun h 3
    simp [hx, hy]
  have hr : Function.support f ⊆ Set.range e := by
    intro x hx
    have hh : x 2 = x 0 := by
      by_contra hn
      exact hx (by simp [f, K, freshQuartic_value_zero_of_black_ne D l w x hn])
    refine ⟨(x 0, x 0 - x 1, x 0 - x 3), funext fun i => ?_⟩
    fin_cases i <;> simp [e, preparedParentCarryTuple, hh, sub_eq_add_neg, add_comm]
  rw [← he.tsum_eq hr]
  obtain ⟨C, κ, _, hκ, hmass⟩ := preparedParentPrintedQuarticKernel_normAt_le
  let s := infraredScale D l
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hK : K.FiniteAt κ 1 s :=
    (hmass D l hl κ 1 le_rfl w).trans_lt ENNReal.ofReal_lt_top
  have hF₀ := (hK.lowForm_sector_summable hκ.le zero_lt_one hs 2 φ
    (preparedParentCellProbe_summableFirst D hm q) jetQuarticWord).of_norm.comp_injective he
  have hF : Summable (fun u => f (e u)) := hF₀
  rw [hF.tsum_prod' (fun t => hF.prod_factor t)]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro t
  let B (i : Fin 4) := preparedParentCellPacket D (q.packet i) i
  have hb (i : Fin 4) (x : Position) :
      φ.jetValue i (jetQuarticWord i) x = (B i).value (jetShellSite x) := by
    change (((preparedParentCellPacket D (if q.color i = i then q.packet i else _) i).jet
      JetMultiIndex.zero).value (jetShellSite x)) = _
    simp [hq, B, JetLowFunction.jet_zero]
  have hf (xy : Position × Position) :
      f (e (t, xy)) = (B 0).value (jetShellSite t) * (B 2).value (jetShellSite t) *
        (K.value 4 jetQuarticWord (preparedParentCarryTuple xy).val *
          ((B 1).value (jetShellSite (t - xy.1)) * (B 3).value (jetShellSite (t - xy.2)))) := by
    unfold f
    simp only [hb, Fin.prod_univ_four]
    have hv := K.translate 4 jetQuarticWord (preparedParentCarryTuple xy).val t
    rw [jetQuarticWord_momentum] at hv
    simp [renormalizedLatticeCharacter, sourceMomentumDot] at hv
    change K.value 4 jetQuarticWord (e (t, xy)) = _ at hv
    rw [hv]
    have h0 : e (t, xy) 0 = t := by change 0 + t = t; simp
    have h1 : e (t, xy) 1 = t - xy.1 := by change -xy.1 + t = t - xy.1; abel
    have h2 : e (t, xy) 2 = t := by change 0 + t = t; simp
    have h3 : e (t, xy) 3 = t - xy.2 := by change -xy.2 + t = t - xy.2; abel
    rw [h0, h1, h2, h3]
    ring
  simp_rw [hf, tsum_mul_left]
  rw [(preparedParentPrintedQuarticKernel_hasSum_whitePair D l hml w t (B 1) (B 3)).tsum_eq]
  have hB (i : Fin 4) :
      (B i).value (jetShellSite t + if i.val % 2 = 0 then 0 else preparedParentCarryWhiteOffset) =
        packetAt (q.packet i) (chartCellDisplacement t - chartCellSite i 0) := by
    let γ := chartFirstMajorana (infraredLabelFlavor i)
    have hc : chartMajoranaInverseEntry γ i = 1 / 2 := by
      fin_cases i <;> norm_num [γ, chartFirstMajorana, infraredLabelFlavor,
        chartMajoranaInverseEntry, chartMajoranaEntry]
    let x := chartCellDisplacement t - chartCellSite i 0
    have hx : (⟨((x.1 : ℝ) + x.2) / 2, ((x.1 : ℝ) - x.2) / 2⟩ : ℂ) =
        jetShellSite t + if i.val % 2 = 0 then 0 else preparedParentCarryWhiteOffset := by
      fin_cases i <;> apply Complex.ext <;>
        norm_num [x, chartCellDisplacement, chartCellSite, jetShellSite,
          preparedParentCarryWhiteOffset] <;> ring
    have he := preparedParentChargePacket_at_real_cell D hm (q.packet i) γ i
      (chartCellDisplacement t)
    dsimp only at he
    rw [preparedParentChargePacket_at, hc] at he
    change (1 / 2 : ℂ) * packetAt (q.packet i) x =
      (1 / 2 : ℂ) * (B i).value ⟨((x.1 : ℝ) + x.2) / 2, ((x.1 : ℝ) - x.2) / 2⟩ at he
    rw [hx] at he
    exact (mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) he).symm
  have h0 := hB 0
  have h1 := hB 1
  have h2 := hB 2
  have h3 := hB 3
  norm_num at h0 h1 h2 h3
  rw [Fin.prod_univ_four]
  rw [h0, h1, h2, h3]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
