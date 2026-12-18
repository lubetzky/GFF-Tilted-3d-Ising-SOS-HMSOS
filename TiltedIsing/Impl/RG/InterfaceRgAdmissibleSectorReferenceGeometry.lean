-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryReferenceGroups
public import TiltedIsing.Impl.Interface.InterfaceHistoryBudget
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorMarkCover
import TiltedIsing.Impl.Interface.InterfaceGroupSixClassRootedAnalysis
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryReferenceBudget
import TiltedIsing.Impl.Interface.InterfaceMarkedGasNumeric

/-! # The high-cost test on the reference-only auxiliary branch -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

/-- For sufficiently large inverse temperature every reference-only term
on an auxiliary matching passes the high-cost test. The raw support counts
each closure tile once whereas the mark mass counts every occurrence
(Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). This applies in particular when the
vertical stage is inactive and the entire gas uses these terms. -/
theorem auxiliaryReferenceConfig_eventually_highCost {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∀ᶠ β : ℝ in atTop, ∀ (s : U.family.Sector) (g : AuxiliaryReferenceMark U s →₀ ℕ),
      ((g.support.biUnion (auxiliaryReferenceMarkFootprint U s)).card : ℝ) ≤
        interfaceHistoryBudget β *
          ∑ m ∈ g.support, (g m : ℝ) * U.family.mass (some s) m.1 := by
  filter_upwards [historyBudget_tendsto_atTop.eventually_ge_atTop (C₀ : ℝ)] with β hβ
  intro s g
  have hb : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β := by
    exact mul_le_mul_of_nonneg_left hβ (by norm_num)
  calc
    _ ≤ ∑ m ∈ g.support, ((auxiliaryReferenceMarkFootprint U s m).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ m ∈ g.support, interfaceHistoryBudget β *
        ((g m : ℝ) * U.family.mass (some s) m.1) := by
      apply Finset.sum_le_sum
      intro m hm
      have hcard : (auxiliaryReferenceMarkFootprint U s m).card ≤ 2 * C₀ * U.family.mass (some s) m.1 :=
        Finset.card_image_le.trans (auxiliaryContactClosurePattern_card_le U s m.1)
      have hgm : (1 : ℝ) ≤ g m := by
        exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
      have hcost : (U.family.mass (some s) m.1 : ℝ) ≤ (g m : ℝ) * U.family.mass (some s) m.1 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hgm (Nat.cast_nonneg _)
      exact (by exact_mod_cast hcard : ((auxiliaryReferenceMarkFootprint U s m).card : ℝ) ≤
          2 * (C₀ : ℝ) * U.family.mass (some s) m.1).trans
        (mul_le_mul hb hcost (Nat.cast_nonneg _) (interfaceHistoryBudget_nonneg β))
    _ = _ := (Finset.mul_sum ..).symm

private theorem auxiliaryReferenceConfigWeight_shift {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (t u : ℝ) (g : AuxiliaryReferenceMark U s →₀ ℕ) :
    auxiliaryReferenceConfigWeight U s t g =
      Real.exp (-(t - u) * ∑ m ∈ g.support, (g m : ℝ) * U.family.mass (some s) m.1) *
        auxiliaryReferenceConfigWeight U s u g := by
  have hmark (m : AuxiliaryReferenceMark U s) :
      auxiliaryReferenceMarkWeight U s t m =
        Real.exp (-(t - u) * U.family.mass (some s) m.1) *
          auxiliaryReferenceMarkWeight U s u m := by
    unfold auxiliaryReferenceMarkWeight contactActivity
    rw [← mul_div_assoc, mul_left_comm, ← Real.exp_add]
    congr 3
    ring
  unfold auxiliaryReferenceConfigWeight Finsupp.prod
  simp_rw [hmark, mul_pow, mul_div_assoc, ← Real.exp_nat_mul]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]
  congr 3
  funext m
  ring

/-- In the reference-only branch each connected auxiliary mark group
is high-cost. Its absolute coefficient therefore has thin decay at its
actual contact footprint size, uniformly in the matching sector
(Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryReferenceGroups_thinEnvelope {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∀ᶠ β : ℝ in atTop, ∀ (s : U.family.Sector)
      (P : Finset (U.family.Plaquette (some s))),
      (∑' g : {g : AuxiliaryReferenceMark U s →₀ ℕ //
          IsGroup (AuxiliaryReferenceMarkOverlap U s) g ∧
            g.support.biUnion (auxiliaryReferenceMarkFootprint U s) = P},
          ENNReal.ofReal |auxiliaryReferenceConfigWeight U s β g.val|) ≤
        ENNReal.ofReal (Real.exp (-(β ^ (2 / 5 : ℝ) / 16) * (P.card : ℝ))) := by
  filter_upwards [auxiliaryReferenceConfig_eventually_highCost U, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (2 * U.threshold),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).eventually_ge_atTop
      (16 * U.normC)] with β hcost hβ htemp hlarge
  intro s P
  let B := interfaceHistoryBudget β
  let u := β / 2
  let δ := U.normC * Real.exp (-U.normc * u)
  let a := ENNReal.ofReal (Real.exp (-(u / B) * (P.card : ℝ)))
  let w (g : AuxiliaryReferenceMark U s →₀ ℕ) :=
    if ∀ m ∈ g.support, auxiliaryReferenceMarkFootprint U s m ⊆ P
    then ENNReal.ofReal |auxiliaryReferenceConfigWeight U s u g| else 0
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hB : 0 < B := interfaceHistoryBudget_pos (by linarith)
  have hshift : β - u = u := by dsimp only [u]; ring
  refine le_trans ?_ (show a * (∑' g, w g) ≤ _ from ?_)
  · rw [← ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum (g := fun g => a * w g.val) ?_).trans
      (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (fun c => a * w c))
    intro g
    have hsupport (m) (hm : m ∈ g.val.support) : auxiliaryReferenceMarkFootprint U s m ⊆ P := by
      intro q hq
      rw [← g.property.2]
      exact Finset.mem_biUnion.mpr ⟨m, hm, hq⟩
    have hc := hcost s g.val
    rw [g.property.2] at hc
    have he := (div_le_iff₀ hB).mpr (hc.trans_eq (mul_comm B _))
    rw [auxiliaryReferenceConfigWeight_shift U s β u, hshift, abs_mul,
      abs_of_pos (Real.exp_pos _), ENNReal.ofReal_mul (Real.exp_nonneg _),
      show w g.val = _ from ite_eq_left hsupport]
    gcongr
    dsimp only [a]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    calc
      _ ≤ -u * ((P.card : ℝ) / B) := mul_le_mul_of_nonpos_left he (neg_nonpos.mpr hu)
      _ = _ := by ring
  · have hb := auxiliaryReferenceConfig_local_abs_le U s u (by dsimp only [u]; linarith) P
    have hm : a * (∑' g, w g) ≤ a * ENNReal.ofReal (Real.exp ((P.card : ℝ) * δ)) := by
      gcongr
    refine hm.trans ?_
    have hupper : B ≤ 4 * Real.sqrt β := by
      change 2 * Sos.historyBudget β ≤ _
      linarith [historyBudget_le_two_sqrt hβ]
    let d := β ^ (-(1 / 10 : ℝ))
    have hpay := interface_thin_exponent_ge β B 0 (by linarith) hB hupper (Real.sqrt_nonneg β)
    rw [max_eq_left hB.le] at hpay
    change β ^ (2 / 5 : ℝ) / 8 ≤ u * d / B at hpay
    have hd : d ≤ 1 := by
      have h := Real.rpow_le_rpow_of_nonpos (show 0 < 1 by norm_num) hβ
        (show -(1 / 10 : ℝ) ≤ 0 by norm_num)
      simpa only [d, Real.one_rpow] using h
    have hpay' := hpay.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hu) hB.le)
    rw [mul_one] at hpay'
    have hδ : δ ≤ U.normC := by
      dsimp only [δ]
      have he := Real.exp_le_one_iff.mpr (show -U.normc * u ≤ 0 by
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr U.normc_pos.le) hu)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left he U.normC_pos.le
    unfold a
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    calc
      _ = (-(u / B) + δ) * (P.card : ℝ) := by dsimp only [δ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

end
end TiltedIsing.Impl.RG
