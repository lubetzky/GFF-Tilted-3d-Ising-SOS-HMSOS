-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryEnlargedPolynomial
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryBudget
import TiltedIsing.Impl.Interface.InterfaceGroupSixClassRootedBudget

/-! # The minimum size of the revised low-cost patterns -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter Topology TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal
noncomputable section

/-- A nonempty normalized block has integral excess at least one. The
lift-first budget forces this gap because the same window admits the
distinct, zero-excess empty history. -/
theorem auxiliaryLiftFirstNormalizedBlock_one_le_excess
    {S : InterfaceMatchingSector} (hS : AuxiliarySectorVerticalActive S)
    (B : AuxiliaryLiftFirstNormalizedBlock S) :
    1 ≤ B.val.history.excess := by
  let X := B.val
  let W := auxiliaryLiftFirstExpandedFaces X
  let Z := auxiliaryEmptyHistory S hS
  have hz : auxiliaryLiftFirstExpandedFaces Z = ∅ := by
    rw [← auxiliaryLiftFirstNormalizedBlocks_window hS Z, auxiliaryLiftFirstNormalizedBlocks_empty hS]
    exact Finset.biUnion_empty
  have hne : X ≠ Z := by
    intro h
    have eq := auxiliaryLiftFirstNormalizedBlocks_singleton hS B
    rw [show B.val = Z from h, auxiliaryLiftFirstNormalizedBlocks_empty hS] at eq
    exact Finset.notMem_empty B (eq.symm ▸ Finset.mem_singleton_self B)
  have hx : X.history.LiftFirstExpandedFootprintsIn (W : Set _) :=
    (auxiliaryLiftFirstExpandedFootprintsIn_iff X _).mpr (Set.Subset.rfl)
  have he : Z.history.LiftFirstExpandedFootprintsIn (W : Set _) := by
    apply (auxiliaryLiftFirstExpandedFootprintsIn_iff Z _).mpr
    rw [hz, Finset.coe_empty]
    exact Set.empty_subset _
  have hp : 0 < X.history.excess := by
    by_contra! hcost
    obtain ⟨C, c, t₀, _, hc, bound⟩ := interfaceLiftFirstAuxiliaryBudget
    have limit : Tendsto (fun t : ℝ => C * Real.exp (-c * t) * (W.card : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using ((tendsto_exp_neg_mul' hc).const_mul C).mul_const (W.card : ℝ)
    obtain ⟨t, ht, hsmall⟩ := ((eventually_ge_atTop (max 0 t₀)).and
      (limit.eventually_lt_const (Real.log_pos (by norm_num : (1 : ℝ) < 2)))).exists
    have h0 : 0 ≤ t := (le_max_left _ _).trans ht
    have hW : (W : Set _) ⊆ cylOrientedFace (auxiliaryPeriodMap S) ''
        orientedReferenceFaces (auxiliaryReference S) := by
      intro q hq
      obtain ⟨B, _, hB⟩ := Finset.mem_biUnion.mp hq
      rw [← Finset.mem_coe, auxiliaryLiftFirstExpandedFootprint, Set.Finite.coe_toFinset] at hB
      obtain ⟨p, hp, rfl⟩ := hB
      exact ⟨p, hp.1, rfl⟩
    have hmax := bound t ((le_max_right _ _).trans ht) S W hW
    unfold auxiliaryLiftFirstHistorySum at hmax
    rw [ite_eq_left hS] at hmax
    let A := {Y : AuxiliaryInterfaceHistory S // Y.history.LiftFirstExpandedFootprintsIn (W : Set _)}
    let w (Y : A) := ENNReal.ofReal (Real.exp (-t * Y.val.history.excess))
    let x : A := ⟨X, hx⟩
    let z : A := ⟨Z, he⟩
    have hxz : x ≠ z := fun eq => hne (congrArg Subtype.val eq)
    have hsum := (ENNReal.sum_le_tsum (f := w) {x, z}).trans hmax
    rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using hxz),
      Finset.sum_singleton] at hsum
    have hzero : w z = 1 := by
      simp only [w, z, Z, auxiliaryEmptyHistory_excess, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
    have hlarge : 1 ≤ w x :=
      ENNReal.one_le_ofReal.mpr (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr h0) hcost))
    have htwo : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (C * Real.exp (-c * t) * W.card)) := by
      simpa only [one_add_one_eq_two] using (add_le_add hlarge hzero.ge).trans hsum
    have hlt : Real.exp (C * Real.exp (-c * t) * W.card) < 2 := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_lt_exp.mpr hsmall
    have hd : ENNReal.ofReal (Real.exp (C * Real.exp (-c * t) * W.card)) < 2 := by
      simpa using ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2) |>.mpr hlt
    exact (not_lt_of_ge htwo) hd
  change 1 ≤ X.history.excess
  unfold CylCompleteHistory.excess at hp ⊢
  have hZ : (cylEnergy (auxiliaryPeriodMap S) X.history.interface : ℤ) -
      (cylEnergy (auxiliaryPeriodMap S) (auxiliaryReference S) : ℤ) > 0 := by
    exact_mod_cast hp
  have h1 : 1 ≤ (cylEnergy (auxiliaryPeriodMap S) X.history.interface : ℤ) -
      (cylEnergy (auxiliaryPeriodMap S) (auxiliaryReference S) : ℤ) := by omega
  exact_mod_cast h1

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

private theorem auxiliaryLiftFirstGasObjectCost_one_le
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (t : ℝ) (o : (auxiliaryLiftFirstNormalizedGasData U s t).Obj) :
    1 ≤ auxiliaryLiftFirstGasObjectCost U s o := by
  rcases o with B | ⟨m | x, _⟩
  · exact auxiliaryLiftFirstNormalizedBlock_one_le_excess hS B
  · change (1 : ℝ) ≤ (U.family.mass (some s) m.1 : ℝ)
    exact_mod_cast U.family.mass_pos (some s) m.1
  · change (1 : ℝ) ≤ (U.family.mass (some s) x : ℝ)
    exact_mod_cast U.family.mass_pos (some s) x

/-- Every genuine raw group pays at least one unit of excess or mark mass. -/
theorem auxiliaryLiftFirstGasGroup_cost_one_le
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (t : ℝ)
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (hg : IsGroup (auxiliaryLiftFirstNormalizedGasData U s t).ov g) :
    1 ≤ auxiliaryLiftFirstGasCost U s g := by
  obtain ⟨o, ho⟩ := Finsupp.support_nonempty_iff.mpr hg.1
  have hmult : (1 : ℝ) ≤ (g o : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ho)
  have hobj := auxiliaryLiftFirstGasObjectCost_one_le U s hS t
  have hone : (1 : ℝ) ≤ (g o : ℝ) * auxiliaryLiftFirstGasObjectCost U s o := by
    simpa only [one_mul] using mul_le_mul hmult (hobj o) (by norm_num : (0 : ℝ) ≤ 1)
      (Nat.cast_nonneg _)
  exact hone.trans (Finset.single_le_sum
    (fun j _ => mul_nonneg (Nat.cast_nonneg _) ((by norm_num : (0 : ℝ) ≤ 1).trans (hobj j))) ho)

-- Statement (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- At a positive temperature the exact low-cost inequality implies that
-- the enlarged window exceeds the doubled interface witness budget.
theorem auxiliaryLiftFirstEnlargedWindow_size_of_lowCost
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (t β : ℝ) (hβ : 0 < β) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (hg : IsGroup (auxiliaryLiftFirstNormalizedGasData U s t).ov g)
    (hlow : interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s g <
      ((auxiliaryLiftFirstNormalizedGasData U s t).pattern g).card) :
    interfaceHistoryBudget β < (auxiliaryLiftFirstEnlargedWindow U s t β L hL R hR g).card := by
  have hmin : interfaceHistoryBudget β ≤ interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s g := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (auxiliaryLiftFirstGasGroup_cost_one_le U s hS t g hg) (interfaceHistoryBudget_pos hβ).le
  have hsub := (auxiliaryLiftFirstGas_exists_enlargedWindow U s t β g L hL R hR).choose_spec.1
  exact (hmin.trans_lt hlow).trans_le (by exact_mod_cast Finset.card_le_card hsub)

end
end TiltedIsing.Impl.RG
