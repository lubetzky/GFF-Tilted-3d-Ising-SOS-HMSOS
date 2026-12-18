-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryCost
public import TiltedIsing.Impl.Interface.InterfaceHistoryBudget
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPatternFaces
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPatternTransport
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryAllSectors
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryIsolatedMarks
import TiltedIsing.Impl.Interface.InterfaceMarkedGasNumeric
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryBudget
import TiltedIsing.Impl.Lozenge.GeometryMixedThinNumerics

/-! # Absolute budgets on the actual auxiliary group footprints -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Tetris Filter
open scoped Classical ENNReal Topology
noncomputable section

private theorem auxiliaryWindow_exists_for_contactPattern {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (s : U.family.Sector)
    (Q : Finset (U.family.Plaquette (some s)))
    (hQ : Q ⊆ interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))) :
    ∃ W : Finset (CylOrientedFace (auxiliaryPeriodMap (U.sectorEquiv s))),
      (W : Set _) ⊆ cylOrientedFace (auxiliaryPeriodMap (U.sectorEquiv s)) ''
        orientedReferenceFaces (auxiliaryReference (U.sectorEquiv s)) ∧
      Q ⊆ auxiliaryWindowContactFaces U s W ∧ W.card = Q.card := by
  let S := U.sectorEquiv s
  let e := U.auxiliaryPlaquetteEquiv s
  let f (q : U.family.Plaquette (some s)) : CylOrientedFace (auxiliaryPeriodMap S) :=
    ((auxiliaryBondOrbitEquiv S).symm (e q), true)
  have hfi : Function.Injective f := fun _ _ h =>
    e.injective ((auxiliaryBondOrbitEquiv S).symm.injective (congrArg Prod.fst h))
  refine ⟨Q.image f, ?_, ?_, Finset.card_image_of_injective _ hfi⟩
  · intro y hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hmem := (auxiliaryContactFace_equiv_mem U s _ (auxiliaryReference_plaquettes_finite S) q).mp (hQ hq)
    obtain ⟨b, hb, hbe⟩ := hmem
    let p : OrientedReferenceFace := (b, auxiliaryReference S b.1)
    have hp : p ∈ orientedReferenceFaces (auxiliaryReference S) := ⟨hb, rfl⟩
    have ht := (orientedReferenceFace_positive_of_monotone (auxiliaryReference S)
      (auxiliaryReference_isMonotone S) p hp).1
    refine ⟨p, hp, Prod.ext ?_ ht⟩
    apply (auxiliaryBondOrbitEquiv S).injective
    change interfaceCylinderPlaquetteProjection S b =
      auxiliaryBondOrbitEquiv S ((auxiliaryBondOrbitEquiv S).symm (e q))
    rw [Equiv.apply_symm_apply]
    exact hbe
  · intro q hq
    unfold auxiliaryWindowContactFaces
    refine Finset.mem_image.mpr ⟨f q, Finset.mem_image_of_mem _ hq, ?_⟩
    change e.symm (auxiliaryBondOrbitEquiv S ((auxiliaryBondOrbitEquiv S).symm (e q))) = q
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- The half-temperature extraction bound on the actual raw group footprint,
with the finite-window premise and its exact cardinality supplied by that footprint
(eq. (4.15) [`eq:interface-perturbed-all-sector-absolute-budget`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). The cost cutoff can be chosen independently
of the geometric split. -/
theorem auxiliaryGasCostCutEnvelope_halfBudget_pattern {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ β ≥ β₀, ∀ (s : U.family.Sector)
      (_hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
      (g : (auxiliaryNormalizedGasData U s β).Config) (h : ℝ),
      let Q := (auxiliaryNormalizedGasData U s β).pattern g
      let u := β / 2
      let δ := U.normC * Real.exp (-U.normc * u)
      auxiliaryGasCostCutEnvelope U s β h Q ≤
        ENNReal.ofReal (Real.exp (-u * h + (3 * δ + C * Real.exp (-c * (u - δ))) * (Q.card : ℝ))) := by
  obtain ⟨C, c, β₀, hC, hc, hbound⟩ := auxiliaryGasCostCutEnvelope_halfBudget U
  refine ⟨C, c, β₀, hC, hc, ?_⟩
  intro β hβ s hS g h
  let Q := (auxiliaryNormalizedGasData U s β).pattern g
  obtain ⟨W, hW, hQ, hcard⟩ := auxiliaryWindow_exists_for_contactPattern U s Q
    (auxiliaryNormalizedGas_pattern_subset U s β g)
  simpa only [hcard] using hbound β hβ s hS W hW Q h hQ

/-- In the raw auxiliary coefficient, terms whose actual cost exceeds
the source cutoff already satisfy the thin exponential bound at the interface
budget. The regrouped thin coefficient uses this cutoff after the high-cost
base groups of its enlarged pattern are counted (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryGasCostCutEnvelope_thinRate_pattern {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∀ᶠ β : ℝ in atTop, ∀ (s : U.family.Sector)
      (_hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
      (g : (auxiliaryNormalizedGasData U s β).Config),
      let Q := (auxiliaryNormalizedGasData U s β).pattern g
      auxiliaryGasCostCutEnvelope U s β
        (β ^ (-(1 / 10 : ℝ)) * (Q.card : ℝ) / interfaceHistoryBudget β) Q ≤
        ENNReal.ofReal (Real.exp (-(β ^ (2 / 5 : ℝ) / 16) * (Q.card : ℝ))) := by
  obtain ⟨C, c, β₀, hC, hc, hbound⟩ := auxiliaryGasCostCutEnvelope_halfBudget_pattern U
  filter_upwards [eventually_ge_atTop β₀, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (2 * U.normC),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).eventually_ge_atTop
      (16 * (3 * U.normC + C))] with β hβ hβ₁ hu hlarge
  intro s hS g
  let Q := (auxiliaryNormalizedGasData U s β).pattern g
  let u := β / 2
  let δ := U.normC * Real.exp (-U.normc * u)
  let B := interfaceHistoryBudget β
  let d := β ^ (-(1 / 10 : ℝ))
  have hβpos : 0 < β := zero_lt_one.trans_le hβ₁
  have hB : 0 < B := interfaceHistoryBudget_pos hβpos
  have hBupper : B ≤ 4 * Real.sqrt β := by
    change 2 * Sos.historyBudget β ≤ 4 * Real.sqrt β
    linarith [historyBudget_le_two_sqrt hβ₁]
  have hpay := interface_thin_exponent_ge β B 0 hβpos hB hBupper (Real.sqrt_nonneg β)
  rw [max_eq_left hB.le] at hpay
  have hδ : δ ≤ U.normC := by
    have hexp : Real.exp (-U.normc * u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr U.normc_pos.le)
        (by dsimp [u]; positivity))
    exact (mul_le_mul_of_nonneg_left hexp U.normC_pos.le).trans_eq (mul_one _)
  have hrem : 0 ≤ u - δ := by
    dsimp [u]
    linarith
  have hrate : Real.exp (-c * (u - δ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hrem)
  have hamp : 3 * δ + C * Real.exp (-c * (u - δ)) ≤ β ^ (2 / 5 : ℝ) / 16 := by
    linarith [mul_le_mul_of_nonneg_left hrate hC.le]
  have hexp : -(u * d / B) + (3 * δ + C * Real.exp (-c * (u - δ))) ≤
      -(β ^ (2 / 5 : ℝ) / 16) := by
    change β ^ (2 / 5 : ℝ) / 8 ≤ u * d / B at hpay
    linarith
  refine (hbound β hβ s hS g (d * (Q.card : ℝ) / B)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  change -u * (d * (Q.card : ℝ) / B) +
      (3 * δ + C * Real.exp (-c * (u - δ))) * (Q.card : ℝ) ≤ _
  calc
    _ = (-(u * d / B) + (3 * δ + C * Real.exp (-c * (u - δ)))) * (Q.card : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg _)

/-- An exact contact window bounds the sum of all contained normalized
auxiliary configurations by an exponential with a rate tending to zero
(eq. (4.15) [`eq:interface-perturbed-all-sector-absolute-budget`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryGasWindowAbsSum_vanishingRate {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (s : U.family.Sector)
        (_hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
        (Q : Finset (U.family.Plaquette (some s))),
        Q ⊆ interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s)) →
        let G := auxiliaryNormalizedGasData U s β
        (∑' g : G.Config, if G.pattern g ⊆ Q then G.absWeight g else 0) ≤
          ENNReal.ofReal (Real.exp (η β * (Q.card : ℝ))) := by
  obtain ⟨C, c, β₀, _, hc, hbound⟩ := interfaceAuxiliaryMarkedAllSectors_absBudget U
  let δ := fun β : ℝ => U.normC * Real.exp (-U.normc * β)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ, Function.comp_def, neg_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop U.normc_pos)).const_mul U.normC
  have harg : Tendsto (fun β : ℝ => β - δ β) atTop atTop := by
    have hbase : Tendsto (fun β : ℝ => β - 1) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
    refine tendsto_atTop_mono' _ ?_ hbase
    filter_upwards [hδ.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with β hβ
    linarith
  have hrate : Tendsto (fun β : ℝ => C * Real.exp (-c * (β - δ β))) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (harg.const_mul_atTop hc)).const_mul C
  refine ⟨fun β => 3 * δ β + C * Real.exp (-c * (β - δ β)), ?_, ?_⟩
  · simpa using (hδ.const_mul (3 : ℝ)).add hrate
  · filter_upwards [eventually_ge_atTop β₀] with β hβ
    intro s hS Q hQ G
    obtain ⟨W, hW, hsub, hcard⟩ := auxiliaryWindow_exists_for_contactPattern U s Q hQ
    calc
      (∑' g : G.Config, if G.pattern g ⊆ Q then G.absWeight g else 0) ≤
          ∑' g : G.Config, if G.pattern g ⊆ auxiliaryWindowContactFaces U s W then G.absWeight g else 0 := by
        apply ENNReal.tsum_le_tsum
        intro g
        split
        · rename_i h
          rw [ite_eq_left (h.trans hsub)]
        · exact bot_le
      _ = interfaceAuxiliaryMarkedWindowAbsSum U s β W :=
        auxiliaryGasWindowAbsSum_eq U s β hS W hW
      _ ≤ _ := by simpa only [hcard] using hbound β hβ s W hW

/-- The absolute envelope on an actual raw auxiliary footprint has the
`exp(η |Q|)` bound with a rate tending to zero, before imposing the fat
geometry test of Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]. -/
theorem auxiliaryGasEnvelope_vanishingRate_pattern {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (s : U.family.Sector)
        (_hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
        (g : (auxiliaryNormalizedGasData U s β).Config),
        let Q := (auxiliaryNormalizedGasData U s β).pattern g
        (auxiliaryNormalizedGasData U s β).envelope Q ≤
          ENNReal.ofReal (Real.exp (η β * (Q.card : ℝ))) := by
  obtain ⟨η, hη, hb⟩ := auxiliaryGasWindowAbsSum_vanishingRate U
  refine ⟨η, hη, ?_⟩
  filter_upwards [hb] with β hb
  intro s hS g Q
  let G := auxiliaryNormalizedGasData U s β
  refine le_trans ?_ (hb s hS Q (auxiliaryNormalizedGas_pattern_subset U s β g))
  let w (c : G.Config) := if G.pattern c ⊆ Q then G.absWeight c else 0
  have he : (∑' c : G.GroupsAt Q, G.absWeight c.val) = ∑' c : G.GroupsAt Q, w c.val := by
    apply tsum_congr
    intro c
    exact (ite_eq_left (c.2.2.le) : w c.val = G.absWeight c.val).symm
  change (∑' c : G.GroupsAt Q, G.absWeight c.val) ≤ ∑' c : G.Config, w c
  rw [he]
  exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective w

/-- The excess of an actual active auxiliary history is nonnegative. A
negative excess would violate the uniform positive history budget in its
own finite expanded window as the inverse temperature grows. -/
theorem auxiliaryHistory_excess_nonneg {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (X : AuxiliaryInterfaceHistory (U.sectorEquiv s)) :
    0 ≤ X.history.excess := by
  by_contra! hx
  obtain ⟨C, c, t₀, hC, hc, hb⟩ := interfacePerturbedAuxiliaryBudget
  let W := auxiliaryHistoryExpandedFaces X
  let t := max 0 (max t₀ ((C * (W.card : ℝ) + 1) / (-X.history.excess)))
  have ht : t₀ ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have ht₀ : 0 ≤ t := le_max_left _ _
  have hW := auxiliaryHistoryExpandedFaces_subset_reference U s X
  have hX := (auxiliaryHistoryExpandedFaces_subset_iff U s X W).mp (Finset.Subset.refl W)
  have hw := hb t ht (U.sectorEquiv s) W hW
  have ha : 0 < lozengeCount (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁
      (U.sectorEquiv s).Θ₂ (U.sectorEquiv s).matching 2 := hS
  rw [auxiliaryHistorySum, if_pos ha] at hw
  have hmono := (ENNReal.le_tsum
    (f := fun Y : {Y : AuxiliaryInterfaceHistory (U.sectorEquiv s) //
      Y.history.ExpandedFootprintsIn (W : Set _)} =>
      ENNReal.ofReal (Real.exp (-t * Y.1.history.excess))) ⟨X, hX⟩).trans hw
  have hupper := Real.exp_le_exp.mp ((ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp hmono)
  have hr : Real.exp (-c * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) ht₀)
  have happ : C * Real.exp (-c * t) * (W.card : ℝ) ≤ C * (W.card : ℝ) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hC.le) (Nat.cast_nonneg W.card)
  have hchoose : (C * (W.card : ℝ) + 1) / (-X.history.excess) ≤ t :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hlower := (div_le_iff₀ (neg_pos.mpr hx)).mp hchoose
  linarith only [hupper, happ, hlower]

/-- The total labelled cost, with multiplicities, is nonnegative in every
active auxiliary gas. -/
theorem auxiliaryGasCost_nonneg {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (g : (auxiliaryNormalizedGasData U s 0).Config) : 0 ≤ auxiliaryGasCost U s g := by
  unfold auxiliaryGasCost
  apply Finset.sum_nonneg
  intro o _
  apply mul_nonneg (Nat.cast_nonneg _)
  rcases o with B | ⟨m, a⟩
  · exact auxiliaryHistory_excess_nonneg U s hS B.1
  · rcases m with m | x <;> exact Nat.cast_nonneg _

/-- The total size of the high-cost base groups is charged to the cost of
their full actual gas configuration at the interface budget (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
`familyConfig` retains every label with its multiplicity, including marks. -/
theorem auxiliaryGasFamily_highCostMass_le {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (β : ℝ) (F : Finset (auxiliaryNormalizedGasData U s β).Config) :
    let B := interfaceHistoryBudget β
    let q (g : (auxiliaryNormalizedGasData U s β).Config) :=
      (((auxiliaryNormalizedGasData U s β).pattern g).card : ℝ)
    (∑ g ∈ F.filter (fun g => q g ≤ B * auxiliaryGasCost U s g), q g) ≤
      B * auxiliaryGasCost U s (familyConfig F) := by
  intro B q
  let H := F.filter (fun g => q g ≤ B * auxiliaryGasCost U s g)
  have hcost : (∑ g ∈ F, auxiliaryGasCost U s g) = auxiliaryGasCost U s (familyConfig F) := by
    change (∑ g ∈ F, g.sum (fun o l => (l : ℝ) * auxiliaryGasObjectCost U s o)) =
      (∑ g ∈ F, g).sum (fun o l => (l : ℝ) * auxiliaryGasObjectCost U s o)
    apply Finsupp.sum_finsetSum_index
    · intro o
      simp
    · intro o a b
      rw [Nat.cast_add, add_mul]
  calc
    (∑ g ∈ H, q g) ≤ ∑ g ∈ H, B * auxiliaryGasCost U s g :=
      Finset.sum_le_sum fun g hg => (Finset.mem_filter.mp hg).2
    _ ≤ ∑ g ∈ F, B * auxiliaryGasCost U s g :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun g _ _ =>
        mul_nonneg (interfaceHistoryBudget_nonneg β) (auxiliaryGasCost_nonneg U s hS g)
    _ = _ := by rw [← Finset.mul_sum, hcost]

/-- The absolute sum over actual, separated families whose raw support is
inside `P` and whose high-cost base groups occupy at least `dβ |P|`.
This includes every thin labelled term whose enlarged footprint is `P`
(Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
def auxiliaryGasFamilyThinWindowEnvelope {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (s : U.family.Sector) (β : ℝ) (P : Finset (U.family.Plaquette (some s))) : ℝ≥0∞ :=
  let G := auxiliaryNormalizedGasData U s β
  let size := fun g : G.Config => ((G.pattern g).card : ℝ)
  ∑' F : {F : Finset G.Config // ValidFamily G.ov F},
    if G.pattern (familyConfig F.val) ⊆ P ∧ β ^ (-(1 / 10 : ℝ)) * (P.card : ℝ) ≤
        ∑ g ∈ F.val.filter (fun g => size g ≤ interfaceHistoryBudget β * auxiliaryGasCost U s g),
          size g
    then G.absWeight (familyConfig F.val) else 0

/-- Extract half the cost for the whole family and use the absolute budget on
the containing reference window. Both the high-cost test and the Boltzmann
cost use the actual marked configurations and the doubled interface threshold. -/
theorem auxiliaryGasFamilyThinWindowEnvelope_halfBudget {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ β ≥ β₀, ∀ (s : U.family.Sector)
      (_hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
      (P : Finset (U.family.Plaquette (some s))),
      P ⊆ interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s)) →
      let u := β / 2
      let δ := U.normC * Real.exp (-U.normc * u)
      let d := β ^ (-(1 / 10 : ℝ))
      auxiliaryGasFamilyThinWindowEnvelope U s β P ≤
        ENNReal.ofReal (Real.exp ((-u * d / interfaceHistoryBudget β +
          (3 * δ + C * Real.exp (-c * (u - δ)))) * (P.card : ℝ))) := by
  obtain ⟨C, c, t₀, hC, hc, hb⟩ := interfaceAuxiliaryMarkedAllSectors_absBudget U
  refine ⟨C, c, 2 * max 1 t₀, hC, hc, ?_⟩
  intro β hβ s hS P hP u δ d
  obtain ⟨W, hW, hPW, hcard⟩ := auxiliaryWindow_exists_for_contactPattern U s P hP
  let G := auxiliaryNormalizedGasData U s β
  let H := auxiliaryNormalizedGasData U s u
  let E := fun g : G.Config => if H.pattern g ⊆ auxiliaryWindowContactFaces U s W then
    H.absWeight g else 0
  let B := interfaceHistoryBudget β
  let a := ENNReal.ofReal (Real.exp (-u * d / B * (P.card : ℝ)))
  have hu : 0 < u := by dsimp [u]; linarith only [hβ, le_max_left 1 t₀]
  have htu : t₀ ≤ u := by dsimp [u]; linarith only [hβ, le_max_right 1 t₀]
  have hB : 0 < B := interfaceHistoryBudget_pos (by dsimp [u] at hu; linarith)
  have hshift : β - u = u := by dsimp [u]; ring
  have hpat : ∀ g : G.Config, H.pattern g = G.pattern g := by
    intro g
    unfold GasData.pattern
    rw [auxiliaryGas_foot_eq U s u β]
  have hsum : auxiliaryGasFamilyThinWindowEnvelope U s β P ≤ a * ∑' g, E g := by
    rw [← ENNReal.tsum_mul_left]
    let e := markedGasFamilyEquiv G.ov G.ov_symm
    rw [← e.tsum_eq]
    unfold auxiliaryGasFamilyThinWindowEnvelope
    apply ENNReal.tsum_le_tsum
    intro F
    split
    · rename_i hF
      have hcost := auxiliaryGasFamily_highCostMass_le U s hS β F.val
      change (∑ g ∈ F.val.filter (fun g =>
        ((G.pattern g).card : ℝ) ≤ B * auxiliaryGasCost U s g), ((G.pattern g).card : ℝ)) ≤
        B * auxiliaryGasCost U s (familyConfig F.val) at hcost
      have hq : d * (P.card : ℝ) ≤ B * auxiliaryGasCost U s (familyConfig F.val) :=
        hF.2.trans hcost
      have hm : H.pattern (familyConfig F.val) ⊆ auxiliaryWindowContactFaces U s W := by
        rw [hpat]
        exact hF.1.trans hPW
      change G.absWeight (familyConfig F.val) ≤ a * E (familyConfig F.val)
      rw [auxiliaryGasAbsWeight_shift U s β u, hshift, show E (familyConfig F.val) =
        H.absWeight (familyConfig F.val) from ite_eq_left hm]
      gcongr
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hcut := (div_le_iff₀ hB).mpr (hq.trans_eq (mul_comm _ _))
      calc
        _ ≤ -u * (d * (P.card : ℝ) / B) :=
          mul_le_mul_of_nonpos_left hcut (neg_nonpos.mpr hu.le)
        _ = _ := by ring
    · exact bot_le
  refine hsum.trans ?_
  change a * (∑' g : H.Config, if H.pattern g ⊆ auxiliaryWindowContactFaces U s W
    then H.absWeight g else 0) ≤ _
  rw [auxiliaryGasWindowAbsSum_eq U s u hS W hW]
  have hmul : a * interfaceAuxiliaryMarkedWindowAbsSum U s u W ≤
      a * ENNReal.ofReal (Real.exp ((3 * δ + C * Real.exp (-c * (u - δ))) * (W.card : ℝ))) := by
    gcongr
    exact hb u htu s W hW
  refine hmul.trans ?_
  rw [hcard]
  unfold a
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  change -u * d / B * (P.card : ℝ) + (3 * δ + C * Real.exp (-c * (u - δ))) * P.card ≤
    (-u * d / B + (3 * δ + C * Real.exp (-c * (u - δ)))) * P.card
  ring_nf
  exact le_rfl

/-- The actual thin families in a containing reference window satisfy
the source decay rate in the cardinality of that window (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).

Fix the perturbation before the eventual temperature bound.
The condition on `s` selects the active auxiliary branch. The finite
reference window `P` must contain the raw union of each counted family.
The filter in `auxiliaryGasFamilyThinWindowEnvelope` uses the actual cost
and high-cost footprint mass at `B_I`. The conclusion uses the enlarged
window size in both the selection threshold and the decay exponent. -/
theorem auxiliaryGasFamilyThinWindowEnvelope_thinRate {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∀ᶠ β : ℝ in atTop, ∀ (s : U.family.Sector)
      (_hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
      (P : Finset (U.family.Plaquette (some s))),
      P ⊆ interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s)) →
      auxiliaryGasFamilyThinWindowEnvelope U s β P ≤
        ENNReal.ofReal (Real.exp (-(β ^ (2 / 5 : ℝ) / 16) * (P.card : ℝ))) := by
  obtain ⟨C, c, β₀, hC, hc, hbound⟩ := auxiliaryGasFamilyThinWindowEnvelope_halfBudget U
  filter_upwards [eventually_ge_atTop β₀, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (2 * U.normC),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).eventually_ge_atTop
      (16 * (3 * U.normC + C))] with β hβ hβ₁ hu hlarge
  intro s hS P hP
  have hβpos : 0 < β := zero_lt_one.trans_le hβ₁
  let B := interfaceHistoryBudget β
  let d := β ^ (-(1 / 10 : ℝ))
  let δ := U.normC * Real.exp (-U.normc * (β / 2))
  have hB : 0 < B := interfaceHistoryBudget_pos hβpos
  have hBupper : B ≤ 4 * Real.sqrt β := by
    change 2 * Sos.historyBudget β ≤ _
    linarith [historyBudget_le_two_sqrt hβ₁]
  have hpay := interface_thin_exponent_ge β B 0 hβpos hB hBupper (Real.sqrt_nonneg β)
  rw [max_eq_left hB.le] at hpay
  change β ^ (2 / 5 : ℝ) / 8 ≤ (β / 2) * d / B at hpay
  have hδ : δ ≤ U.normC := by
    dsimp [δ]
    simpa using mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr U.normc_pos.le) (by positivity)))
      U.normC_pos.le
  have hrate : Real.exp (-c * (β / 2 - δ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (by linarith))
  have hscalar : -(β / 2) * d / B + (3 * δ + C * Real.exp (-c * (β / 2 - δ))) ≤
      -(β ^ (2 / 5 : ℝ) / 16) := by
    rw [neg_mul, neg_div]
    linarith [mul_le_mul_of_nonneg_left hrate hC.le]
  exact (hbound β hβ s hS P hP).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hscalar (Nat.cast_nonneg P.card))))

end
end TiltedIsing.Impl.Interface
