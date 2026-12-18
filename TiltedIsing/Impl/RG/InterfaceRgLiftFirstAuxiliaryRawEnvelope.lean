-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryCost
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryTiles
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryIsolatedMarks
import TiltedIsing.Impl.Interface.InterfaceMarkedGasNumeric
import TiltedIsing.Impl.Lozenge.GeometryMixedThinNumerics
public import TiltedIsing.Impl.Interface.InterfaceHistoryBudget

/-! # Thin cost extraction and the absolute rate on raw lift-first patterns -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Tetris Filter
open scoped Classical ENNReal Topology
noncomputable section

private theorem liftFirstWindow_exists_for_contactPattern {C₀ : ℕ}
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
theorem auxiliaryLiftFirstGasCostCutEnvelope_halfBudget_pattern {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ β ≥ β₀, ∀ (s : U.family.Sector)
      (_hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
      (g : (auxiliaryLiftFirstNormalizedGasData U s β).Config) (h : ℝ),
      let Q := (auxiliaryLiftFirstNormalizedGasData U s β).pattern g
      let u := β / 2
      let δ := U.normC * Real.exp (-U.normc * u)
      auxiliaryLiftFirstGasCostCutEnvelope U s β h Q ≤
        ENNReal.ofReal (Real.exp (-u * h + (3 * δ + C * Real.exp (-c * (u - δ))) * (Q.card : ℝ))) := by
  obtain ⟨C, c, β₀, hC, hc, hbound⟩ := auxiliaryLiftFirstGasCostCutEnvelope_halfBudget U
  refine ⟨C, c, β₀, hC, hc, ?_⟩
  intro β hβ s hS g h
  let Q := (auxiliaryLiftFirstNormalizedGasData U s β).pattern g
  obtain ⟨W, hW, hQ, hcard⟩ := liftFirstWindow_exists_for_contactPattern U s Q
    (auxiliaryLiftFirstNormalizedGas_pattern_subset U s β g)
  simpa only [hcard] using hbound β hβ s hS W hW Q h hQ

/-- In the raw auxiliary coefficient, terms whose actual cost exceeds
the source cutoff already satisfy the thin exponential bound at the interface
budget. The regrouped thin coefficient uses this cutoff after the high-cost
base groups of its enlarged pattern are counted (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryLiftFirstGasCostCutEnvelope_thinRate_pattern {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∀ᶠ β : ℝ in atTop, ∀ (s : U.family.Sector)
      (_hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
      (g : (auxiliaryLiftFirstNormalizedGasData U s β).Config),
      let Q := (auxiliaryLiftFirstNormalizedGasData U s β).pattern g
      auxiliaryLiftFirstGasCostCutEnvelope U s β
        (β ^ (-(1 / 10 : ℝ)) * (Q.card : ℝ) / interfaceHistoryBudget β) Q ≤
        ENNReal.ofReal (Real.exp (-(β ^ (2 / 5 : ℝ) / 16) * (Q.card : ℝ))) := by
  obtain ⟨C, c, β₀, hC, hc, hbound⟩ := auxiliaryLiftFirstGasCostCutEnvelope_halfBudget_pattern U
  filter_upwards [eventually_ge_atTop β₀, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (2 * U.normC),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).eventually_ge_atTop
      (16 * (3 * U.normC + C))] with β hβ hβ₁ hu hlarge
  intro s hS g
  let Q := (auxiliaryLiftFirstNormalizedGasData U s β).pattern g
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
theorem auxiliaryLiftFirstGasWindowAbsSum_vanishingRate {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (s : U.family.Sector)
        (_hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
        (Q : Finset (U.family.Plaquette (some s))),
        Q ⊆ interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s)) →
        let G := auxiliaryLiftFirstNormalizedGasData U s β
        (∑' g : G.Config, if G.pattern g ⊆ Q then G.absWeight g else 0) ≤
          ENNReal.ofReal (Real.exp (η β * (Q.card : ℝ))) := by
  obtain ⟨C, c, β₀, _, hc, hbound⟩ := interfaceLiftFirstAuxiliaryMarkedAllSectors_absBudget U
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
    obtain ⟨W, hW, hsub, hcard⟩ := liftFirstWindow_exists_for_contactPattern U s Q hQ
    calc
      (∑' g : G.Config, if G.pattern g ⊆ Q then G.absWeight g else 0) ≤
          ∑' g : G.Config, if G.pattern g ⊆ auxiliaryWindowContactFaces U s W then G.absWeight g else 0 := by
        apply ENNReal.tsum_le_tsum
        intro g
        split
        · rename_i h
          rw [ite_eq_left (h.trans hsub)]
        · exact bot_le
      _ = interfaceLiftFirstAuxiliaryMarkedWindowAbsSum U s β W :=
        auxiliaryLiftFirstGasWindowAbsSum_eq U s β hS W hW
      _ ≤ _ := by simpa only [hcard] using hbound β hβ s W hW

/-- The absolute envelope on an actual raw auxiliary footprint has the
`exp(η |Q|)` bound with a rate tending to zero, before imposing the fat
geometry test of Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]. -/
theorem auxiliaryLiftFirstGasEnvelope_vanishingRate_pattern {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (s : U.family.Sector)
        (_hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
        (g : (auxiliaryLiftFirstNormalizedGasData U s β).Config),
        let Q := (auxiliaryLiftFirstNormalizedGasData U s β).pattern g
        (auxiliaryLiftFirstNormalizedGasData U s β).envelope Q ≤
          ENNReal.ofReal (Real.exp (η β * (Q.card : ℝ))) := by
  obtain ⟨η, hη, hb⟩ := auxiliaryLiftFirstGasWindowAbsSum_vanishingRate U
  refine ⟨η, hη, ?_⟩
  filter_upwards [hb] with β hb
  intro s hS g Q
  let G := auxiliaryLiftFirstNormalizedGasData U s β
  refine le_trans ?_ (hb s hS Q (auxiliaryLiftFirstNormalizedGas_pattern_subset U s β g))
  let w (c : G.Config) := if G.pattern c ⊆ Q then G.absWeight c else 0
  have he : (∑' c : G.GroupsAt Q, G.absWeight c.val) = ∑' c : G.GroupsAt Q, w c.val := by
    apply tsum_congr
    intro c
    exact (ite_eq_left (c.2.2.le) : w c.val = G.absWeight c.val).symm
  change (∑' c : G.GroupsAt Q, G.absWeight c.val) ≤ ∑' c : G.Config, w c
  rw [he]
  exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective w

end
end TiltedIsing.Impl.RG
