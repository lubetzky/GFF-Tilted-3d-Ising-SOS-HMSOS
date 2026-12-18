-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumCutoffMass

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingBranchAllocation
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingColorProduction

/-! # Moving centered vacuum colors at positive source words -/

public section

open Classical Filter Topology
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- The summable majorant on complete normalized labels gives a
center majorant for a fixed ordered allocation, Wick history and
component tuple. Only the nonzero combinatorial normalization is
removed in this estimate. -/
theorem exists_vacuumCenterMajorant_of_labelMajorant (B : Item5PrimitivePrefix D)
    (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (e : PosWord) (d : Item5VacuumColor)
    (M : (Σ d : Item5VacuumColor, d.Label e) → ENNReal) (hM : (∑' v, M v) < ⊤)
    (hdom : ∀ F d (a : d.Label e), a ∈ d.labelWindow D j e F →
      ‖((B.vacuumLabelRows j e d a).restrict F).value‖ₑ ≤ M ⟨d, a⟩) :
    let c := d.2
    let f : SourceWord := e.1 :: e.2
    let H : Hist j := fun i => B.history i.val
    let l (i : Fin _) : JetLeg := (Fin.cast c.vacuum i).elim0
    let x (i : Fin _) : Pt := (Fin.cast c.vacuum i).elim0
    ∀ (owner : Fin f.length → Fin (d.1 + 1)) (h : ChannelIx c.family)
      (b : (i : Fin (d.1 + 1)) → i ∈ Finset.univ → Item5InputComponent),
      b ∈ Finset.univ.pi (fun i => Item5CenteredState.selection D j (subword f owner i)) →
      ∃ A : (Fin (vacuumPairs c + vacuumPairs c) → JetLeg × Pt) → ℝ, Summable A ∧
        (∀ z, 0 ≤ A z) ∧ ∀ᶠ F : Item5Cutoff in Item5Cutoff.exhaustion,
          ∀ z ∈ (F.1.lattice j).internal (vacuumPairs c),
            ‖item5CenteredRow c.family h c.mask (B.paired j).value
              (fun i => (B.centeredPrefix F.1 j).component H (B.source j)
                (subword f owner i) (b i (Finset.mem_univ i)))
              (jetKernelOneStepOccurrences z l x)‖ ≤ A z := by
  intro c f H l x owner h b hb
  let lab (z : Fin (vacuumPairs c + vacuumPairs c) → JetLeg × Pt) : d.Label e :=
    ⟨owner, h, z, b⟩
  let E z := M ⟨d, lab z⟩
  have hE : (∑' z, E z) < ⊤ :=
    (ENNReal.tsum_comp_le_tsum_of_injective
      (f := fun z => (⟨d, lab z⟩ : Σ d : Item5VacuumColor, d.Label e))
      (fun z z' hzz => congrArg (fun v : d.Label e => v.2.2.1)
        (eq_of_heq (Sigma.mk.inj_iff.mp hzz).2)) M).trans_lt hM
  let N : ℂ := (f.length.factorial : ℂ)⁻¹ * ((d.1 + 1).factorial : ℂ)⁻¹ *
    jetKernelOneStepDatumNormalization c.family *
    (∏ i, ((subword f owner i).length.factorial : ℂ))
  have hN : N ≠ 0 := by
    have hf (k : ℕ) : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hnorm : jetKernelOneStepDatumNormalization c.family ≠ 0 := by
      unfold jetKernelOneStepDatumNormalization
      exact div_ne_zero (hf _) (Finset.prod_ne_zero_iff.mpr fun _ _ => hf _)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero (hf _)) (inv_ne_zero (hf _))) hnorm)
      (Finset.prod_ne_zero_iff.mpr fun _ _ => hf _)
  refine ⟨fun z => (E z).toReal * ‖N‖⁻¹, (ENNReal.summable_toReal hE.ne).mul_right _,
    fun z => mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr (norm_nonneg N)), ?_⟩
  filter_upwards [tendsto_atTop.mp (Item5Cutoff.tendsto_vacuum j) {d}] with F hF z hz
  have hd := hF (Finset.mem_singleton_self d)
  have ha : lab z ∈ d.labelWindow D j e F := by
    simp only [Item5VacuumColor.labelWindow, hd, ite_true, lab, Item5CenteredUnmarkedAddress.window,
      Finset.mem_sigma, Finset.mem_univ, true_and]
    exact Finset.mem_product.mpr ⟨hz, hb⟩
  have ht := ENNReal.toReal_mono ((ENNReal.le_tsum z).trans_lt hE).ne (hdom F d (lab z) ha)
  rw [toReal_enorm, B.vacuumLabelRows_value hValid j e d (lab z) F] at ht
  change ‖N * _‖ ≤ (E z).toReal at ht
  rw [norm_mul] at ht
  have h := mul_le_mul_of_nonneg_right ht (inv_nonneg.mpr (norm_nonneg N))
  rw [mul_right_comm, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hN), one_mul] at h
  exact h

/-- The moving finite branching vacuum color converges to its production
coefficient. The bounded one-sided mass supplies its center majorant
via the original labels, and raw component summability identifies the
limit of the complete signed sine fibres. -/
theorem tendsto_vacuumBranchColor_of_cutoffMass_and_componentSummability
    (B : Item5PrimitivePrefix D) (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (e : PosWord) (d : Item5VacuumColor) [Nontrivial (Fin (d.1 + 1))]
    {K : ENNReal} (hK : K < ⊤)
    (hmass : ∀ F : Item5Cutoff, (B.addressVacuumRows j e).cutoffMass F (fun _ _ _ => 1) ≤ K)
    (hordinary : ∀ k a y, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value k a y)
      Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value k a y)))
    (hsource : ∀ f k a y, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f k a y)
      Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f k a y)))
    (hs : B.VacuumComponentsSummable j e d) :
    let H : Hist j := fun i => B.history i.val
    Tendsto (fun F : Item5Cutoff => d.finiteCoefficient (B.centeredPrefix F.1 j) H
      (B.source j) (F.1.lattice j) (B.paired j) e) Item5Cutoff.exhaustion
      (𝓝 (d.productionCoefficient (B.paired j) (B.sourcePrepared j) e)) := by
  intro H
  let c := d.2
  let f : SourceWord := e.1 :: e.2
  let V := B.centeredProductionState j
  let VF (F : Item5Cutoff) := B.centeredPrefix F.1 j
  let g := B.paired j
  let l (i : Fin _) : JetLeg := (Fin.cast c.vacuum i).elim0
  let x (i : Fin _) : Pt := (Fin.cast c.vacuum i).elim0
  let Z (F : Item5Cutoff) := (F.1.lattice j).internal (vacuumPairs c)
  let cutoffNeBot := Item5Cutoff.exhaustion_neBot
  have hV : V.prepared H (B.source j) = B.sourcePrepared j := B.centeredProductionState_prepared j
  rw [← hV]
  apply d.tendsto_finiteCoefficient_of_centeredLimit VF V H (B.source j) g e
  change Tendsto (fun F => item5CenteredContraction c.family c.mask (Z F) f g.value
    (Item5CenteredState.selection D j) (fun w _ => (VF F).component H (B.source j) w) l x) _ _
  apply Item5CenteredState.tendsto_centeredContraction_of_allocationLimits VF V H
    (B.source j) c.family c.mask g.value f Z l x
  obtain ⟨M, hM, hdom⟩ := B.exists_vacuumLabelMajorant_of_cutoffMass j e hmass
  have hm := B.exists_vacuumCenterMajorant_of_labelMajorant hValid j e d M (hM.trans_lt hK) hdom
  dsimp only at hm
  have hZ : Tendsto Z Item5Cutoff.exhaustion atTop :=
    Item5Cutoff.tendsto_centers j (vacuumPairs c)
  have hp k a b y : Tendsto (fun F : Item5Cutoff => (VF F).prepared H (B.source j) k a b y)
      Item5Cutoff.exhaustion (𝓝 (V.prepared H (B.source j) k a b y)) := by
    rw [hV]
    exact B.tendsto_preparedInput_of_remainderLimits j hordinary hsource k a b y
  have heven (i : Fin (d.1 + 1)) : Even (c.family.words i).length := by
    rw [c.length]
    exact c.even i
  let pivot (i : Fin (d.1 + 1)) : Fin (c.family.words i).length :=
    ⟨0, by rw [c.length]; exact Nat.zero_lt_succ _⟩
  intro owner
  let S := Finset.univ.pi (fun i => Item5CenteredState.selection D j (subword f owner i))
  let A (h : ChannelIx c.family) (b : (i : Fin (d.1 + 1)) → i ∈ Finset.univ → Item5InputComponent) :=
    if hb : b ∈ S then Classical.choose (hm owner h b hb) else fun _ => 0
  refine Item5CenteredState.tendsto_preparedContraction_of_dominated VF V H (B.source j)
    f owner c.family heven c.mask g.value (owner 0) pivot Z hZ l x hp hordinary
    (fun h α _ => V.summable_rawPreparedLabel_of_components H (B.source j) f owner c.family h
      c.mask g.value α x (fun b hb => hs owner h α b hb))
    (fun h α _ b hb => hs owner h α b hb) A ?_ ?_ ?_
  · intro h b hb
    change b ∈ S at hb
    simp only [A, dite_eq_left hb]
    exact (Classical.choose_spec (hm owner h b hb)).1
  · intro h b z
    by_cases hb : b ∈ S
    · simp only [A, dite_eq_left hb]
      exact (Classical.choose_spec (hm owner h b hb)).2.1 z
    · simp only [A, dite_eq_right hb, le_refl]
  · intro h b hb
    change b ∈ S at hb
    filter_upwards [(Classical.choose_spec (hm owner h b hb)).2.2] with F hF z hz
    simp only [A, dite_eq_left hb]
    exact hF z hz

/-- A common finite absolute vacuum cap also bounds the outer color
series. Once each actual color has its production limit, the moving
scalar converges and the signed production color series has that sum. -/
theorem tendsto_scalar_and_hasSum_of_cutoffMass_and_colorLimits
    (B : Item5PrimitivePrefix D) (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (e : PosWord) {K : ENNReal} (hK : K < ⊤)
    (hmass : ∀ F : Item5Cutoff, (B.addressVacuumRows j e).cutoffMass F (fun _ _ _ => 1) ≤ K) :
    let H : Hist j := fun i => B.history i.val
    let V (F : Item5Cutoff) := B.centeredPrefix F.1 j
    let g := B.paired j
    let U := B.sourcePrepared j
    (∀ d : Item5VacuumColor, Tendsto
      (fun F => d.finiteCoefficient (V F) H (B.source j) (F.1.lattice j) g e)
      Item5Cutoff.exhaustion (𝓝 (d.productionCoefficient g U e))) →
    Tendsto (fun F => (V F).scalar H (B.source j) (F.1.lattice j) g e)
        Item5Cutoff.exhaustion (𝓝 (connectedScalar g U (e.1 :: e.2))) ∧
      HasSum (fun d : Item5VacuumColor => d.productionCoefficient g U e)
        (connectedScalar g U (e.1 :: e.2)) := by
  intro H V g U hcolor
  obtain ⟨M, hM, hdom⟩ := B.exists_vacuumLabelMajorant_of_cutoffMass j e hmass
  let C (d : Item5VacuumColor) := ∑' a : d.Label e, M ⟨d, a⟩
  have hC : (∑' d, C d) < ⊤ :=
    (ENNReal.tsum_sigma' M).symm.trans_lt (hM.trans_lt hK)
  refine Item5VacuumColor.tendsto_scalar_and_hasSum_of_colorLimits V H (B.source j) g U e
    hcolor (fun d => (C d).toReal) (ENNReal.summable_toReal hC.ne)
    (fun _ => ENNReal.toReal_nonneg) (Eventually.of_forall fun F d hd => ?_)
  let W := Item5VacuumColor.labelWindow D j e d F
  have hcoef : Item5VacuumColor.finiteCoefficient d (V F) H (B.source j) (F.1.lattice j) g e =
      ∑ a ∈ W, ((B.vacuumLabelRows j e d a).restrict F).value := by
    simp only [W, Item5VacuumColor.labelWindow, hd, ite_true, B.vacuumLabelRows_value hValid,
      Item5CenteredUnmarkedAddress.sum_window, Item5VacuumColor.finiteCoefficient, V, H, g]
  have hmass' : ‖Item5VacuumColor.finiteCoefficient d (V F) H (B.source j) (F.1.lattice j) g e‖ₑ ≤ C d := by
    rw [hcoef]
    refine (enorm_sum_le _ _).trans ((Finset.sum_le_sum fun a ha => hdom F d a ha).trans ?_)
    exact ENNReal.sum_le_tsum W
  simpa only [toReal_enorm] using
    ENNReal.toReal_mono ((ENNReal.le_tsum d).trans_lt hC).ne hmass'

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
