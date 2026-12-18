-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumColorLimit

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredRegular
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingBranchColor
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingColorProduction
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteAssembly
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TaylorWickLimit
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingUnaryProduction

/-! # Moving regular vacuum allocations, including the positive unary color -/

public section

open Classical Filter Topology
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- A vacuum color on a Taylor shell, at shell zero, or at unary
arity has only regular child components. Its moving limit follows
from the absolute cutoff cap on the same unmarked vacuum addresses. -/
theorem tendsto_vacuumColor_of_cutoffMass_of_regular
    (B : Item5PrimitivePrefix D) (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (e : PosWord) (d : Item5VacuumColor)
    (hreg : D.loc = .taylor ∨ j = 0 ∨ d.1 = 0)
    {K : ENNReal} (hK : K < ⊤)
    (hmass : ∀ F : Item5Cutoff, (B.addressVacuumRows j e).cutoffMass F (fun _ _ _ => 1) ≤ K)
    (hordinary : ∀ k a y, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value k a y)
      Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value k a y)))
    (hsource : ∀ f k a y, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f k a y)
      Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f k a y))) :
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
  have hV : V.prepared H (B.source j) = B.sourcePrepared j := B.centeredProductionState_prepared j
  rw [← hV]
  apply d.tendsto_finiteCoefficient_of_centeredLimit VF V H (B.source j) g e
  change Tendsto (fun F => item5CenteredContraction c.family c.mask (Z F) f g.value
    (Item5CenteredState.selection D j) (fun w _ => (VF F).component H (B.source j) w) l x) _ _
  apply Item5CenteredState.tendsto_centeredContraction_of_allocationLimits VF V H
    (B.source j) c.family c.mask g.value f Z l x
  obtain ⟨M, hM, hdom⟩ := B.exists_vacuumLabelMajorant_of_cutoffMass j e hmass
  have hcenter := B.exists_vacuumCenterMajorant_of_labelMajorant hValid j e d M (hM.trans_lt hK) hdom
  dsimp only at hcenter
  have hZ : Tendsto Z Item5Cutoff.exhaustion atTop :=
    Item5Cutoff.tendsto_centers j (vacuumPairs c)
  have hp w k a y : Tendsto
      (fun F : Item5Cutoff => (VF F).prepared H (B.source j) w k a y)
      Item5Cutoff.exhaustion (𝓝 (V.prepared H (B.source j) w k a y)) := by
    rw [hV]
    exact B.tendsto_preparedInput_of_remainderLimits j hordinary hsource w k a y
  have heven (i : Fin (d.1 + 1)) : Even (c.family.words i).length := by
    rw [c.length]
    exact c.even i
  intro owner
  let S := Finset.univ.pi (fun i => Item5CenteredState.selection D j (subword f owner i))
  let b : (i : Fin (d.1 + 1)) → i ∈ Finset.univ → Item5InputComponent := fun _ _ => .regular
  have hreg' (i : Fin (d.1 + 1)) : ¬ (D.loc = .sine ∧ j ≠ 0 ∧ subword f owner i = []) := by
    rcases hreg with ht | h0 | ha
    · simp [ht]
    · simp [h0]
    · rcases d with ⟨r, c⟩
      change r = 0 at ha
      subst r
      exact fun h => List.cons_ne_nil e.1 e.2 ((subword_fin_one f owner i).symm.trans h.2.2)
  have hS : S = {b} := by
    have hsel (i : Fin (d.1 + 1)) :
        Item5CenteredState.selection D j (subword f owner i) = {.regular} := by
      simp only [Item5CenteredState.selection, hreg' i, ite_false]
    simp only [S, hsel, Finset.pi_const_singleton, b]
  have hb : b ∈ S := hS.symm ▸ Finset.mem_singleton_self b
  choose A hA hA₀ hAb using fun h : ChannelIx c.family => hcenter owner h b hb
  let majorant z := ∑ h : ChannelIx c.family, A h z
  have hsum : Summable majorant := summable_sum fun h _ => hA h
  let U (W : Item5CenteredState D) := fun i => W.prepared H (B.source j) (subword f owner i)
  let R (W : Item5CenteredState D) (z : Fin (vacuumPairs c + vacuumPairs c) → JetLeg × Pt) :=
    jetKernelOneStepInputProduct c.family (sourceRGRawMaskedInput c.family c.mask (U W))
      (jetKernelOneStepOccurrences z l x) *
        renormalizedVertexCumulant c.family (jetKernelOneStepCovariance g.value z)
  have hrow (W : Item5CenteredState D) (z) :
      (∑ h : ChannelIx c.family, item5CenteredRow c.family h c.mask g.value
        (fun i => W.component H (B.source j) (subword f owner i) .regular)
        (jetKernelOneStepOccurrences z l x)) = R W z := by
    have hcomp (i : Fin (d.1 + 1)) :
        W.component H (B.source j) (subword f owner i) .regular = ⟨U W i, none⟩ := by
      simp only [Item5CenteredState.component, hreg' i, ite_false, U]
    simp only [R, item5_bbf_eq_sum_channels c.family heven, jetKernelOneStepInputProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    simp only [hcomp, item5_centeredRow_regular]
  have hdom' : ∀ᶠ F in Item5Cutoff.exhaustion, ∀ z ∈ Z F, ‖R (VF F) z‖ ≤ majorant z := by
    have hAll : ∀ᶠ F in Item5Cutoff.exhaustion, ∀ h : ChannelIx c.family,
        ∀ z ∈ Z F, ‖item5CenteredRow c.family h c.mask g.value
          (fun i => (VF F).component H (B.source j) (subword f owner i) .regular)
          (jetKernelOneStepOccurrences z l x)‖ ≤ A h z :=
      Filter.eventually_all.mpr hAb
    filter_upwards [hAll] with F hF z hz
    rw [← hrow]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => hF h z hz)
  have hK (i : Fin (d.1 + 1)) (a y) :
      Tendsto (fun F : Item5Cutoff => sourceRGRawMaskedInput c.family c.mask (U (VF F)) i a y)
        Item5Cutoff.exhaustion (𝓝 (sourceRGRawMaskedInput c.family c.mask (U V) i a y)) := by
    simp only [sourceRGRawMaskedInput]
    split
    · exact hp _ _ _ _
    · exact tendsto_const_nhds
  refine (tendsto_finiteContraction_of_dominated c.family g.value Z hZ
    (fun F => sourceRGRawMaskedInput c.family c.mask (U (VF F)))
    (sourceRGRawMaskedInput c.family c.mask (U V)) hK l x majorant hsum
    (fun z => Finset.sum_nonneg fun h _ => hA₀ h z) hdom').congr ?_
  intro F
  rw [jetKernelOneStepFiniteContraction_apply]
  change (∑ z ∈ Z F, R (VF F) z) =
    ∑ h : ChannelIx c.family, ∑ v ∈ S, ∑ z ∈ Z F, item5CenteredRow c.family h c.mask g.value
      (fun i => (VF F).component H (B.source j) (subword f owner i) (v i (Finset.mem_univ i)))
      (jetKernelOneStepOccurrences z l x)
  simp only [hS, Finset.sum_singleton, b]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (ChannelIx c.family))) (t := Z F)]
  exact Finset.sum_congr rfl fun z _ => (hrow (VF F) z).symm

/-- On either chart the moving vacuum scalar and its signed color series
have the literal production value under the absolute cutoff cap and
the predecessor estimates at the allocated source orders. -/
theorem tendsto_scalar_and_hasSum_of_remainderEnvelopes
    (B : Item5PrimitivePrefix D) (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (e : PosWord) {K : ENNReal} (hK : K < ⊤)
    (hmass : ∀ F : Item5Cutoff, (B.addressVacuumRows j e).cutoffMass F (fun _ _ _ => 1) ≤ K)
    (hordinary : ∀ k a y, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).ordinary.value k a y)
      Item5Cutoff.exhaustion (𝓝 ((B.ordinaryRemainder j).value k a y)))
    (hsource : ∀ f k a y, Tendsto
      (fun F : Item5Cutoff => (B.centeredPrefix F.1 j).source f k a y)
      Item5Cutoff.exhaustion (𝓝 (B.sourcePrefix j f k a y)))
    {κ b c₁ cΓ R : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    (hShell : D.loc = .sine → j ≠ 0 →
      SineBranchShellControl (B.paired j) κ (infraredScale D.shell j) c₁ cΓ R)
    (hO : wickJoinedNormAt (B.ordinaryRemainder j) κ b (infraredScale D.shell j) < ⊤)
    (C : ℕ → ENNReal) (hC : ∀ m < (e.1 :: e.2).length, C m < ⊤)
    (hE : ∀ m < (e.1 :: e.2).length, Env (fun u (r : Item5RelativeSourceSlot m) =>
      let p := r.atAnchor u
      let s := infraredScale D.shell j
      r.weight κ b s s u *
        ‖Item5Expansion.positiveWords (B.sourcePrefix j) p.word p.degree p.legs p.positions‖ₑ) (C m)) :
    Tendsto (fun F : Item5Cutoff => B.centeredScalar F.1 j e) Item5Cutoff.exhaustion
        (𝓝 (connectedScalar (B.paired j) (B.sourcePrepared j) (e.1 :: e.2))) ∧
      HasSum (fun d : Item5VacuumColor => d.productionCoefficient (B.paired j) (B.sourcePrepared j) e)
        (connectedScalar (B.paired j) (B.sourcePrepared j) (e.1 :: e.2)) := by
  apply B.tendsto_scalar_and_hasSum_of_cutoffMass_and_colorLimits hValid j e hK hmass
  rintro ⟨_ | r, c⟩
  · exact B.tendsto_vacuumColor_of_cutoffMass_of_regular hValid j e ⟨0, c⟩
      (Or.inr (Or.inr rfl)) hK hmass hordinary hsource
  · let d : Item5VacuumColor := ⟨r + 1, c⟩
    by_cases hj : j = 0
    · exact B.tendsto_vacuumColor_of_cutoffMass_of_regular hValid j e d
        (Or.inr (Or.inl hj)) hK hmass hordinary hsource
    cases hD : D.loc with
    | taylor =>
      exact B.tendsto_vacuumColor_of_cutoffMass_of_regular hValid j e d
        (Or.inl hD) hK hmass hordinary hsource
    | sine =>
      let branchNontrivial : Nontrivial (Fin (d.1 + 1)) := by
        change Nontrivial (Fin (r + 2))
        infer_instance
      exact B.tendsto_vacuumBranchColor_of_cutoffMass_and_componentSummability
        hValid j e d hK hmass hordinary hsource
        (B.vacuumComponentsSummable_sine_of_remainderEnvelopes j hj hD e d
          (hShell hD hj) hκ hb hO C hC hE)

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

namespace TiltedIsing.Impl.RG.Packet3.Item5Observation

/-- The chronological addressed scalar series has the production
difference once the two moving scalar limits and the absolute marked
cutoff cap are available on the common exhaustion. -/
theorem hasSum_scalar_of_centeredLimits {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (hValid : ∀ k, D.sampler.Valid D.shell (k + 1))
    (j : ℕ) (e : PosWord) {C : ℝ}
    (hC : ∀ F, let A := addressChronological X Y j (.scalar e)
      ∑ i ∈ A.select F, ‖A.coefficient i‖ ≤ C)
    (hX : Tendsto (fun F : Item5Cutoff => X.centeredScalar F.1 j e) Item5Cutoff.exhaustion
      (𝓝 (production X j (.scalar e))))
    (hY : Tendsto (fun F : Item5Cutoff => Y.centeredScalar F.1 j e) Item5Cutoff.exhaustion
      (𝓝 (production Y j (.scalar e)))) :
    let A := addressChronological X Y j (.scalar e)
    HasSum (fun i : A.Supported => A.coefficient i.val)
      (production Y j (.scalar e) - production X j (.scalar e)) :=
  hasSum_chronological_of_finiteLimit X Y hValid j (.scalar e) hC (hY.sub hX)

end TiltedIsing.Impl.RG.Packet3.Item5Observation
