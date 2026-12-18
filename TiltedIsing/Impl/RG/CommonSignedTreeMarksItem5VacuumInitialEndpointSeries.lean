-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialAllocation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialCutoff

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedActivity
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEndpointSeries
import Mathlib.Tactic

/-! # Sum the initial endpoint change on the original scalar cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

open Item5BranchPlacementLabel

/-- All arities of the endpoint switch on the original shell-zero
vacuum cutoff. A tagged contribution requires a distinct untouched
ordinary endpoint, so its own activity remains multiplicative. -/
theorem pinnedVacuumCutoff_zero_endpoint_le_of_endpointBounds {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (hX : (X.history 0).2 = 0)
    (hH : X.history 0 = Y.history 0) (hΓ : X.source 0 = Y.source 0) (hpair : X.paired 0 = Y.paired 0)
    (hXt : SourceTranslation D.p X.initial) (hYt : SourceTranslation D.p Y.initial)
    (m : ℕ) (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) (u : Pt)
    {κ κWide τ b ρ c₁ cΓ M δ q Cend aIn : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b) (hρ : 0 < ρ) (hwide : κ + 12 * τ ≤ κWide)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hsmall : (c₁ / cΓ) * δ ≤ 1)
    (hreserve : 4 * (Real.sqrt cΓ / b) ≤ 1 / 2)
    (hg : D.item5ShellControl 0 (X.paired 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M) :
    let s := infraredScale D.shell 0
    let t := infraredScale D.shell 1
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → wickJoinedNormAt Z.ordinary κWide b s ≤ ENNReal.ofReal δ) →
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → none ∈ tags →
      wickJoinedNormAt Z.ordinary κWide b s ≤ ENNReal.ofReal q) →
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y →
      item5EndpointMass (Item5Expansion.positiveWords Z.initial) κWide b s ρ ≤ ENNReal.ofReal Cend) →
    wickJoinedNormAt (Y.ordinary.add (X.ordinary.smul (-1))) κWide b s ≤ ENNReal.ofReal aIn →
    item5EndpointMass (item5Difference (Item5Expansion.positiveWords X.initial)
      (Item5Expansion.positiveWords Y.initial)) κWide b s ρ ≤ ENNReal.ofReal aIn →
    let G := ENNReal.ofReal (max 1 Cend * ρ⁻¹)
    let S := ENNReal.ofReal ((max 1 (c₁ / cΓ)) ^ (m + 2)) *
      ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 1) ^ (m + 3) * (1 / 2 : ℝ) ^ r)
    (∑' p : Item5PinnedSources m u, Item5Observation.vacuumWeight κ s t p.val *
      (Item5Observation.addressScalar X Y 0 (item5VacuumPinnedWord p)).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ (fun ts => tag = true → ∃ k ∈ ts, k ∈ tags))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ)) *
        (G ^ (m + 1) * ((if tag then ENNReal.ofReal q else 1) * ENNReal.ofReal aIn * S)) := by
  intro s t hOrd hTag hEnd hDiff hDiffSource G S
  have hY : (Y.history 0).2 = 0 := hH ▸ hX
  let word : SourceWord := List.replicate (m + 1) default
  have hw : word.length = m + 1 := List.length_replicate
  let factor := ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ))
  let cap := factor * (G ^ (m + 1) * ((if tag then ENNReal.ofReal q else 1) * ENNReal.ofReal aIn * S))
  refine (pinnedVacuumCutoff_zero_le_of_regularRows X Y m F hκ τ tag tags u cap 0 ?_ ?_).trans_eq
    (add_zero cap)
  · let l (r : ℕ) (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1)) :=
      (item5AllocationSlots owner i).length
    let keep (flag : Bool) (ts : List (Option ℕ)) := flag = true → ∃ p ∈ ts, p ∈ tags
    let B r owner k a i := initialEndpointChildCap k i (l r owner i) ρ
      (ENNReal.ofReal δ) (ENNReal.ofReal q) (ENNReal.ofReal Cend) (ENNReal.ofReal aIn) (keep a)
    let E (r : ℕ) : (Fin word.length → Fin (r + 1)) ≃ (Fin (m + 1) → Fin (r + 1)) :=
      Equiv.arrowCongr (finCongr hw) (Equiv.refl _)
    have hlen r (o : Fin word.length → Fin (r + 1)) i : l r (E r o) i = (subword word o i).length := by
      let J : {a : Fin word.length // o a = i} ≃ {a : Fin (m + 1) // E r o a = i} :=
        (finCongr hw).subtypeEquivOfSubtype (p := fun a => E r o a = i)
      simpa only [l, Fintype.card_fin] using Fintype.card_congr
        (((item5AllocationSlotsEquiv (E r o) i).trans J.symm).trans
          (item5SubwordSlotEquiv word o i).symm)
    have hActivities r owner k a i : B r owner k a i ≤
        (if i = k then ENNReal.ofReal aIn else 1) *
        (if a then ENNReal.ofReal q else if i ≠ k ∧ l r owner i = 0 then ENNReal.ofReal δ else 1) *
        G ^ l r owner i := by
      refine (initialEndpointChildCap_le k i (l r owner i) a tags hρ).trans ?_
      by_cases hi : i = k <;> by_cases hl : l r owner i = 0 <;> cases a <;> simp [hi, hl, G]
    have hnum := inheritedVacuumSeries_le_of_childActivities word (div_nonneg hc₁ hcΓ.le) hδ hδ₁ hsmall
      G (ENNReal.ofReal q) (ENNReal.ofReal aIn) tag (fun r owner => B r (E r owner))
      (fun r owner k a i => by simpa only [hlen] using hActivities r (E r owner) k a i)
    refine le_trans (b := ∑' r : ℕ, ∑ owner : Fin (m + 1) → Fin (r + 1), ∑ k : Fin (r + 1),
      ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)⁻¹ *
        ∏ i, ((l r owner i).factorial : ℝ)) * ENNReal.ofReal ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r) *
        (if tag then ∑ p, ∏ i, B r owner k (i == p) i else ∏ i, B r owner k false i)) ?_ ?_
    · exact ENNReal.tsum_le_tsum fun r => Finset.sum_le_sum fun owner _ =>
        Finset.sum_le_sum fun k _ => sum_initialVacuumChildAllocation_le_of_endpointBounds
          X Y hX hY hXt hYt word hw owner k F tags tag u hκ hτ hb hρ hwide hc₁ hcΓ hM hreserve hg
          hOrd hTag hEnd hDiff hDiffSource
    · refine le_trans (b := factor * (∑' r : ℕ, ∑ owner : Fin word.length → Fin (r + 1), ∑ k : Fin (r + 1),
          ENNReal.ofReal ((word.length.factorial : ℝ)⁻¹ * ∏ i, ((subword word owner i).length.factorial : ℝ)) *
          ENNReal.ofReal ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r) *
          (if tag then ∑ p, ∏ i, B r (E r owner) k (i == p) i else ∏ i, B r (E r owner) k false i))) ?_
        (mul_le_mul_right (by simpa only [hw, S] using hnum) factor)
      apply le_of_eq
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro r
      rw [Finset.mul_sum]
      apply Fintype.sum_equiv (E r).symm
      intro owner
      rw [Equiv.apply_symm_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hp : (∏ i, ((l r owner i).factorial : ℝ)) =
          ∏ i, ((subword word ((E r).symm owner) i).length.factorial : ℝ) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [← hlen, Equiv.apply_symm_apply]
      have hf : ((m + 1).factorial : ℝ) = (word.length.factorial : ℝ) :=
        congrArg (fun m : ℕ => (m.factorial : ℝ)) hw.symm
      rw [hf, hp, mul_assoc ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ)),
        ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
      simp only [factor, mul_assoc]
  · dsimp only
    have hz (r : ℕ) (owner : Fin (m + 1) → Fin (r + 1)) (d : SourceRGVacuumColorDatum (r + 1))
        (h : ChannelIx d.family)
        (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
        (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
        (k : Fin h.1.val.toList.length ⊕
          (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length))) :
        let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, fun _ => .regular, .inr k⟩, z, x⟩
        let out := (item5VacuumRootedLabelEquiv d u).symm v
        Item5Observation.weightedVacuumRow X Y 0 F κ τ tag tags
          (item5VacuumPinnedWord out.1) ⟨⟨r, d⟩, out.2⟩ = 0 := by
      intro v out
      exact weightedVacuumRow_covariance_eq_zero_of_current X Y 0 d hH hΓ hpair u v F κ τ tag tags k rfl
    simp only [hz, Finset.sum_const_zero, tsum_zero, mul_zero, le_rfl]

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
