-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialCovariance
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialCutoff

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumCovarianceBirth
import Mathlib.Tactic

/-! # Sum the initial primitive change on the original scalar cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

/-- The shell-zero primitive switch costs one relative covariance
activity in the original pinned vacuum cutoff. The tagged sum keeps
the activity of its own untouched initial ordinary endpoint. -/
theorem pinnedVacuumCutoff_zero_primitive_le_of_endpointBounds :
    ∃ L : ℝ, 0 < L ∧ ∀ {D : KernelChart} (X Y : Item5PrescribedExpansion D)
    (hX : (X.history 0).2 = 0) (hY : (Y.history 0).2 = 0)
    (hYt : SourceTranslation D.p Y.initial)
    (m : ℕ) (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) (u : Pt)
    {κ κWide τ b ρ c₁ cΓ M δ q Cend a₀ : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b) (hρ : 0 < ρ) (hwide : κ + 12 * τ ≤ κWide)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) (ha₀ : 0 ≤ a₀)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hsmall : (c₁ / cΓ) * δ ≤ 1)
    (hreserve : 4 * (Real.sqrt cΓ / b) ≤ 1 / 4)
    (hgX : D.item5ShellControl 0 (X.oldPair 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hgY : D.item5ShellControl 0 (Y.oldPair 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hgXY : X.RelativePairing Y 0 ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M a₀),
    let old := X.toPrimitive.replaceBefore Y.toPrimitive 0
    let new := X.toPrimitive.replaceBefore Y.toPrimitive 1
    let s := infraredScale D.shell 0
    let t := infraredScale D.shell 1
    item5EndpointMass (Item5Expansion.positiveWords Y.initial) κWide b s ρ ≤ ENNReal.ofReal Cend →
    wickJoinedNormAt Y.ordinary κWide b s ≤ ENNReal.ofReal δ →
    (none ∈ tags → wickJoinedNormAt Y.ordinary κWide b s ≤ ENNReal.ofReal q) →
    let G := ENNReal.ofReal (max 1 Cend * ρ⁻¹)
    let S := ENNReal.ofReal ((max 1 (c₁ / cΓ)) ^ (m + 2)) *
      ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 1) ^ (m + 3) * (1 / 2 : ℝ) ^ r)
    (∑' p : Item5PinnedSources m u, Item5Observation.vacuumWeight κ s t p.val *
      (Item5Observation.addressScalar old new 0 (item5VacuumPinnedWord p)).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ (fun ts => tag = true → ∃ k ∈ ts, k ∈ tags))) ≤
      (ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ)) * ENNReal.ofReal (L * a₀)) *
        (G ^ (m + 1) * ((if tag then ENNReal.ofReal q else 1) * S)) := by
  obtain ⟨L, hL, hcount⟩ := sum_initialVacuumCovarianceAllocation_le_of_endpointBounds
  refine ⟨L, hL, ?_⟩
  intro D X Y hX hY hYt m F tags tag u κ κWide τ b ρ c₁ cΓ M δ q Cend a₀
    hκ hτ hb hρ hwide hc₁ hcΓ hM ha₀ hδ hδ₁ hsmall hreserve hgX hgY hgXY
    old new s t hEnd hOrd hTag G S
  let factor := ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ)) * ENNReal.ofReal (L * a₀)
  let cap := factor * (G ^ (m + 1) * ((if tag then ENNReal.ofReal q else 1) * S))
  refine (pinnedVacuumCutoff_zero_le_of_regularRows old new m F hκ τ tag tags u 0 cap ?_ ?_).trans_eq
    (zero_add cap)
  · dsimp only
    have hz (r : ℕ) (owner : Fin (m + 1) → Fin (r + 1)) (d : SourceRGVacuumColorDatum (r + 1))
        (h : ChannelIx d.family)
        (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
        (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}) (k : Fin (r + 1)) :
        let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, fun _ => .regular, .inl k⟩, z, x⟩
        let out := (item5VacuumRootedLabelEquiv d u).symm v
        Item5Observation.weightedVacuumRow old new 0 F κ τ tag tags
          (item5VacuumPinnedWord out.1) ⟨⟨r, d⟩, out.2⟩ = 0 := by
      intro v out
      exact weightedVacuumRow_initialPrimitiveChild_eq_zero X.toPrimitive Y.toPrimitive hX hY
        d u v k rfl F κ τ tag tags
    simp only [hz, Finset.sum_const_zero, tsum_zero, mul_zero, le_rfl]
  · let word : SourceWord := List.replicate (m + 1) default
    have hw : word.length = m + 1 := List.length_replicate
    let l (r : ℕ) (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1)) :=
      (item5AllocationSlots owner i).length
    let B r owner (a : Bool) i := if l r owner i = 0 then
        (if a then ENNReal.ofReal q else ENNReal.ofReal δ)
      else if a then 0 else ENNReal.ofReal Cend / ENNReal.ofReal (ρ ^ l r owner i)
    let E (r : ℕ) : (Fin word.length → Fin (r + 1)) ≃ (Fin (m + 1) → Fin (r + 1)) :=
      Equiv.arrowCongr (finCongr hw) (Equiv.refl _)
    have hlen r (o : Fin word.length → Fin (r + 1)) i : l r (E r o) i = (subword word o i).length := by
      let J : {a : Fin word.length // o a = i} ≃ {a : Fin (m + 1) // E r o a = i} :=
        (finCongr hw).subtypeEquivOfSubtype (p := fun a => E r o a = i)
      simpa only [l, Fintype.card_fin] using Fintype.card_congr
        (((item5AllocationSlotsEquiv (E r o) i).trans J.symm).trans (item5SubwordSlotEquiv word o i).symm)
    have hActivities r owner a i : B r owner a i ≤
        (if a then ENNReal.ofReal q else if l r owner i = 0 then ENNReal.ofReal δ else 1) *
        G ^ l r owner i := by
      by_cases hl : l r owner i = 0
      · simp [B, hl]
      · cases a
        · simp only [B, hl, ite_false, Bool.false_eq_true, one_mul, div_eq_mul_inv]
          have hG : G ^ l r owner i = ENNReal.ofReal (max 1 Cend ^ l r owner i) *
              (ENNReal.ofReal (ρ ^ l r owner i))⁻¹ := by
            unfold G
            rw [← ENNReal.ofReal_pow (by positivity), mul_pow, ENNReal.ofReal_mul (by positivity),
              inv_pow, ENNReal.ofReal_inv_of_pos (pow_pos hρ _)]
          rw [hG]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
            ((le_max_right ..).trans (le_self_pow₀ (le_max_left ..) hl))) _
        · simp [B, hl]
    have hnum := covarianceVacuumSeries_le_of_childActivities word (div_nonneg hc₁ hcΓ.le) hδ hδ₁ hsmall
      G (ENNReal.ofReal q) tag (fun r owner => B r (E r owner))
      (fun r owner a i => by simpa only [hlen] using hActivities r (E r owner) a i)
    refine le_trans (b := ∑' r : ℕ, ∑ owner : Fin (m + 1) → Fin (r + 1),
      ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)⁻¹ *
        ∏ i, ((l r owner i).factorial : ℝ)) *
      ENNReal.ofReal (L * a₀ * ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r)) *
      (if tag then ∑ p, ∏ i, B r owner (i == p) i else ∏ i, B r owner false i)) ?_ ?_
    · exact ENNReal.tsum_le_tsum fun r => Finset.sum_le_sum fun owner _ =>
        hcount X Y hX hY hYt word hw owner F tags tag u hκ hτ hb hρ hwide
          hc₁ hcΓ hM ha₀ hreserve hgX hgY hgXY hEnd hOrd hTag
    · refine le_trans (b := factor * (∑' r : ℕ, ∑ owner : Fin word.length → Fin (r + 1),
          ENNReal.ofReal ((word.length.factorial : ℝ)⁻¹ * ∏ i, ((subword word owner i).length.factorial : ℝ)) *
          ENNReal.ofReal ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r) *
          (if tag then ∑ p, ∏ i, B r (E r owner) (i == p) i else ∏ i, B r (E r owner) false i))) ?_
        (mul_le_mul_right (by simpa only [hw, S] using hnum) factor)
      apply le_of_eq
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro r
      rw [Finset.mul_sum]
      apply Fintype.sum_equiv (E r).symm
      intro owner
      rw [Equiv.apply_symm_apply]
      have hp : (∏ i, ((l r owner i).factorial : ℝ)) =
          ∏ i, ((subword word ((E r).symm owner) i).length.factorial : ℝ) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [← hlen, Equiv.apply_symm_apply]
      have hf : ((m + 1).factorial : ℝ) = (word.length.factorial : ℝ) :=
        congrArg (fun m : ℕ => (m.factorial : ℝ)) hw.symm
      rw [hf, hp, mul_assoc ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ)),
        ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),
        ENNReal.ofReal_mul (mul_nonneg hL.le ha₀)]
      unfold factor
      ring

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
