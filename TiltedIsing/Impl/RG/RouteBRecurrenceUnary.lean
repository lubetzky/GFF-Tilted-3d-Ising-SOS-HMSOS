-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceSplit
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedUnaryCutoff
import all TiltedIsing.Impl.RG.RouteBFieldGrouped
import TiltedIsing.Impl.RG.RouteBTestedCarryUnits
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryCutoffMap
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedUnaryCutoff
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryCutoffEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthRequestMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveAddressParity
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent
import Mathlib.Tactic

/-! # Ordered source tests on inherited and untouched unary rows -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

open Item5PrimitivePrefix

private theorem testedRelativeOccurrenceSum_eq_cutoff
    {D : KernelChart} {m : ℕ}
    (U : Item5RemainderSlot → Item5AddressFamily)
    (pull : ∀ (u : Pt) (r : Item5RelativeSourceSlot m),
      (U (r.atAnchor 0)).Ix ≃ (U (r.atAnchor u)).Ix)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff) (τ : ℝ)
    {κ b s : ℝ} (hs : 0 < s) (hb : 0 ≤ b)
    (hOdd : ∀ (e : Fin (m + 1) → CoefficientRgEdge) n (l : Fin n → JetLeg) (x : Fin n → Pt),
      ¬ Even n → (U ⟨List.ofFn e, n, l, x⟩).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) = 0) :
    (∑' (u : Pt) (a : Σ r : Item5RelativeSourceSlot m, (U (r.atAnchor 0)).Ix),
      item5RelativeOccurrenceRow U pull F
        (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s s u a *
          packet9RelativeSourceTest A u a.1) =
      ENNReal.ofReal (s ^ ((m + 1 : ℕ) - 2 : ℝ)) *
        packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ (fun _ => True) U) A κ b s := by
  let test (e : SourceWord) : ENNReal := if h : e.length = m + 1 then
    ∏ i : Fin (m + 1), ‖A i (e.get (Fin.cast h.symm i))‖ₑ else 0
  have htest (e : Fin (m + 1) → CoefficientRgEdge) : test (List.ofFn e) = ∏ i, ‖A i (e i)‖ₑ := by
    unfold test
    rw [dite_eq_left List.length_ofFn]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [List.get_ofFn]
    rfl
  rw [← packet9_testedCoverMass_eq_relativeCutoff F τ (fun _ => True) U A test hs hb htest hOdd]
  refine tsum_congr fun u => ?_
  rw [ENNReal.tsum_sigma']
  refine tsum_congr fun r => ?_
  have ht : test (r.atAnchor u).word = packet9RelativeSourceTest A u r := htest _
  rw [ht]
  let R := U (r.atAnchor u)
  let W := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
  let f := Item5RemainderSlot.trimOccurrenceMass R F W (r.weight κ b s s u)
  let a := packet9RelativeSourceTest A u r
  change (∑' i, f (pull u r i) * a) = a * (r.weight κ b s s u * R.cutoffMass F W)
  calc
    _ = ∑' i, f i * a := (pull u r).tsum_eq (fun i => f i * a)
    _ = _ := by rw [ENNReal.tsum_mul_right, tsum_trimOccurrenceMass_eq, mul_comm a]

private theorem testedInheritedUnary_fibres
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (hh : X.history j = Y.history j) (hΓ : X.source j = Y.source j)
    (hg : (X.paired j).value = (Y.paired j).value)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b : ℝ) (tests : Fin (m + 1) → CoefficientRgEdge → ℂ) :
    let A := X.sourceWickAddresses Y j true
    let R := X.addressRemainderChange Y j
    let T := D.item5PositiveAddressTransport
    let s := infraredScale D.shell j
    ∃ map : Item5PositiveUnaryExteriorIndex m R →
        Option (Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix),
      ∀ u a, item5RelativeOccurrenceRow A (T.wick X Y j true m) F w κ b s
          (infraredScale D.shell (j + 1)) u a * packet9RelativeSourceTest tests u a.1 ≤
        ∑' v : {v // map v = some a}, (v.val.1.1.datum.external.factorial : ENNReal)⁻¹ *
          Item5PositiveUnaryColumnIndex.row (j := j) (fun k => X.history k.val)
            (X.source j) (X.paired j) (T.marked X Y j m) F w κ b s u v.val.1 *
            packet9RelativeSourceTest tests u v.val.1.predecessor.1 := by
  classical
  intro A R T s
  let pr := fun (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family) =>
    (X.exists_unaryProjection_of_current Y j hh hΓ hg k h).choose
  have hpr := fun (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family) =>
    (X.exists_unaryProjection_of_current Y j hh hΓ hg k h).choose_spec
  let rel (c : Item5PositiveUnaryExteriorIndex m R) (a : unaryOriginalIx X Y j m) : Prop :=
    ∃ (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family)
      (v : unaryLabelChild X Y j k h) (i : (R (k.predecessor.atAnchor 0)).Ix),
      k.column i = c ∧ pr k h v = some i ∧ unaryOriginal X Y j k h v = a
  have unique : ∀ {c a b}, rel c a → rel c b → a = b := by
    rintro c a b ⟨k, h, v, i, hcol, hv, ha⟩ ⟨k', h', v', i', hcol', hv', hb⟩
    have hki : (⟨k, i⟩ : Σ l : Item5PositiveUnaryLabel m, (R (l.predecessor.atAnchor 0)).Ix) =
        ⟨k', i'⟩ :=
      Item5PositiveUnaryLabel.column_injective (hcol.trans hcol'.symm)
    have hk := (Sigma.mk.inj hki).1
    subst k'
    have hi := eq_of_heq (Sigma.mk.inj hki).2
    subst i'
    have hc : h = h' := (unaryChannel_subsingleton _).allEq _ _
    subst h'
    obtain ⟨v₀, _, huv⟩ := (hpr k h).1 i
    have hvv := (huv v hv).trans (huv v' hv').symm
    exact ha.symm.trans ((congrArg (unaryOriginal X Y j k h) hvv).trans hb)
  apply exists_fibre_bound_of_relation rel
    (fun u a => unaryOriginalRow X Y j m F w κ b u a * packet9RelativeSourceTest tests u a.1)
    (fun u v => unaryExteriorRow X Y j m F w κ b u v *
      packet9RelativeSourceTest tests u v.1.predecessor.1) unique
  intro u a
  rcases X.unaryOriginal_cover_of_current Y j m hh hΓ hg F w κ b u a with hz | ⟨k, h, v, rfl⟩
  · exact Or.inl (by rw [hz, zero_mul])
  · have hle := (hpr k h).2 u v F w κ b
    let weight (i : (R (k.predecessor.atAnchor 0)).Ix) :=
      Item5PositiveUnaryColumnIndex.row (j := j) (fun l => X.history l.val)
        (X.source j) (X.paired j) (T.marked X Y j m) F w κ b s u (k.column i).1
    change _ ≤ (k.color.datum.external.factorial : ENNReal)⁻¹ * (pr k h v).elim 0 weight at hle
    cases hv : pr k h v with
    | none =>
      left
      rw [hv, Option.elim, mul_zero] at hle
      rw [le_antisymm hle zero_le, zero_mul]
    | some i =>
      right
      refine ⟨k.column i, ⟨k, h, v, i, rfl, hv, rfl⟩, ?_⟩
      rw [hv] at hle
      unfold packet9RelativeSourceTest
      exact mul_le_mul_left hle _

private theorem testedUntouchedUnary_fibres
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j m : ℕ)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b : ℝ) (tests : Fin (m + 1) → CoefficientRgEdge → ℂ) :
    let A := X.unchangedWickAddresses j true
    let R := X.addressRemainder j
    let T := D.item5PositiveAddressTransport
    let s := infraredScale D.shell j
    ∃ map : Item5PositiveUnaryExteriorIndex m R →
        Option (Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix),
      ∀ u a, item5RelativeOccurrenceRow A (X.unchangedWickTransport j m) F w κ b s
          (infraredScale D.shell (j + 1)) u a * packet9RelativeSourceTest tests u a.1 ≤
        ∑' v : {v // map v = some a}, (v.val.1.1.datum.external.factorial : ENNReal)⁻¹ *
          Item5PositiveUnaryColumnIndex.row (j := j) (fun k => X.history k.val)
            (X.source j) (X.paired j) (T.remainder X j m) F w κ b s u v.val.1 *
            packet9RelativeSourceTest tests u v.val.1.predecessor.1 := by
  intro A R T s
  let embed := fun (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family) =>
    (X.exists_untouchedProjection j k h).choose
  have hEmbed := fun (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family) =>
    (X.exists_untouchedProjection j k h).choose_spec
  let rel (c : Item5PositiveUnaryExteriorIndex m R) (a : untouchedOriginalIx X j m) : Prop :=
    ∃ (k : Item5PositiveUnaryLabel m) (h : ChannelIx k.color.datum.family)
      (i : (R (k.predecessor.atAnchor 0)).Ix),
      k.column i = c ∧ X.untouchedOriginal j k h (embed k h i) = a
  have unique : ∀ {c a b}, rel c a → rel c b → a = b := by
    rintro c a b ⟨k, h, i, hc, ha⟩ ⟨k', h', i', hc', hb⟩
    have hki : (⟨k, i⟩ : Σ l : Item5PositiveUnaryLabel m, (R (l.predecessor.atAnchor 0)).Ix) =
        ⟨k', i'⟩ :=
      Item5PositiveUnaryLabel.column_injective (hc.trans hc'.symm)
    have hk := (Sigma.mk.inj hki).1
    subst k'
    have hi := eq_of_heq (Sigma.mk.inj hki).2
    subst i'
    have hh : h = h' := (unaryChannel_subsingleton _).allEq _ _
    subst h'
    exact ha.symm.trans hb
  apply exists_fibre_bound_of_relation rel
    (fun u a => X.untouchedOriginalRow j m F w κ b u a * packet9RelativeSourceTest tests u a.1)
    (fun u v => X.untouchedExteriorRow j m F w κ b u v *
      packet9RelativeSourceTest tests u v.1.predecessor.1) unique
  intro u a
  rcases X.untouchedOriginal_cover j m F w κ b u a with hz | ⟨k, h, v, rfl⟩
  · exact Or.inl (by rw [hz, zero_mul])
  · rcases hEmbed k h u v F w κ b with hz | ⟨i, hv, hi⟩
    · exact Or.inl (by rw [hz, zero_mul])
    · refine Or.inr ⟨k.column i, ⟨k, h, i, rfl, congrArg (X.untouchedOriginal j k h) hv.symm⟩, ?_⟩
      unfold packet9RelativeSourceTest
      exact mul_le_mul_left hi _

private theorem testedUnary_mass_le
    {D : KernelChart} {m j : ℕ} (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) {g : JetKernelOneStepPairingData D.p}
    {κ b c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hΓ : 0 ≤ cΓ)
    (hζ : 1 + KernelChart.z H ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖1 + KernelChart.z H‖) + Real.sqrt cΓ / b ≤ 4 / 5)
    (S : JetKernelTreeShellControl g κ (infraredScale D.shell j) c₁ (‖1 + KernelChart.z H‖ * cΓ))
    (R U : Item5RemainderSlot → Item5AddressFamily)
    (pullR : ∀ (u : Pt) (r : Item5RelativeSourceSlot m),
      (R (r.atAnchor 0)).Ix ≃ (R (r.atAnchor u)).Ix)
    (pullU : ∀ (u : Pt) (r : Item5RelativeSourceSlot m),
      (U (r.atAnchor 0)).Ix ≃ (U (r.atAnchor u)).Ix)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff) (τ : ℝ)
    (hOdd : ∀ (e : Fin (m + 1) → CoefficientRgEdge) n (l : Fin n → JetLeg) (x : Fin n → Pt),
      ¬ Even n → (R ⟨List.ofFn e, n, l, x⟩).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) = 0) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let w := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    let K := packet9RemainderCutoffKernel D F τ (fun _ => True)
    (∃ map : Item5PositiveUnaryExteriorIndex m R →
        Option (Σ r : Item5RelativeSourceSlot m, (U (r.atAnchor 0)).Ix),
      ∀ u a, item5RelativeOccurrenceRow U pullU F w κ b s t u a *
          packet9RelativeSourceTest A u a.1 ≤
        ∑' v : {v // map v = some a}, (v.val.1.1.datum.external.factorial : ENNReal)⁻¹ *
          Item5PositiveUnaryColumnIndex.row H Γ g pullR F w κ b s u v.val.1 *
          packet9RelativeSourceTest A u v.val.1.predecessor.1) →
    packet9TestedPositiveCoverMass (K U) A κ b t ≤
      ENNReal.ofReal (jetKernelOneStepSelfConstant * cΓ / b ^ 2) *
        packet9TestedPositiveCoverMass (K R) A κ b s := by
  intro s t w K hfibres
  obtain ⟨map, hmap⟩ := hfibres
  let I (u : Pt) (a : Σ r : Item5RelativeSourceSlot m, (R (r.atAnchor 0)).Ix) :=
    item5RelativeOccurrenceRow R pullR F w κ b s s u a * packet9RelativeSourceTest A u a.1
  let W (u : Pt) (o : Item5PositiveUnaryColumnIndex m R) :=
    Item5PositiveUnaryColumnIndex.row H Γ g pullR F w κ b s u o *
      packet9RelativeSourceTest A u o.predecessor.1
  let O (u : Pt) (a : Σ r : Item5RelativeSourceSlot m, (U (r.atAnchor 0)).Ix) :=
    item5RelativeOccurrenceRow U pullU F w κ b s t u a * packet9RelativeSourceTest A u a.1
  let c := ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 1) * (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2))
  have hcount (u : Pt) : (∑' a, O u a) ≤ c * ∑' a, I u a := by
    have hI : Env (fun (_ : Pt) => I u) (∑' a, I u a) := ⟨I u, fun _ _ => le_rfl, le_rfl⟩
    have hW : Env (fun (_ : Pt) => W u) (c * ∑' a, I u a) := by
      apply item5_positiveUnaryColumn_env_of_le hI _ hb hΓ hreserve
      intro _ o
      have h := Item5PositiveUnaryColumnIndex.row_le H Γ S hκ hb hζ pullR F w u o
      have h' := mul_le_mul_left h (packet9RelativeSourceTest A u o.predecessor.1)
      by_cases hm : o.1.datum.mask 0 (o.2.2.1 ∘ Fin.cast (o.1.datum.length 0))
      · simpa only [ite_eq_left hm, I, W, mul_assoc, Item5PositiveUnaryColumnIndex.predecessor] using h'
      · simpa only [ite_eq_right hm, zero_mul, W] using h'
    have hO : Env (fun (_ : Pt) => O u) (c * ∑' a, I u a) := by
      apply (item5_positiveUnaryExterior_env hW).of_partialFibres map
      intro _ a
      simpa only [mul_assoc, W, O] using hmap u a
    exact hO.tsum_le u
  have hs : 0 < s := S.scale_pos
  have ht : t = s / 2 := infraredScale_succ D.shell j
  have ht₀ : 0 < t := by rw [ht]; exact half_pos hs
  refine (packet9_testedPositiveCoverMass_le_relativeOccurrences U pullU A F κ b τ ht₀ hb.le).trans ?_
  let p := (2 - ((m + 1 : ℕ) : ℝ))
  let price := ENNReal.ofReal (t ^ p)
  have hm : (∑' u : Pt, ∑' a, item5RelativeOccurrenceRow U pullU F w κ b t t u a *
      packet9RelativeSourceTest A u a.1) ≤ c * (∑' u : Pt, ∑' a, I u a) := by
    calc
      _ ≤ ∑' u : Pt, c * ∑' a, I u a := by
        refine ENNReal.tsum_le_tsum fun u => (ENNReal.tsum_le_tsum fun a => ?_).trans (hcount u)
        simpa only [O, ht] using mul_le_mul_left
          (packet9_relativeOccurrenceRow_halve_le U pullU F w hκ hb.le hs u a)
          (packet9RelativeSourceTest A u a.1)
      _ = _ := ENNReal.tsum_mul_left
  change price * _ ≤ _
  refine (mul_le_mul_right hm price).trans_eq ?_
  have hinput := testedRelativeOccurrenceSum_eq_cutoff R pullR A F τ (κ := κ) hs hb.le hOdd
  have hp : ((m + 1 : ℕ) : ℝ) - 2 = -p := by unfold p; ring
  rw [hp] at hinput
  change (∑' u : Pt, ∑' a, I u a) = _ at hinput
  rw [hinput, ← mul_assoc, ← mul_assoc]
  apply congrArg (· * _)
  have hpow : t ^ p * ((2 : ℝ)⁻¹) ^ (m + 1) * s ^ (-p) = 1 / 4 := by
    rw [ht, Real.div_rpow hs.le (by norm_num), ← Real.rpow_natCast,
      Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ = (s ^ p * s ^ (-p)) * ((2 : ℝ) ^ (-p) * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero, one_mul,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show -p + -((m + 1 : ℕ) : ℝ) = -2 by
            unfold p; ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
        norm_num
  have hSelf : 0 ≤ jetKernelOneStepSelfConstant :=
    le_trans (by positivity) (jetKernelOneStep_le_self_constant 0)
  have hcoef : 0 ≤ (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2) := by positivity
  unfold price c
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht₀.le _),
    ← ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  calc
    _ = (t ^ p * ((2 : ℝ)⁻¹) ^ (m + 1) * s ^ (-p)) *
      (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2) := by ring
    _ = _ := by rw [hpow]; ring

/-- An inherited unary contraction keeps the ordered source tests on
its marked predecessor. The two engineering powers leave a quarter
of the relative column-count constant. -/
theorem packet9_testedInheritedUnary_le
    {D : KernelChart} {m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (hX : SourceLaw X.initial) (hY : SourceLaw Y.initial)
    (hh : X.history j = Y.history j) (hΓ : X.source j = Y.source j) (hg : X.paired j = Y.paired j)
    (F : Item5Cutoff) (τ : ℝ) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ b c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    {g : JetKernelOneStepPairingData D.p}
    (S : JetKernelTreeShellControl g κ (infraredScale D.shell j) c₁ cΓ)
    (hp : X.paired j = rescalePairing g (1 + (X.history j).2))
    (hζ : 1 + (X.history j).2 ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖1 + (X.history j).2‖) + Real.sqrt cΓ / b ≤ 4 / 5) :
    let K := packet9RemainderCutoffKernel D F τ (fun _ => True)
    packet9TestedPositiveCoverMass (K (X.sourceWickAddresses Y j true))
      A κ b (infraredScale D.shell (j + 1)) ≤
    ENNReal.ofReal (jetKernelOneStepSelfConstant * cΓ / b ^ 2) *
      packet9TestedPositiveCoverMass (K (X.addressRemainderChange Y j)) A κ b (infraredScale D.shell j) := by
  intro K
  let H : Hist j := fun k => X.history k.val
  have S' : JetKernelTreeShellControl (X.paired j) κ (infraredScale D.shell j)
      (‖1 + KernelChart.z H‖ * c₁) (‖1 + KernelChart.z H‖ * cΓ) := by
    rw [hp]
    exact rescalePairing_shellControl S (1 + (X.history j).2) ‖1 + (X.history j).2‖
      (norm_pos_iff.mpr hζ) le_rfl
  let T := D.item5PositiveAddressTransport
  refine testedUnary_mass_le H (X.source j) hκ hb S.gram_pos.le hζ hreserve S'
    _ _ (T.marked X Y j m) (T.wick X Y j true m) A F τ ?_ ?_
  · intro e n l x hn
    rw [List.ofFn_succ]
    exact X.addressRemainderChange_positive_cutoffMass_eq_zero_of_odd Y hX hY j _ _ n l x hn F _
  · exact testedInheritedUnary_fibres X Y j m hh hΓ (congrArg JetKernelOneStepPairingData.value hg)
      F _ κ b A

/-- The untouched unary contraction pays the same normalized
degree constant against the unmarked incoming tested mass. -/
theorem packet9_testedUntouchedUnary_le
    {D : KernelChart} {m : ℕ} (X : Item5PrimitivePrefix D) (j : ℕ)
    (hX : SourceLaw X.initial) (F : Item5Cutoff) (τ : ℝ) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ b c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    {g : JetKernelOneStepPairingData D.p}
    (S : JetKernelTreeShellControl g κ (infraredScale D.shell j) c₁ cΓ)
    (hp : X.paired j = rescalePairing g (1 + (X.history j).2))
    (hζ : 1 + (X.history j).2 ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖1 + (X.history j).2‖) + Real.sqrt cΓ / b ≤ 4 / 5) :
    let K := packet9RemainderCutoffKernel D F τ (fun _ => True)
    packet9TestedPositiveCoverMass (K (X.unchangedWickAddresses j true))
      A κ b (infraredScale D.shell (j + 1)) ≤
    ENNReal.ofReal (jetKernelOneStepSelfConstant * cΓ / b ^ 2) *
      packet9TestedPositiveCoverMass (K (X.addressRemainder j)) A κ b (infraredScale D.shell j) := by
  intro K
  let H : Hist j := fun k => X.history k.val
  have S' : JetKernelTreeShellControl (X.paired j) κ (infraredScale D.shell j)
      (‖1 + KernelChart.z H‖ * c₁) (‖1 + KernelChart.z H‖ * cΓ) := by
    rw [hp]
    exact rescalePairing_shellControl S (1 + (X.history j).2) ‖1 + (X.history j).2‖
      (norm_pos_iff.mpr hζ) le_rfl
  let T := D.item5PositiveAddressTransport
  refine testedUnary_mass_le H (X.source j) hκ hb S.gram_pos.le hζ hreserve S'
    _ _ (T.remainder X j m) (X.unchangedWickTransport j m) A F τ ?_ ?_
  · intro e n l x hn
    rw [List.ofFn_succ]
    exact X.addressRemainder_positive_cutoffMass_eq_zero_of_odd hX j _ _ n l x hn F _
  · exact testedUntouchedUnary_fibres X j m F _ κ b A

/-- Summing all inherited unary switches pays the tested chronological
incoming mass once. Every switch uses the reference current pairing. -/
theorem packet9_testedInheritedUnary_sum_le
    {G : KernelChart} {m : ℕ} (Y P : Item5PrescribedExpansion G)
    (hY : SourceLaw Y.toPrimitive.initial) (hP : SourceLaw P.toPrimitive.initial)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff) (j : ℕ)
    {κ b τ c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    (S : JetKernelTreeShellControl (P.oldPair (j + 1)) κ (infraredScale G.shell (j + 1)) c₁ cΓ)
    (hζ : 1 + (P.history (j + 1)).2 ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖1 + (P.history (j + 1)).2‖) + Real.sqrt cΓ / b ≤ 4 / 5) :
    let X := P.toPrimitive
    let Z := Y.toPrimitive
    let left (u : Option (Fin (j + 1))) := u.elim X (fun t => X.replaceBefore Z t.val)
    let right (u : Option (Fin (j + 1))) := X.replaceBefore Z (u.elim 0 (fun t => t.val + 1))
    let K := packet9RemainderCutoffKernel G F τ (fun _ => True)
    (∑ u, packet9TestedPositiveCoverMass (K ((left u).sourceWickAddresses (right u) (j + 1) true))
      A κ b (infraredScale G.shell (j + 2))) ≤
    ENNReal.ofReal (jetKernelOneStepSelfConstant * cΓ / b ^ 2) *
      packet9RouteBTailIncomingMass Y P A F κ b τ (j + 1) none := by
  intro X Z left right K
  rw [packet9RouteBTailIncomingMass_marked_eq_sum Y P A F hb.le, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  let birth := u.map Fin.val
  have hbirth : ∀ k, birth = some k → k < j + 1 := by
    intro k hk
    cases u with
    | none => simp [birth] at hk
    | some t =>
      have ht : t.val = k := Option.some.inj hk
      exact ht ▸ t.isLt
  have hcurrent : (left u).history (j + 1) = (right u).history (j + 1) ∧
      (left u).source (j + 1) = (right u).source (j + 1) ∧
      (left u).paired (j + 1) = (right u).paired (j + 1) := by
    cases u <;> exact X.inheritedCursors_current Z (j + 1) birth hbirth
  have hleft : SourceLaw (left u).initial := by cases u <;> assumption
  have hright : SourceLaw (right u).initial := by cases u <;> exact hY
  have hh : (left u).history (j + 1) = P.history (j + 1) := by
    cases u with
    | none => rfl
    | some t =>
      exact ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt t.isLt))
  have hp : (left u).paired (j + 1) = rescalePairing (P.oldPair (j + 1))
      (1 + ((left u).history (j + 1)).2) := by
    rw [hh]
    cases u with
    | none => rfl
    | some t =>
      exact ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt t.isLt))
  have h := packet9_testedInheritedUnary_le (left u) (right u) (j + 1) hleft hright
    hcurrent.1 hcurrent.2.1 hcurrent.2.2 F τ A hκ hb S hp (hh.symm ▸ hζ) (hh.symm ▸ hreserve)
  cases u <;> exact h

end TiltedIsing.Impl.RG.Weak51
end
