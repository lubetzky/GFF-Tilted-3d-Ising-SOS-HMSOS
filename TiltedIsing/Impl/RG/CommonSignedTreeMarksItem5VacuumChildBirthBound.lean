-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumChildBirthSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthComponentActivityBound
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedActivity

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchEstimate
import Mathlib.Tactic

/-! # The scalar local and ratio birth sum at all arities -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

open Item5BranchPlacementLabel
open Item5InputComponent (birthLocalSize)

/-- Bound the local and incoming-ratio part of a positive scalar birth
on its original weighted cutoff. Each tag is paid by its own child,
and the changed child uses the same primitive activity at every arity. -/
theorem weightedVacuumChildBirth_le_of_predecessorBounds {D : KernelChart} {m : ℕ}
    (P Q : Item5PrimitivePrefix D) (j : ℕ) (word : SourceWord) (hw : word.length = m + 1)
    (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) (u : Pt)
    {κ τ b c₁ cΓ M Cs a δ q G B₀ B : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 1 ≤ b) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
    (hM : 0 ≤ M) (hCs : 0 ≤ Cs) (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hq : 0 ≤ q)
    (hG : 0 ≤ G) (hB₀ : 0 ≤ B₀) (hB : 0 ≤ B) :
    let J := j + 1
    let X := P.replaceBefore Q J
    let Y := P.replaceBefore Q (J + 1)
    let H : Hist J := fun t => X.history t.val
    let K : Hist J := fun t => Y.history t.val
    let ζ := 1 + KernelChart.z H
    let ξ := 1 + KernelChart.z K
    let s := infraredScale D.shell J
    let t := infraredScale D.shell (J + 1)
    let keep (flag : Bool) (ts : List (Option ℕ)) := flag = true → ∃ p ∈ ts, p ∈ tags
    let w flag := Item5AddressFamily.allSegmentsWeight D τ (keep flag)
    let ordinary (flag : Bool) := if flag then q else δ
    let activity (flag : Bool) := if flag then q else 1
    let U := max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M)
    let C := (Item5InputComponent.all.card : ℝ) * (2 * (6 * b ^ 2 + 5 * b ^ 4) +
      2 * M * b ^ 2 * (1 + ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖))
    let V := max (C + 18 * B₀) (18 * B + inheritedSingletonConstant b 1)
    let L := max 1 (max V (B + inheritedSingletonConstant b Cs))
    let lam := c₁ / cΓ
    let S := ENNReal.ofReal ((max 1 lam) ^ (m + 2)) *
      ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 1) ^ (m + 3) * (1 / 2 : ℝ) ^ r)
    let row (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1)) (v : Item5VacuumRootedLabel d m) :=
      let out := (item5VacuumRootedLabelEquiv d u).symm v
      Item5Observation.weightedVacuumRow X Y J F κ τ tag tags
        (item5VacuumPinnedWord out.1) ⟨⟨r, d⟩, out.2⟩
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 → ‖ξ‖ ≤ 97 / 96 →
    4 * ((17 / 16 : ℝ) * (Real.sqrt (cΓ / ‖ζ‖) / b)) ≤ 1 / 2 →
    D.item5ShellControl J (X.paired J) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M →
    U * δ ≤ 1 → lam * (U * δ) ≤ 1 → birthLocalSize H K ≤ a →
    (∀ e v w, ‖Y.source J e v w - X.source J e v w‖ ≤ a * G) →
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ e v w, ‖Z.source J e v w‖ ≤ Cs * G) →
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ flag,
      keep flag [some J] → max ‖(Z.history J).1‖ ‖(Z.history J).2‖ ≤ ordinary flag) →
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ flag,
      Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z J F τ (keep flag)) κ b s s ≤
        ENNReal.ofReal (B₀ * ordinary flag)) →
    (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ flag o, o ≤ m →
      Env (item5RelativeOccurrenceRow (Z.addressRemainder J)
        (D.item5PositiveAddressTransport.remainder Z J o) F (w flag) κ b s s)
          (ENNReal.ofReal (activity flag * G ^ (o + 1) * B))) →
    ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1))) *
      (∑' r : ℕ, ∑' d : SourceRGVacuumColorDatum (r + 1),
        ∑ owner : Fin (m + 1) → Fin (r + 1), ∑ h : ChannelIx d.family,
        ∑' c : Fin (r + 1) → Item5InputComponent, ∑ k : Fin (r + 1), ∑' z, ∑' x,
          row r d ⟨owner, ⟨h, c, .inl k⟩, z, x⟩) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ)) *
        ((ENNReal.ofReal (G * L)) ^ (m + 1) *
          ((if tag then ENNReal.ofReal (U * q) else 1) * (ENNReal.ofReal (a * L) * S))) := by
  intro J X Y H K ζ ξ s t keep w ordinary activity U C V L lam S row
    hx hy hx' hy' hreserve hshell hUδ hsmall hchange hΔ hSource hlocal hOrd hEnv
  let l (r : ℕ) (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1)) :=
    (item5AllocationSlots owner i).length
  let side (r : ℕ) (k i : Fin (r + 1)) := if i < k then Y else X
  let pred r owner (_ : Fin (r + 1)) flag i :=
    ENNReal.ofReal (activity flag * G ^ l r owner i * B)
  let cap r owner (k i : Fin (r + 1)) flag :=
    ∑ c ∈ Item5InputComponent.all, birthChildComponentCap X Y j F κ τ b (M * s) (Cs * G) (a * G) M
      (keep flag) k i c (l r owner i) (pred r owner k flag i)
  have hU : 1 ≤ U := le_max_left _ _
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hL : 1 ≤ L := le_max_left _ _
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hV : V ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hB' : B + inheritedSingletonConstant b Cs ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hδ₁ : δ ≤ 1 :=
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hU hδ : δ ≤ U * δ).trans hUδ
  have hnorm (Z : Item5PrimitivePrefix D) (hZ : Z = X ∨ Z = Y) : ‖1 + (Z.history J).2‖ ≤ 2 := by
    rcases hZ with rfl | rfl
    · exact hx'.trans (by norm_num)
    · exact hy'.trans (by norm_num)
  have hside r k i : side r k i = X ∨ side r k i = Y := by unfold side; split <;> simp
  have hcap r owner k flag i : cap r owner k i flag ≤
      if i = k then ENNReal.ofReal (a * activity flag * G ^ l r owner i * V)
      else if l r owner i = 0 then ENNReal.ofReal (U * ordinary flag)
      else ENNReal.ofReal (activity flag * G ^ l r owner i * (B + inheritedSingletonConstant b Cs)) :=
    birthChildComponentCap_sum_le_activity_of_history X Y j F tags hb hM hCs ha hδ hq hG hB₀ hB
      k i (l r owner i) flag hUδ hchange hnorm hlocal hOrd
  have hcapFinite r owner k flag i : cap r owner k i flag < ⊤ := by
    refine (hcap r owner k flag i).trans_lt ?_
    split_ifs <;> exact ENNReal.ofReal_lt_top
  have hFinite r owner (k : Fin (r + 1)) (c : Fin (r + 1) → Item5InputComponent) flag i :
      birthChildComponentCap X Y j F κ τ b (M * s) (Cs * G) (a * G) M
        (keep flag) k i (c i) (l r owner i) (pred r owner k flag i) < ⊤ := by
    have hc : c i ∈ Item5InputComponent.all := by cases c i <;> simp [Item5InputComponent.all]
    exact (Finset.single_le_sum (f := fun c => birthChildComponentCap X Y j F κ τ b (M * s)
      (Cs * G) (a * G) M (keep flag) k i c (l r owner i) (pred r owner k flag i))
        (fun _ _ => zero_le) hc).trans_lt (hcapFinite r owner k flag i)
  have hReg r (k i : Fin (r + 1)) flag (hi : i ≠ k) :
      Item5OrdinaryRow.mass ((side r k i).inheritedOrdinaryRegularRows (side r k i) J F τ (keep flag) k i)
        κ b s s < ⊤ := by
    let Z := side r k i
    have he : Z.inheritedOrdinaryRegularRows Z J F τ (keep flag) k i =
        emptyBirthPredecessorRows Z J F τ (keep flag) := by
      funext p
      simp only [Item5PrimitivePrefix.inheritedOrdinaryRegularRows, emptyBirthPredecessorRows, hi, ite_false, ite_self]
    change Item5OrdinaryRow.mass (Z.inheritedOrdinaryRegularRows Z J F τ (keep flag) k i) κ b s s < ⊤
    rw [he]
    exact (hOrd Z (hside r k i) flag).trans_lt ENNReal.ofReal_lt_top
  have hTaylor r (k i : Fin (r + 1)) flag (hi : i ≠ k) (hD : D.loc = .taylor) :
      Item5OrdinaryRow.mass (fun v => (side r k i).inheritedTaylorChild (side r k i) J F τ
        (keep flag) k i (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤ := by
    let Z := side r k i
    change Item5OrdinaryRow.mass (fun v => Z.inheritedTaylorChild Z J F τ
      (keep flag) k i (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤
    rw [Z.inheritedTaylorChild_mass Z J F κ b τ (keep flag) k i]
    refine ENNReal.add_lt_top.mpr ⟨hReg r k i flag hi, ?_⟩
    split
    · let H : Hist J := fun u => (if i < k then Z else Z).history u.val
      have hζH : ‖1 + KernelChart.z H‖ ≤ 2 := by
        change ‖1 + ((if i < k then Z else Z).history J).2‖ ≤ 2
        rw [ite_self]
        exact hnorm Z (hside r k i)
      exact (D.item5TaylorOldLocal_joined_le hD H κ b hζH).trans_lt ENNReal.ofReal_lt_top
    · exact ENNReal.zero_lt_top
  have hlength r owner i : l r owner i ≤ m + 1 :=
    (Finset.single_le_sum (f := l r owner) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq
      (allocationLength_sum (m + 1) (r + 1) owner)
  have hK : ‖(Y.history J).1‖ ≤ 1 :=
    (le_max_left _ _).trans ((hlocal Y (.inr rfl) false (by simp [keep])).trans hδ₁)
  have hraw := weightedVacuumChildBirth_le_componentSeries_of_predecessors P Q j word hw F tags tag u
    hκ hτ (zero_lt_one.trans_le hb) hc₁ hcΓ hM pred hx hy hx' hreserve hshell hK hΔ
    (fun r k i => hSource (side r k i) (hside r k i))
    (fun flag => (hOrd X (.inl rfl) flag).trans_lt ENNReal.ofReal_lt_top)
    (fun r owner k flag i hi _ => hReg r k i flag hi)
    (fun r owner k flag i hi _ => hTaylor r k i flag hi)
    (fun r owner k flag i o ho => by
      intro Z
      have hZ : Z = X ∨ Z = Y := by unfold Z; split <;> first | exact .inl rfl | exact hside r k i
      have hn := hlength r owner i
      rw [show l r owner i = o + 1 from ho] at hn
      have hm : o ≤ m := Nat.le_of_succ_le_succ hn
      have h := hEnv Z hZ flag o hm
      simpa only [pred, show l r owner i = o + 1 from ho] using h)
    hFinite
  let g := ENNReal.ofReal G
  let K₀ := ENNReal.ofReal L
  let Q₀ := ENNReal.ofReal (U * q)
  let d := ENNReal.ofReal (a * L)
  let g' := ENNReal.ofReal (G * L)
  have hK₀ : 1 ≤ K₀ := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hL
  have hg' : g' = g * K₀ := ENNReal.ofReal_mul hG
  have hpow (n : ℕ) : g ^ n ≤ g' ^ n :=
    pow_le_pow_left' (by rw [hg']; exact le_mul_of_one_le_right' hK₀) n
  have hpowK (n : ℕ) (hn : n ≠ 0) : g ^ n * K₀ ≤ g' ^ n := by
    rw [hg', mul_pow]
    exact mul_le_mul_right (le_self_pow₀ hK₀ hn) _
  have hact flag : ENNReal.ofReal (activity flag) ≤ if flag then Q₀ else 1 := by
    cases flag
    · simp [activity]
    · change ENNReal.ofReal q ≤ ENNReal.ofReal (U * q)
      exact ENNReal.ofReal_le_ofReal (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hU hq)
  have hact₀ flag : 0 ≤ activity flag := by cases flag <;> simp [activity, hq]
  have hbound r owner k flag i : cap r owner k i flag ≤ (if i = k then d else 1) *
      (if flag then Q₀ else if i ≠ k ∧ l r owner i = 0 then ENNReal.ofReal (U * δ) else 1) *
      g' ^ l r owner i := by
    refine (hcap r owner k flag i).trans ?_
    by_cases hi : i = k
    · simp only [hi, ite_true, ne_eq, not_true_eq_false, false_and, ite_false]
      have haux : a * activity flag * G ^ l r owner k * V ≤
          (a * L) * activity flag * G ^ l r owner k := by
        calc
          _ ≤ a * activity flag * G ^ l r owner k * L :=
            mul_le_mul_of_nonneg_left hV (by positivity [hact₀ flag])
          _ = _ := by ring
      refine (ENNReal.ofReal_le_ofReal haux).trans ?_
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg ha hL₀) (hact₀ flag)),
        ENNReal.ofReal_mul (mul_nonneg ha hL₀), ENNReal.ofReal_pow hG]
      exact mul_le_mul' (mul_le_mul' le_rfl (hact flag)) (hpow _)
    · simp only [hi, ite_false, one_mul, ne_eq, not_false_eq_true, true_and]
      by_cases hz : l r owner i = 0
      · cases flag <;> simp [ordinary, Q₀, hz]
      · rw [ite_eq_right hz, ite_eq_right hz]
        have hcost : ENNReal.ofReal (B + inheritedSingletonConstant b Cs) ≤ K₀ := ENNReal.ofReal_le_ofReal hB'
        rw [ENNReal.ofReal_mul (mul_nonneg (hact₀ flag) (pow_nonneg hG _)),
          ENNReal.ofReal_mul (hact₀ flag), ENNReal.ofReal_pow hG, mul_assoc]
        exact mul_le_mul' (hact flag) ((mul_le_mul' le_rfl hcost).trans (hpowK _ hz))
  let E r := Equiv.arrowCongr (finCongr hw) (Equiv.refl (Fin (r + 1)))
  have hlen r (o : Fin word.length → Fin (r + 1)) i : l r (E r o) i = (subword word o i).length := by
    let T : {a : Fin word.length // o a = i} ≃ {a : Fin (m + 1) // E r o a = i} :=
      (finCongr hw).subtypeEquivOfSubtype (p := fun a => E r o a = i)
    simpa only [l, Fintype.card_fin] using Fintype.card_congr
      (((item5AllocationSlotsEquiv (E r o) i).trans T.symm).trans (item5SubwordSlotEquiv word o i).symm)
  have hseries := inheritedVacuumSeries_le_of_childActivities word (div_nonneg hc₁ hcΓ.le)
    (mul_nonneg hU₀ hδ) hUδ hsmall g' Q₀ d tag
    (fun r owner k flag i => cap r (E r owner) k i flag)
    (fun r owner k flag i => by simpa only [hlen] using hbound r (E r owner) k flag i)
  refine hraw.trans ?_
  let factor := ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ))
  let T r owner k := if tag then ∑ p, ∏ i, cap r owner k i (i == p) else ∏ i, cap r owner k i false
  have heq :
      (∑' r : ℕ, ∑ owner : Fin (m + 1) → Fin (r + 1), ∑ k : Fin (r + 1),
        ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)⁻¹ *
          ∏ i, ((l r owner i).factorial : ℝ)) *
        ENNReal.ofReal (lam ^ r * (1 / 2 : ℝ) ^ r) * T r owner k) =
      factor * (∑' r : ℕ, ∑ owner : Fin word.length → Fin (r + 1), ∑ k : Fin (r + 1),
        ENNReal.ofReal ((word.length.factorial : ℝ)⁻¹ * ∏ i, ((subword word owner i).length.factorial : ℝ)) *
        ENNReal.ofReal (lam ^ r * (1 / 2 : ℝ) ^ r) * T r (E r owner) k) := by
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro r
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (E r).symm _ _ fun owner => ?_
    rw [Equiv.apply_symm_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hp : (∏ i, ((l r owner i).factorial : ℝ)) =
        ∏ i, ((subword word ((E r).symm owner) i).length.factorial : ℝ) := by
      exact Finset.prod_congr rfl fun i _ => by rw [← hlen, Equiv.apply_symm_apply]
    rw [← hp, hw]
    let f := (2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ)
    let a := ((m + 1).factorial : ℝ)⁻¹
    let p := ∏ i, ((l r owner i).factorial : ℝ)
    let w := ENNReal.ofReal (lam ^ r * (1 / 2 : ℝ) ^ r)
    change ENNReal.ofReal (f * a * p) * w * T r owner k =
      ENNReal.ofReal f * (ENNReal.ofReal (a * p) * w * T r owner k)
    rw [mul_assoc f a p, ENNReal.ofReal_mul (by unfold f; positivity : 0 ≤ f)]
    ac_rfl
  rw [heq]
  exact mul_le_mul_right (by simpa only [hw, S, lam, Q₀, g', d, T, mul_assoc, Nat.add_assoc] using hseries) factor

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
