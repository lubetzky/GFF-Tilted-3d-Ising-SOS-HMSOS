-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryChronologicalMemory
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveMarkedMemoryStep
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveMarkedSeeds
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveSideAllDepth

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveMarkedMemory
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep
import Mathlib.Tactic

/-! # Shared predecessor bounds for the finite item 5 reads -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (inheritedSingletonConstant)

/-- Convert predecessor memory from the marked remainder to the next
readout's quarter-power memory. The factor two also covers a fresh
predecessor, when the earlier memory is one. -/
theorem predecessorMemory_le {j k : ℕ} (hk : k ≤ j) :
    memory (3 / 4) j k ≤ 2 * memory (1 / 4) (j + 1) k := by
  unfold memory
  rw [show (2 : ℝ) * 2 ^ (-(1 / 4 : ℝ) * ((j + 1 - k : ℕ) : ℝ)) =
      (2 : ℝ) ^ (1 + (-(1 / 4 : ℝ) * ((j + 1 - k : ℕ) : ℝ))) by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hn : j + 1 - k = j - k + 1 := by omega
  rw [hn, Nat.cast_add, Nat.cast_one]
  linarith only [Nat.cast_nonneg (α := ℝ) (j - k)]

/-- The actual unmarked and marked cutoff masses at a shared reserve,
with the primitive guards used by the scalar and singleton consumers. -/
@[expose] def Item5CommonPredecessorBounds (D : KernelChart)
    (κ₀ ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ : ℝ) (m : ℕ) (E ET S ST : ℝ) : Prop :=
  ∀ (P Q : Item5PrescribedExpansion D) (J : ℕ) (F : Item5Cutoff)
    (tags : Set (Option ℕ)) {δ q η aIn : ℝ} {a : ℕ → ℝ},
    0 ≤ δ → δ ≤ ε → 0 ≤ q → 0 ≤ η →
    P.Admissible κ₀ (2 * b) ρ Cend Cz Cs c₁ cΓ M δ η J →
    Q.Admissible κ₀ (2 * b) ρ Cend Cz Cs c₁ cΓ M δ η J →
    P.DifferenceBudget Q κ₀ (2 * b) ρ c₁ cΓ M η aIn a J →
    P.OrdinaryEndpointBudget κ₀ (2 * b) J tags q →
    Q.OrdinaryEndpointBudget κ₀ (2 * b) J tags q →
    ∀ (birth : Option ℕ) (j : ℕ), birth.getD 0 ≤ j → j ≤ J →
      let old := birth.elim P.toPrimitive (P.toPrimitive.replaceBefore Q.toPrimitive)
      let new := P.toPrimitive.replaceBefore Q.toPrimitive (birth.elim 0 Nat.succ)
      let s := infraredScale D.shell (j + 1)
      let T := D.item5PositiveAddressTransport
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
      let t := infraredScale D.shell j
      let w (tag : Bool) := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
      let activity (tag : Bool) := if tag then q else 1
      let ordinary (A : Item5RemainderSlot → Item5AddressFamily) (r : ℝ) (tag : Bool) :=
        Item5OrdinaryRow.mass (fun p => (A p.slot).cutoffMass F (w tag)) κ b r r
      let U₀ := B₀ + D.item5OrdinaryBranchLocalConstant b M
      let components := (Item5InputComponent.all.card : ℝ)
      let U := max 1 (max U₀ (components * U₀))
      ∀ tag : Bool,
        Env (item5RelativeOccurrenceRow (old.addressRemainderChange new (j + 1))
          (T.marked old new (j + 1) m) F (w tag) κ b s s)
          (ENNReal.ofReal ((if tag then ET * q else E) * ((2 : ℝ) ^ (η * (j + 1 : ℕ))) ^ (m + 1) *
            (birth.elim aIn a * memory (3 / 4) j (birth.getD 0)))) ∧
        ordinary (old.addressRemainderChange new (j + 1)) s tag ≤
          ENNReal.ofReal (B₀ * activity tag * (birth.elim aIn a * memory (1 / 4) (j + 1) (birth.getD 0))) ∧
        (∀ Z : Item5PrimitivePrefix D, Z = old ∨ Z = new →
          ordinary (Z.addressRemainder j) t tag ≤ ENNReal.ofReal (B₀ * (if tag then q else δ)) ∧
          Env (item5RelativeOccurrenceRow (Z.addressRemainder j) (T.remainder Z j m) F (w tag) κ b t t)
            (ENNReal.ofReal (activity tag * ((2 : ℝ) ^ (η * (j : ℝ))) ^ (m + 1) * (if tag then ST else S)))) ∧
        δ ≤ 1 ∧ Cz * δ ^ 2 ≤ 1 / 96 ∧ Cz * δ ^ 2 ≤ δ ∧
        U * δ ≤ 1 ∧ c₁ / cΓ * (U * δ) ≤ 1 ∧
        components * δ ≤ 1 ∧ c₁ / cΓ * (components * δ) ≤ 1

/-- Choose one reserve for the ordinary, one-sided sourced, and marked
sourced predecessor bounds. Each chronological pair carries its own
cutoff masses at those weights. The ordinary cap and smallness precede
the source order. -/
theorem sourceRemainder_commonPredecessors_of_admissible (D : KernelChart)
    {c₁ cΓ Cz M ρ Cend Cs κ₀ ℓ : ℝ}
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hCz : 0 ≤ Cz) (hM : 0 ≤ M)
    (hρ : 0 < ρ) (hCend : 0 ≤ Cend) (hCs : 0 ≤ Cs) (hκ₀ : 0 < κ₀)
    (hℓ₀ : 0 < ℓ) (hℓ : ℓ ≤ 1 / 192) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) :
    ∃ κ τ b ε B₀ : ℝ, 0 < κ ∧ 0 < τ ∧ 12 * κ + 12 * τ ≤ κ₀ ∧ 8 ≤ b ∧ 0 < ε ∧
      1 ≤ B₀ ∧ 4 * (Real.sqrt cΓ / b) ≤ 9 / 100 ∧
      ∀ m : ℕ, ∃ E ET : ℝ, 0 < E ∧ 0 < ET ∧ ∃ S ST : ℝ, 0 ≤ S ∧ 0 ≤ ST ∧
        Item5CommonPredecessorBounds D κ₀ ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ m E ET S ST := by
  obtain ⟨capO, hcapO, hOrd⟩ := ordinaryChronologicalMemory_at_weights_of_admissible D h₁ hΓ hCz hM hValid
  obtain ⟨capS, hcapS, hSide⟩ :=
    sourceRemainder_sideEnv_allDepth_of_ordinaryCutoff D (Cend := Cend) h₁.le hΓ hM hρ hCs hValid
  obtain ⟨capM, hcapM, hStep⟩ := sourceRemainder_markedMemory_step_of_predecessors D
  obtain ⟨capB, hcapB, hSeed⟩ := sourceRemainder_markedSeeds_of_admissible D
  let κ := min (κ₀ / 32) (min capO (min capS (min capM capB)))
  let τ := κ
  have hκ : 0 < κ := lt_min (by positivity) (lt_min hcapO (lt_min hcapS (lt_min hcapM hcapB)))
  have hκ₁ : κ ≤ κ₀ / 32 := min_le_left ..
  have hτ : 0 < τ := hκ
  have hspace : 12 * κ + 12 * τ ≤ κ₀ := by unfold τ; linarith only [hκ₁, hκ₀]
  have hwide : κ + 12 * τ ≤ κ₀ := by linarith only [hspace, hκ.le]
  have hrate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κ₀ := by
    have hh : Real.sqrt (Real.sqrt 2) ≤ (2 : ℝ) :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num, (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩⟩
    exact (mul_le_mul_of_nonneg_left hh (add_nonneg hκ.le hτ.le)).trans
      (by unfold τ; linarith only [hκ₁, hκ₀])
  have hκ' : κ ≤ min capO (min capS (min capM capB)) := min_le_right ..
  obtain ⟨TO, hTO, hOrd⟩ := hOrd κ hκ (hκ'.trans (min_le_left ..))
  have hk' := hκ'.trans (min_le_right capO _)
  obtain ⟨TS, hTS, hSide⟩ := hSide κ hκ (hk'.trans (min_le_left ..))
  obtain ⟨TM, hTM, hStep⟩ := hStep κ hκ ((hk'.trans (min_le_right ..)).trans (min_le_left ..))
  have hSeed := @hSeed κ hκ ((hk'.trans (min_le_right ..)).trans (min_le_right ..))
  let A := max TO (max TS TM)
  have hA : 0 < A := hTO.trans_le (le_max_left ..)
  let gap := (2 : ℝ) ^ (-(3 / 4 : ℝ)) - (2 : ℝ) ^ (-(15 / 16 : ℝ))
  have hgap : 0 < gap := sub_pos.mpr
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num))
  let c := item5SourceUnaryCost cΓ 1
  have hc : 0 ≤ c := item5SourceUnaryCost_nonneg hΓ.le
  let b := max 8 (max (400 / 9 * Real.sqrt cΓ) (Real.sqrt (8 * A * c / gap)))
  have hb₈ : 8 ≤ b := le_max_left ..
  have hb : 1 ≤ b := (by norm_num : (1 : ℝ) ≤ 8).trans hb₈
  have hb₀ := zero_lt_one.trans_le hb
  have hbb : b ≤ 2 * b := by linarith only [hb₀]
  have hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100 := by
    have hl : 400 / 9 * Real.sqrt cΓ ≤ b := (le_max_left ..).trans (le_max_right ..)
    rw [← mul_div_assoc, div_le_iff₀ hb₀]
    linarith only [hl]
  have hUnary : A * item5SourceUnaryCost cΓ b ≤ gap / 8 := by
    have hb' : Real.sqrt (8 * A * c / gap) ≤ b :=
      (le_max_right ..).trans (le_max_right ..)
    have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb' 2
    rw [Real.sq_sqrt (by positivity), div_le_iff₀ hgap] at hp
    have hc' : item5SourceUnaryCost cΓ b = c / b ^ 2 := by
      simp [c, item5SourceUnaryCost]
    rw [hc', ← mul_div_assoc, div_le_iff₀ (pow_pos hb₀ 2)]
    linarith only [hp]
  have hCu := item5SourceUnaryCost_nonneg (b := b) hΓ.le
  obtain ⟨BO, εO, CO, CT, hBO, hεO, hεO₁, hCO, hCT, hOrd⟩ := hOrd b hb hdegree
    ((mul_le_mul_of_nonneg_right (le_max_left TO _) hCu).trans hUnary)
  let B₀ := max BO (max (2 * CO) (2 * CT))
  have hCO₂ : 2 * CO ≤ B₀ := (le_max_left ..).trans (le_max_right ..)
  have hCT₂ : 2 * CT ≤ B₀ := (le_max_right ..).trans (le_max_right ..)
  have hCO₀ : CO ≤ B₀ := (le_mul_of_one_le_left hCO.le one_le_two).trans hCO₂
  have hB₀ : 1 ≤ B₀ := hBO.trans (le_max_left ..)
  let lam := c₁ / cΓ
  have hlam := div_pos h₁ hΓ
  let U₀ := B₀ + D.item5OrdinaryBranchLocalConstant b M
  let U := max 1 U₀
  have hU : 0 < U := zero_lt_one.trans_le (le_max_left ..)
  let components := (Item5InputComponent.all.card : ℝ)
  let UB := max U (max components (max 1 (components * (B₀ + D.item5OrdinaryBranchLocalConstant b M))))
  have hUB : 0 < UB := hU.trans_le (le_max_left ..)
  let Cb := max 1 (2 * lam * U ^ 2)
  have hCb : 0 < Cb := zero_lt_one.trans_le (le_max_left ..)
  let β := min (1 / 96 : ℝ) (1 - (2 : ℝ) ^ (-(2 * ℓ)))
  have hβ : 0 < β := lt_min (by norm_num)
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
  let ε := min εO (min (min (1 / UB) (1 / (lam * UB)))
    (min (gap / (4 * A * Cb)) (β / (Cz + 1))))
  have hε : 0 < ε := by unfold ε; positivity
  have hεO' : ε ≤ εO := min_le_left ..
  have hεU : ε ≤ min (1 / UB) (1 / (lam * UB)) :=
    (min_le_right ..).trans (min_le_left ..)
  have hεCb : ε ≤ gap / (4 * A * Cb) :=
    (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hεβ : ε ≤ β / (Cz + 1) :=
    (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  have hdiag {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ ε) :
      A * (item5SourceUnaryCost cΓ b + Cb * δ) ≤ gap / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * A * Cb)).mp (hδ'.trans hεCb)
    rw [mul_add]
    nlinarith only [h, hUnary, hgap.le]
  have hcontraction : item5SideDiagonal TS cΓ b lam U ε < 1 := by
    have h := hdiag hε.le le_rfl
    have he : TS * (item5SourceUnaryCost cΓ b + 2 * lam * U ^ 2 * ε) ≤ gap / 2 := calc
      _ ≤ A * (item5SourceUnaryCost cΓ b + 2 * lam * U ^ 2 * ε) :=
        mul_le_mul_of_nonneg_right ((le_max_left TS TM).trans (le_max_right ..)) (by positivity)
      _ ≤ _ := (mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right ..) hε.le) _) hA.le).trans h
    have hd : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    unfold item5SideDiagonal
    linarith only [he, hd, hgap, show gap = (2 : ℝ) ^ (-(3 / 4 : ℝ)) -
      (2 : ℝ) ^ (-(15 / 16 : ℝ)) from rfl]
  have Side := hSide hb (zero_le_one.trans hB₀) hdegree hcontraction
  let B (tag : Bool) (u : ℕ) := if tag then (Side u).choose_spec.choose else (Side u).choose
  have hB tag u : 0 ≤ B tag u := by
    cases tag
    · exact (Side u).choose_spec.choose_spec.1
    · exact (Side u).choose_spec.choose_spec.2.1
  refine ⟨κ, τ, b, ε, B₀, hκ, hτ, hspace, hb₈, hε, hB₀, hdegree, ?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    let V (tag : Bool) (u : ℕ) :=
      if hu : u < m then
        if tag then (ih u hu).choose_spec.choose else (ih u hu).choose
      else 0
    have hV₀ tag u : 0 ≤ V tag u := by
      by_cases hu : u < m
      · cases tag
        · simpa only [V, dite_eq_left hu, Bool.false_eq_true, ite_false] using (ih u hu).choose_spec.choose_spec.1.le
        · simpa only [V, dite_eq_left hu, ite_true] using (ih u hu).choose_spec.choose_spec.2.1.le
      · change 0 ≤ V tag u
        rw [show V tag u = 0 from dite_eq_right hu]
    let mass (u : ℕ) := B false u + B true u + V false u + V true u
    let Bmax := 1 + ∑ u ∈ Finset.range (m + 1), mass u
    have hmass u : 0 ≤ mass u :=
      add_nonneg (add_nonneg (add_nonneg (hB false u) (hB true u)) (hV₀ false u)) (hV₀ true u)
    have hBmax : 1 ≤ Bmax :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun u _ => hmass u)
    have hMassBound u (hu : u ≤ m) : mass u ≤ Bmax :=
      (Finset.single_le_sum (fun i _ => hmass i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hu))).trans
        (le_add_of_nonneg_left zero_le_one)
    have hBBound tag u (hu : u ≤ m) : B tag u ≤ Bmax := by
      have h := hMassBound u hu
      cases tag <;> unfold mass at h <;> linarith only [h, hB false u, hB true u, hV₀ false u, hV₀ true u]
    have hVBound tag u (hu : u ≤ m) : V tag u ≤ Bmax := by
      have h := hMassBound u hu
      cases tag <;> unfold mass at h <;> linarith only [h, hB false u, hB true u, hV₀ false u, hV₀ true u]
    let S := inheritedSingletonConstant b Cs
    have hS : 0 ≤ S := by unfold S inheritedSingletonConstant; positivity
    let K := Bmax + S + B₀ + CT
    have hK : 1 ≤ K := by unfold K; linarith only [hBmax, hS, hB₀, hCT.le]
    have hKB tag u (hu : u ≤ m) : B tag u + (if tag then 0 else S) ≤ K := by
      have h := hBBound tag u hu
      cases tag <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
        unfold K <;> linarith only [h, hS, hB₀, hCT.le]
    have hKV tag u (hu : u < m) : V tag u ≤ K := by
      unfold K
      linarith only [hVBound tag u hu.le, hS, hB₀, hCT.le]
    let L := ((ENNReal.ofReal K) ^ (m + 3) * item5SourceAllocationCount lam m).toReal + 1
    have hL : 0 ≤ L := add_nonneg ENNReal.toReal_nonneg zero_le_one
    obtain ⟨Seed, hSeed₀, hSeed⟩ := hSeed hb h₁.le hΓ hM hρ hCend hCs (zero_le_one.trans hB₀)
      hdegree m Bmax (zero_le_one.trans hBmax)
    let E := max Seed (2 * TM * L / gap)
    let ET := max Seed (2 * TM * (Cb * E + U * L) / gap)
    have hE : 0 < E := hSeed₀.trans_le (le_max_left ..)
    have hET : 0 < ET := hSeed₀.trans_le (le_max_left ..)
    refine ⟨E, ET, hE, hET, B false m, B true m, hB false m, hB true m, ?_⟩
    intro P Q J F tags δ q η aIn a hδ hδ' hq hη hP hQ hDiff hPT hQT birth j hbj hj old new s T keep
      t weight flagActivity ordinary U₀' components' U' tag
    -- The chronological cutoffs and their one-sided envelopes are fixed throughout
    -- the depth induction.
    let act := birth.elim aIn a
    let d (n : ℕ) := act * memory (3 / 4) n (birth.getD 0)
    let g (n : ℕ) := (2 : ℝ) ^ (η * (n : ℝ))
    let activity (a : Bool) : ℝ := if a then q else 1
    let cap (a : Bool) := if a then ET else E
    let w a := Item5AddressFamily.allSegmentsWeight D τ (keep a)
    let Row (Z : Item5PrimitivePrefix D) (n u : ℕ) (a : Bool) :=
      let t := infraredScale D.shell n
      item5RelativeOccurrenceRow (Z.addressRemainder n) (T.remainder Z n u) F (w a) κ b t t
    let Marked (n u : ℕ) (a : Bool) :=
      let t := infraredScale D.shell (n + 1)
      item5RelativeOccurrenceRow (old.addressRemainderChange new (n + 1))
        (T.marked old new (n + 1) u) F (w a) κ b t t
    let target (n : ℕ) (a : Bool) := cap a * activity a * g (n + 1) ^ (m + 1) * d n
    have hact a : 0 ≤ activity a := by cases a <;> simp [activity, hq]
    have hcap a : 0 ≤ cap a := by cases a <;> simp [cap, hE.le, hET.le]
    have ha : 0 ≤ act := by
      cases birth with
      | none => exact hDiff.1
      | some k => exact (hDiff.2.2.2 k (hbj.trans hj)).1
    have hd n : 0 ≤ d n := by unfold d memory; positivity
    have hg n : 0 ≤ g n := by unfold g; positivity
    have hgStep n : g n ≤ g (n + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.le_succ n) hη)
    have hδεO := hδ'.trans hεO'
    have hδ₁ := hδεO.trans hεO₁
    have hz : Cz * δ ^ 2 ≤ β := by
      have h := (le_div_iff₀ (by positivity : 0 < Cz + 1)).mp (hδ'.trans hεβ)
      have hh : Cz * δ ≤ β := by nlinarith only [h, hδ]
      rw [pow_two, ← mul_assoc]
      exact (mul_le_mul hh hδ₁ hδ hβ.le).trans_eq (mul_one _)
    have hz₁ := hz.trans (min_le_left .. : β ≤ 1 / 96)
    have hzℓ := hz.trans (min_le_right .. : β ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)))
    have hzδ : Cz * δ ^ 2 ≤ δ := by
      have h := (le_div_iff₀ (by positivity : 0 < Cz + 1)).mp (hδ'.trans hεβ)
      have hh : Cz * δ ≤ 1 := by nlinarith only [h, hδ, show β ≤ 1 / 96 from min_le_left ..]
      rw [pow_two, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hh hδ).trans_eq (one_mul _)
    have hUBδ : UB * δ ≤ 1 :=
      (mul_comm δ UB) ▸ (le_div_iff₀ hUB).mp (hδ'.trans (hεU.trans (min_le_left ..)))
    have hUBLam : lam * (UB * δ) ≤ 1 := calc
      _ = δ * (lam * UB) := by ring
      _ ≤ 1 := (le_div_iff₀ (mul_pos hlam hUB)).mp (hδ'.trans (hεU.trans (min_le_right ..)))
    have hguard {U' : ℝ} (hU' : U' ≤ UB) : U' * δ ≤ 1 ∧ lam * (U' * δ) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hU' hδ
      exact ⟨h.trans hUBδ, (mul_le_mul_of_nonneg_left h hlam.le).trans hUBLam⟩
    obtain ⟨hUδ, hULam⟩ := hguard (show U ≤ UB from le_max_left ..)
    obtain ⟨hSeedδ, hSeedLam⟩ := hguard (le_max_right U _)
    obtain ⟨hOld, hCursors, hMark⟩ := hOrd P Q J F tags hτ.le hwide hrate hbb hδ hδεO hq
      hP hQ hDiff hPT hQT
    have sideFor (R : Item5PrescribedExpansion D) (hR : R.Admissible κ₀ (2 * b) ρ Cend Cz Cs c₁ cΓ M δ η J)
        (hRT : R.OrdinaryEndpointBudget κ₀ (2 * b) J tags q)
        (hR₀ : ∀ n ≤ J, ∀ a' : Bool, let t := infraredScale D.shell n
          Item5OrdinaryRow.mass (fun r => (R.toPrimitive.addressRemainder n r.slot).cutoffMass F (w a'))
            κ b t t ≤ ENNReal.ofReal (BO * (if a' then q else δ)))
        (n u : ℕ) (hn : n ≤ J + 1) (a' : Bool) :
        Env (Row R.toPrimitive n u a') (ENNReal.ofReal (activity a' * g n ^ (u + 1) * B a' u)) := by
      have h := (Side u).choose_spec.choose_spec.2.2 R hR tags hRT
        hτ.le hwide hrate hbb hδ hδ' hq hη hz₁ hzδ hℓ₀ hℓ hzℓ hUδ hULam F ?_ n hn a'
      · cases a' <;> simpa only [Row, activity, g, B, w, keep, Bool.false_eq_true, false_implies,
          true_implies, ite_true, ite_false] using h
      · intro v hv a'
        have ha' : 0 ≤ (if a' then q else δ : ℝ) := by cases a' <;> simp [hδ, hq]
        have h := (hR₀ v hv a').trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (show BO ≤ B₀ from le_max_left ..) ha'))
        cases a' <;> simpa only [w, keep, Bool.false_eq_true, false_implies, true_implies,
          ite_true, ite_false] using h
    have cursorSide k (n u : ℕ) (hn : n ≤ J + 1) (a' : Bool) :
        Env (Row (P.toPrimitive.replaceBefore Q.toPrimitive k) n u a')
          (ENNReal.ofReal (activity a' * g n ^ (u + 1) * B a' u)) := by
      let R := P.replaceBefore Q k
      have he : R.toPrimitive = P.toPrimitive.replaceBefore Q.toPrimitive k := toPrimitive_replaceBefore P Q k
      have h := sideFor R (admissible_replaceBefore hP hQ k) (ordinaryEndpointBudget_replaceBefore hPT hQT k)
        (fun v hv a' => he.symm ▸ hCursors k v (Nat.le_succ_of_le hv) a') n u hn a'
      rwa [he] at h
    have bothSide (Z : Item5PrimitivePrefix D) (hZ : Z = old ∨ Z = new) (n u : ℕ)
        (hn : n ≤ J + 1) (a' : Bool) :
        Env (Row Z n u a') (ENNReal.ofReal (activity a' * g n ^ (u + 1) * B a' u)) := by
      rcases hZ with rfl | rfl
      · cases birth with
        | none => exact sideFor P hP hPT (fun v hv a' => hOld v (Nat.le_succ_of_le hv) a') n u hn a'
        | some k => exact cursorSide k n u hn a'
      · exact cursorSide (birth.elim 0 Nat.succ) n u hn a'
    have bothOrd (Z : Item5PrimitivePrefix D) (hZ : Z = old ∨ Z = new) (n : ℕ)
        (hn : n ≤ J + 1) (a' : Bool) :
        let t := infraredScale D.shell n
        Item5OrdinaryRow.mass (fun r => (Z.addressRemainder n r.slot).cutoffMass F (w a')) κ b t t ≤
          ENNReal.ofReal (B₀ * (if a' then q else δ)) := by
      have h : 0 ≤ (if a' then q else δ : ℝ) := by cases a' <;> simp [hδ, hq]
      apply le_trans _ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left BO (max (2 * CO) (2 * CT))) h))
      rcases hZ with rfl | rfl
      · cases birth with
        | none => exact hOld n hn a'
        | some k => exact hCursors k n hn a'
      · exact hCursors (birth.elim 0 Nat.succ) n hn a'
    let good (n : ℕ) := ∀ a' : Bool, Env (Marked n m a') (ENNReal.ofReal (target n a'))
    have markAt : ∀ n, birth.getD 0 ≤ n → n ≤ J → good n := by
      have initial (a' : Bool) : Env (Marked (birth.getD 0) m a')
          (ENNReal.ofReal (target (birth.getD 0) a')) := by
        let k := birth.getD 0
        have hkJ : k ≤ J := hbj.trans hj
        have hseed := hSeed P Q J F tags hτ.le hwide hrate hbb hδ hq hz₁ hzδ hSeedδ hSeedLam hP hQ
          hDiff hPT hQT birth hkJ (hValid k) (fun _ Z hZ a' => bothOrd Z hZ k (Nat.le_succ_of_le hkJ) a')
          (fun Z hZ a' u hu => (bothSide Z hZ k u (Nat.le_succ_of_le hkJ) a').of_le
            (fun _ _ => le_rfl) (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (hBBound a' u hu) (mul_nonneg (hact a') (pow_nonneg (hg k) _))))) a'
        refine hseed.of_le (fun _ _ => le_rfl) (ENNReal.ofReal_le_ofReal ?_)
        have he : Seed ≤ cap a' := by cases a' <;> exact le_max_left ..
        have hm : memory (3 / 4) k k = 1 := by simp [memory]
        change Seed * activity a' * g k ^ (m + 1) * act ≤ cap a' * activity a' * g (k + 1) ^ (m + 1) * d k
        rw [show d k = act by unfold d; rw [show birth.getD 0 = k from rfl, hm, mul_one]]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_right he (hact a'))
            (pow_le_pow_left₀ (hg k) (hgStep k) _) (pow_nonneg (hg k) _)
            (mul_nonneg (hcap a') (hact a'))) ha
      refine from_birth (P := good) initial ?_
      intro n hk hnJ hin
      have step : good (n + 1) := by
        have hbirth (k : ℕ) (he : birth = some k) : k < n + 1 := by
          simpa only [he, Option.getD] using Nat.lt_succ_of_le hk
        have hdiag' : TM * (item5SourceUnaryCost cΓ b + Cb * δ) ≤ gap / 2 :=
          (mul_le_mul_of_nonneg_right ((le_max_right TS TM).trans (le_max_right ..))
            (by positivity)).trans (hdiag hδ hδ')
        have hplain : TM * ((item5SourceUnaryCost cΓ b + Cb * δ) * E + L) ≤ gap * E := by
          have h := (div_le_iff₀ hgap).mp (show 2 * TM * L / gap ≤ E from le_max_right ..)
          have hh := mul_le_mul_of_nonneg_right hdiag' hE.le
          nlinarith only [h, hh]
        have htagged : TM * ((item5SourceUnaryCost cΓ b + Cb * δ) * ET + Cb * E + U * L) ≤
            gap * ET := by
          have h := (div_le_iff₀ hgap).mp (show 2 * TM * (Cb * E + U * L) / gap ≤ ET from le_max_right ..)
          have hh := mul_le_mul_of_nonneg_right hdiag' hET.le
          nlinarith only [h, hh]
        have hlower (u : ℕ) (hu : u < m) (a' : Bool) :
            Env (Marked n u a') (ENNReal.ofReal (V a' u * activity a' * g (n + 1) ^ (u + 1) * d n)) := by
          have h := ((ih u hu).choose_spec.choose_spec.2.2.choose_spec.choose_spec.2.2 P Q J F tags
            hδ hδ' hq hη hP hQ hDiff hPT hQT birth n hk (Nat.le_of_succ_le hnJ) a').1
          cases a' <;> simpa only [Marked, V, dite_eq_left hu, activity, Bool.false_eq_true, ite_false,
            ite_true, mul_one, w, keep, false_implies, true_implies, old, new, T, g, d, act] using h
        have hinputs (a' : Bool) (u : ℕ) (hu : u ≤ m) :
            Env (Marked n u a') (ENNReal.ofReal (d n * activity a' * g (n + 1) ^ (u + 1) *
              (if u = m then cap a' else V a' u))) := by
          rcases lt_or_eq_of_le hu with h | rfl
          · refine (hlower u h a').of_le (fun _ _ => le_rfl) (le_of_eq (congrArg ENNReal.ofReal ?_))
            rw [ite_eq_right h.ne]
            ring
          · refine (hin a').of_le (fun _ _ => le_rfl) (le_of_eq (congrArg ENNReal.ofReal ?_))
            rw [ite_eq_left rfl]
            unfold target
            ring
        have hout := hStep P Q (m := m) hP hQ hτ.le hrate hb h₁.le hΓ hM hCs hδ hq (hd n)
          (zero_le_one.trans hB₀) hE.le hET.le hz₁ hzδ hℓ₀ hℓ hzℓ hdegree tags hPT F n hnJ
          (hValid (n + 1)) birth hbirth B V (fun a' u _ => hB a' u) hK
          (by unfold K; linarith only [hBmax, hS, hCT.le])
          (by unfold K; linarith only [hBmax, hS, hB₀]) hKB hKV hUδ hULam hplain htagged
          (fun Z hZ a' => bothOrd Z hZ (n + 1) (Nat.le_succ_of_le hnJ) a')
          (fun a' => by
            have h := hMark birth n hk (Nat.le_of_succ_le hnJ) a'
            refine h.trans (ENNReal.ofReal_le_ofReal ?_)
            cases a'
            · change CO * act * memory (3 / 4) n (birth.getD 0) ≤ d n * 1 * B₀
              rw [mul_one, show CO * act * memory (3 / 4) n (birth.getD 0) = d n * CO by unfold d; ring]
              exact mul_le_mul_of_nonneg_left hCO₀ (hd n)
            · change CT * q * act * memory (3 / 4) n (birth.getD 0) ≤ d n * q * CT
              apply le_of_eq
              unfold d
              ring)
          (fun Z hZ a' u _ => bothSide Z hZ (n + 1) u (Nat.le_succ_of_le hnJ) a') hinputs
        intro a'
        refine (hout a').of_le (fun _ _ => le_rfl) (ENNReal.ofReal_le_ofReal ?_)
        have hmem : d (n + 1) = (2 : ℝ) ^ (-(3 / 4 : ℝ)) * d n := by
          have hk' : n + 1 - birth.getD 0 = (n - birth.getD 0) + 1 := by omega
          unfold d memory
          rw [hk', Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.rpow_add (by norm_num)]
          ring
        change (2 : ℝ) ^ (-(3 / 4 : ℝ)) * cap a' * activity a' * g (n + 1) ^ (m + 1) * d n ≤ _
        rw [show target (n + 1) a' = cap a' * activity a' * g (n + 2) ^ (m + 1) * d (n + 1) from rfl, hmem]
        calc
          _ = cap a' * activity a' * g (n + 1) ^ (m + 1) * ((2 : ℝ) ^ (-(3 / 4 : ℝ)) * d n) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hg (n + 1)) (hgStep (n + 1)) _)
              (mul_nonneg (hcap a') (hact a'))) (mul_nonneg (by positivity) (hd n))
      exact step
    refine ⟨?_, ?_, ?_, hδ₁, hz₁, hzδ, ?_⟩
    · have h := markAt j hbj hj tag
      cases tag <;> simpa only [Marked, weight, w, target, cap, activity, g, d, act, Bool.false_eq_true,
        ite_false, ite_true, mul_one] using h
    · let D' := act * memory (1 / 4) (j + 1) (birth.getD 0)
      have hD : 0 ≤ D' := mul_nonneg ha (by unfold memory; positivity)
      have hd' : d j ≤ 2 * D' := by
        unfold d D'
        rw [mul_left_comm 2]
        exact mul_le_mul_of_nonneg_left (predecessorMemory_le hbj) ha
      have h := hMark birth j hbj hj tag
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      cases tag
      · change CO * act * memory (3 / 4) j (birth.getD 0) ≤ B₀ * 1 * D'
        rw [mul_one, mul_assoc]
        exact (mul_le_mul_of_nonneg_left hd' hCO.le).trans
          ((by ring : CO * (2 * D') = (2 * CO) * D').le.trans
            (mul_le_mul_of_nonneg_right hCO₂ hD))
      · change CT * q * act * memory (3 / 4) j (birth.getD 0) ≤ B₀ * q * D'
        calc
          _ = (CT * q) * d j := by unfold d; ring
          _ ≤ (CT * q) * (2 * D') := mul_le_mul_of_nonneg_left hd' (mul_nonneg hCT.le hq)
          _ = (2 * CT) * (q * D') := by ring
          _ ≤ B₀ * (q * D') := mul_le_mul_of_nonneg_right hCT₂ (mul_nonneg hq hD)
          _ = _ := (mul_assoc _ _ _).symm
    · intro Z hZ
      refine ⟨bothOrd Z hZ j (Nat.le_succ_of_le hj) tag, ?_⟩
      cases tag <;> exact bothSide Z hZ j m (Nat.le_succ_of_le hj) _
    · have hU' : U' ≤ UB := by
        change max 1 (max U₀ (components * U₀)) ≤ UB
        have hU₀ : U₀ ≤ U := le_max_right ..
        refine max_le ((le_max_left 1 U₀).trans (le_max_left ..)) ?_
        exact max_le (hU₀.trans (le_max_left ..)) ((le_max_right _ _).trans
            ((le_max_right _ _).trans (le_max_right ..)))
      obtain ⟨ha, hb⟩ := hguard hU'
      obtain ⟨hc, hd⟩ := hguard ((le_max_left components _).trans (le_max_right U _))
      exact ⟨ha, hb, hc, hd⟩

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
