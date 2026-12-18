-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveProfileTrim
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitOrdinaryAddresses
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitSourceLaw

import Mathlib.Tactic

/-! # One-sided fixed-edge unit envelopes at every depth -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (inheritedSingletonConstant)

/-- The one-sided unit envelope on the original cutoff follows from the
ordinary cutoff bound. The tagged and untagged constants are fixed before
the unit's birth shell, the prefix, and the cutoff. -/
theorem unitSourceRemainder_profileEnv_allDepth_of_ordinaryCutoff
    (D : KernelChart) {c₁ cΓ M : ℝ}
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
    ∃ C : ℝ, 0 < C ∧
    ∀ {b B₀ ε : ℝ}, 1 ≤ b → 0 ≤ B₀ →
      4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
      let lam := c₁ / cΓ
      let U := max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M)
      item5SideDiagonal C cΓ b lam U ε < (2 : ℝ) ^ (-(1 / 4 : ℝ)) →
      ∃ B BT : ℝ, 0 ≤ B ∧ 0 ≤ BT ∧
        ∀ (P : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
          {κWide τ bWide ρ Cend Cz Cs δ η q ℓ : ℝ} {J : ℕ},
          P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
          ∀ (tags : Set (Option ℕ)), P.OrdinaryEndpointBudget κWide bWide J tags q →
          0 ≤ τ → κ + 12 * τ ≤ κWide → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
          b ≤ bWide → 0 ≤ δ → δ ≤ ε → 0 ≤ q →
          Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
          0 < ℓ → ℓ ≤ 1 / 192 → Cz * δ ^ 2 ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)) →
          U * δ ≤ 1 → lam * (U * δ) ≤ 1 →
          let X := P.toPrimitive.withUnitSource k e v w
          let keep (tag : Bool) : List (Option ℕ) → Prop :=
            if tag then fun ts => ∃ a ∈ ts, a ∈ tags else fun _ => True
          let weight tag := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
          let activity (tag : Bool) := if tag then q else 1
          ∀ F : Item5Cutoff,
          (∀ n ≤ J, ∀ tag, let s := infraredScale D.shell n
            Item5OrdinaryRow.mass
              (fun r => (P.toPrimitive.addressRemainder n r.slot).cutoffMass F (weight tag))
              κ b s s ≤ ENNReal.ofReal (B₀ * (if tag then q else δ))) →
          ∀ n ≤ J + 1, ∀ tag, let s := infraredScale D.shell n
            Env (item5RelativeOccurrenceRow (X.addressRemainder n)
              (D.item5PositiveAddressTransport.remainder X n 0) F (weight tag) κ b s s)
              (ENNReal.ofReal (activity tag * item5UnitProfile k n * (if tag then BT else B))) := by
  obtain ⟨capSeed, hcapSeed, seeds⟩ := unitSourceRemainder_seedEnv_of_admissible D hc₁ hcΓ hM
  obtain ⟨capStep, hcapStep, step⟩ := sourceRemainder_profileEnv_step_of_admissible D
  refine ⟨min capSeed capStep, lt_min hcapSeed hcapStep, fun κ hκ hcap => ?_⟩
  obtain ⟨C, hC, step⟩ := step κ hκ (hcap.trans (min_le_right ..))
  refine ⟨C, hC, ?_⟩
  intro b B₀ ε hb hB₀ hdegree lam U hcontract
  obtain ⟨seed, hseed, seeds⟩ := seeds κ hκ (hcap.trans (min_le_left ..)) b hb hdegree
  let decay := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  let diagonal := item5SideDiagonal C cΓ b lam U ε
  let cross := C * (2 * lam * U)
  let L := ((ENNReal.ofReal 1) ^ (0 + 3 : ℕ) * item5SourceAllocationCount lam 0).toReal
  let force := item5SideForcing C lam U b 1 L
  have hgap : 0 < decay - diagonal := sub_pos.mpr hcontract
  have hlam : 0 ≤ lam := div_nonneg hc₁ hcΓ.le
  have hU : 1 ≤ U := le_max_left _ _
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  let B := max seed (force / (decay - diagonal))
  let BT := max seed ((cross * B + force) / (decay - diagonal))
  have hB : 0 ≤ B := hseed.le.trans (le_max_left ..)
  have hBT : 0 ≤ BT := hseed.le.trans (le_max_left ..)
  have hcB : diagonal * B + force ≤ decay * B := by
    have h := (div_le_iff₀ hgap).mp (show force / (decay - diagonal) ≤ B from le_max_right ..)
    linarith only [h, show B * (decay - diagonal) = decay * B - diagonal * B by ring]
  have hcBT : diagonal * BT + cross * B + force ≤ decay * BT := by
    have h := (div_le_iff₀ hgap).mp (show (cross * B + force) / (decay - diagonal) ≤ BT from le_max_right ..)
    linarith only [h, show BT * (decay - diagonal) = decay * BT - diagonal * BT by ring]
  refine ⟨B, BT, hB, hBT, ?_⟩
  intro P k e v w κWide τ bWide ρ Cend Cz Cs δ η q ℓ J hP tags hTags hτ hwide hrate hbb
    hδ hδε hq hsmall hzδ hℓ₀ hℓ hℓsmall hUδ hLamδ X keep weight activity F hOrd
  let budget (a : Bool) (_ : ℕ) := if a then BT else B
  have hBudget a u : 0 ≤ budget a u := by cases a <;> assumption
  have hact (a : Bool) : 0 ≤ activity a := by cases a <;> simp [activity, hq]
  have hprofile n : 0 ≤ item5UnitProfile k n := by
    unfold item5UnitProfile memory
    split <;> positivity
  have hδ₁ : δ ≤ 1 := (le_mul_of_one_le_left hδ hU).trans hUδ
  have hδsmall : lam * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hδ hU) hlam).trans hLamδ
  have hDiag : item5SideDiagonal C cΓ b lam U δ ≤ diagonal := by
    change item5SideDiagonal C cΓ b lam U δ ≤ item5SideDiagonal C cΓ b lam U ε
    unfold item5SideDiagonal
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hδε (show 0 ≤ 2 * lam * U ^ 2 by positivity))) hC.le)
  have hseedDepth n (hn : n ≤ 1) a :
      let s := infraredScale D.shell n
      Env (item5RelativeOccurrenceRow (X.addressRemainder n)
        (D.item5PositiveAddressTransport.remainder X n 0) F (weight a) κ b s s)
        (ENNReal.ofReal (activity a * item5UnitProfile k n * budget a 0)) := by
    intro s
    have h := seeds P k e v w F tags (hValid 0) hτ hwide hrate hbb
      hδ hδ₁ hq hδsmall hP hTags n hn a
    refine h.of_le (fun _ _ => le_rfl) (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (by cases a <;> exact le_max_left ..)
      (mul_nonneg (hact a) (hprofile n))
  intro n
  induction n with
  | zero => exact fun _ a => hseedDepth 0 (by omega) a
  | succ n ih =>
    intro hn a
    cases n with
    | zero => exact hseedDepth 1 le_rfl a
    | succ j =>
      have hj : j + 1 ≤ J := by omega
      have hOrdX tag :
          let s := infraredScale D.shell (j + 1)
          Item5OrdinaryRow.mass
            (fun r => (X.addressRemainder (j + 1) r.slot).cutoffMass F (weight tag)) κ b s s ≤
              ENNReal.ofReal (B₀ * (if tag then q else δ)) := by
        intro s
        have he : (fun r : Item5OrdinaryRow => (X.addressRemainder (j + 1) r.slot).cutoffMass F (weight tag)) =
            fun r => (P.toPrimitive.addressRemainder (j + 1) r.slot).cutoffMass F (weight tag) := by
          funext r
          rw [P.toPrimitive.withUnitSource_addressRemainder_nil (j + 1) k e v w r.slot rfl]
        rw [he]
        exact hOrd (j + 1) hj tag
      have hP' : P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J := hP
      have hNext := step P X (Cprofile := 1) (m := 0) rfl rfl
        (P.toPrimitive.withUnitSource_initial_law k e v w) hP' tags hTags
        hτ hrate hb hc₁ hcΓ hM zero_le_one hδ hq hB₀ hsmall hzδ hdegree hℓ₀ hℓ hℓsmall
        F j hj (hValid (j + 1)) (item5UnitProfile k (j + 1)) (hprofile (j + 1))
        (fun f v' w' => by simpa only [one_mul] using
          P.toPrimitive.withUnitSource_source_norm_le_profile k (j + 1) e f v w v' w')
        budget 1 le_rfl (fun tag u _ => hBudget tag u) (fun _ u hu => (Nat.not_lt_zero u hu).elim)
        hUδ hLamδ hOrdX (fun u hu tag => by
          have he := Nat.eq_zero_of_le_zero hu
          subst u
          simpa only [zero_add, pow_one] using ih (by omega) tag) a
      refine hNext.of_le (fun _ _ => le_rfl) (ENNReal.ofReal_le_ofReal ?_)
      have hNextCap : item5SideDiagonal C cΓ b lam U δ * budget a 0 +
          (if a then cross * B else 0) + force ≤ decay * budget a 0 := by
        have h := mul_le_mul_of_nonneg_right hDiag (hBudget a 0)
        cases a
        · exact (add_le_add (add_le_add h le_rfl) le_rfl).trans
            (by simpa only [Bool.false_eq_true, ite_false, add_zero, budget] using hcB)
        · exact (add_le_add (add_le_add h le_rfl) le_rfl).trans hcBT
      have hRec : decay * item5UnitProfile k (j + 1) ≤ item5UnitProfile k (j + 2) := by
        rw [item5UnitProfile_succ k (j + 1)]
        exact le_add_of_nonneg_right (by split <;> norm_num)
      simp only [zero_add, pow_one]
      calc
        _ ≤ activity a * item5UnitProfile k (j + 1) * (decay * budget a 0) :=
          mul_le_mul_of_nonneg_left hNextCap (mul_nonneg (hact a) (hprofile _))
        _ = activity a * (decay * item5UnitProfile k (j + 1)) * budget a 0 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRec (hact a)) (hBudget a 0)

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
