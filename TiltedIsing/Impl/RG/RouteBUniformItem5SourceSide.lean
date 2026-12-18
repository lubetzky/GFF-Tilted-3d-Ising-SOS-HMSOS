-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveSideTrim
public import TiltedIsing.Impl.RG.RouteBUniformItem5SourceSeeds
public import TiltedIsing.Impl.RG.RouteBUniformItem5SourceSuccessor

import Mathlib.Tactic

/-! # Uniform one-sided source envelopes on the original cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (inheritedSingletonConstant)

/-- The untouched source envelopes hold at every depth with the same
rate and constants across the physical Taylor charts. -/
theorem physical_sourceRemainder_sideEnv_allDepth_of_ordinaryCutoff
    {c₁ cΓ M ρ Cend Cs : ℝ}
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) (hρ : 0 < ρ) (hCs : 0 ≤ Cs) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
    ∃ C : ℝ, 0 < C ∧
    ∀ {b B₀ ε : ℝ}, 1 ≤ b → 0 ≤ B₀ →
      4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
      let lam := c₁ / cΓ
      let U := max 1 (B₀ + (6 * b ^ 2 + 5 * b ^ 4))
      item5SideDiagonal C cΓ b lam U ε < 1 →
      ∀ m : ℕ, ∃ B BT : ℝ, 0 ≤ B ∧ 0 ≤ BT ∧
        ∀ AD : AdaptedInfraredCutoffData, let D := physicalKernelChart AD false
        ∀ (P : Item5PrescribedExpansion D)
          {κWide τ bWide Cz δ η q ℓ : ℝ} {J : ℕ},
          P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
          ∀ (tags : Set (Option ℕ)), P.OrdinaryEndpointBudget κWide bWide J tags q →
          0 ≤ τ → κ + 12 * τ ≤ κWide → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
          b ≤ bWide → 0 ≤ δ → δ ≤ ε → 0 ≤ q → 0 ≤ η →
          Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
          0 < ℓ → ℓ ≤ 1 / 192 → Cz * δ ^ 2 ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)) →
          U * δ ≤ 1 → lam * (U * δ) ≤ 1 →
          let X := P.toPrimitive
          let keep (tag : Bool) : List (Option ℕ) → Prop :=
            if tag then fun ts => ∃ v ∈ ts, v ∈ tags else fun _ => True
          let w tag := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
          let activity (tag : Bool) := if tag then q else 1
          ∀ F : Item5Cutoff,
          (∀ n ≤ J, ∀ tag, let s := infraredScale D.shell n
            Item5OrdinaryRow.mass
              (fun r => (X.addressRemainder n r.slot).cutoffMass F (w tag)) κ b s s ≤
                ENNReal.ofReal (B₀ * (if tag then q else δ))) →
          ∀ n ≤ J + 1, ∀ tag, let s := infraredScale D.shell n
            let G := (2 : ℝ) ^ (η * (n : ℝ))
            Env (item5RelativeOccurrenceRow (X.addressRemainder n)
              (D.item5PositiveAddressTransport.remainder X n m) F (w tag) κ b s s)
              (ENNReal.ofReal (activity tag * G ^ (m + 1) * (if tag then BT else B))) := by
  obtain ⟨capSeed, hcapSeed, hSeed⟩ :=
    physical_addressRemainder_sourceSeeds_env_of_admissible (Cend := Cend) hc₁ hcΓ hM hρ
  obtain ⟨capStep, hcapStep, hStep⟩ := physical_sourceRemainder_sideEnv_step_of_admissible
  refine ⟨min capSeed capStep, lt_min hcapSeed hcapStep, fun κ hκ hcap => ?_⟩
  obtain ⟨C, hC, hStep⟩ := hStep κ hκ (hcap.trans (min_le_right ..))
  refine ⟨C, hC, ?_⟩
  intro b B₀ ε hb hB₀ hdegree lam U hcontract m
  let diagonal := item5SideDiagonal C cΓ b lam U ε
  have hgap : 0 < 1 - diagonal := sub_pos.mpr hcontract
  have hlam : 0 ≤ lam := div_nonneg hc₁ hcΓ.le
  have hU : 1 ≤ U := le_max_left _ _
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  let S := inheritedSingletonConstant b Cs
  have hS : 0 ≤ S := by unfold S inheritedSingletonConstant; positivity
  let cross := C * (2 * lam * U)
  have hcross : 0 ≤ cross := by unfold cross; positivity
  induction m using Nat.strong_induction_on with
  | h m ih =>
    let lower (u : Fin m) (tag : Bool) :=
      if tag then (ih u.val u.isLt).choose_spec.choose else (ih u.val u.isLt).choose
    have hLower₀ (a : Bool) (u : Fin m) : 0 ≤ lower u a := by
      cases a
      · exact (ih u.val u.isLt).choose_spec.choose_spec.1
      · exact (ih u.val u.isLt).choose_spec.choose_spec.2.1
    let K := 1 + S + ∑ u : Fin m, (lower u false + lower u true)
    have hK : 1 ≤ K := by
      have hsum : 0 ≤ ∑ u : Fin m, (lower u false + lower u true) :=
        Finset.sum_nonneg fun u _ => add_nonneg (hLower₀ false u) (hLower₀ true u)
      unfold K
      linarith only [hS, hsum]
    have hLowerK (a : Bool) (u : Fin m) :
        lower u a + (if a = false ∧ u.val = 0 then S else 0) ≤ K := by
      have hle := Finset.single_le_sum
        (f := fun u : Fin m => lower u false + lower u true)
        (fun i _ => add_nonneg (hLower₀ false i) (hLower₀ true i)) (Finset.mem_univ u)
      have ha : lower u a ≤ lower u false + lower u true := by
        cases a
        · exact le_add_of_nonneg_right (hLower₀ true u)
        · exact le_add_of_nonneg_left (hLower₀ false u)
      have hs : (if a = false ∧ u.val = 0 then S else 0) ≤ S := by
        split
        · exact le_rfl
        · exact hS
      unfold K
      linarith only [ha, hs, hle]
    let L := ((ENNReal.ofReal K) ^ (m + 3) * item5SourceAllocationCount lam m).toReal
    let force := item5SideForcing C lam U b Cs L
    obtain ⟨seed, hseed, hSeeds⟩ := hSeed κ hκ (hcap.trans (min_le_left ..)) b hb hdegree m
    let B := max seed (force / (1 - diagonal))
    let BT := max seed ((cross * B + force) / (1 - diagonal))
    have hB : 0 ≤ B := hseed.le.trans (le_max_left ..)
    have hBT : 0 ≤ BT := hseed.le.trans (le_max_left ..)
    have hclose : diagonal * B + force ≤ B := by
      have h := (div_le_iff₀ hgap).mp (show force / (1 - diagonal) ≤ B from le_max_right ..)
      linarith only [h, show B * (1 - diagonal) = B - diagonal * B by ring]
    have hcloseT : diagonal * BT + cross * B + force ≤ BT := by
      have h := (div_le_iff₀ hgap).mp
        (show (cross * B + force) / (1 - diagonal) ≤ BT from le_max_right ..)
      linarith only [h, show BT * (1 - diagonal) = BT - diagonal * BT by ring]
    refine ⟨B, BT, hB, hBT, ?_⟩
    intro AD D P κWide τ bWide Cz δ η q ℓ J hP tags hTag hτ hwide hrate hbb hδ hδε
      hq hη hsmall hzδ hℓ₀ hℓ hℓsmall hUδ hLamδ X keep w activity F hOrd
    have hValid (j : ℕ) : D.sampler.Valid D.shell (j + 1) :=
      jetF54SamplingKernel_valid (physicalNativeShellChart AD) (j + 1)
    let growth (n : ℕ) := (2 : ℝ) ^ (η * (n : ℝ))
    have hg₁ n : 1 ≤ growth n :=
      Real.one_le_rpow (by norm_num) (mul_nonneg hη (Nat.cast_nonneg _))
    have hGrowth n : growth n ≤ growth (n + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left (by
        exact_mod_cast Nat.le_succ n) hη)
    have hact (a : Bool) : 0 ≤ activity a := by cases a <;> simp [activity, hq]
    have hδ₁ : δ ≤ 1 := (le_mul_of_one_le_left hδ hU).trans hUδ
    have hδsmall : lam * δ ≤ 1 :=
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hδ hU) hlam).trans hLamδ
    have hDiag : item5SideDiagonal C cΓ b lam U δ ≤ diagonal := by
      change item5SideDiagonal C cΓ b lam U δ ≤ item5SideDiagonal C cΓ b lam U ε
      unfold item5SideDiagonal
      gcongr
    have hseedDepth n (hn : n ≤ 1) a :
        let s := infraredScale D.shell n
        Env (item5RelativeOccurrenceRow (X.addressRemainder n)
          (D.item5PositiveAddressTransport.remainder X n m) F (w a) κ b s s)
          (ENNReal.ofReal (activity a * growth n ^ (m + 1) * (if a then BT else B))) := by
      intro s
      have h := hSeeds AD P J F tags (hValid 0) hτ hwide hrate hbb hδ hδ₁ hq hδsmall hP hTag n hn a
      refine h.of_le (fun _ _ => le_rfl) (ENNReal.ofReal_le_ofReal ?_)
      have hcap : seed ≤ if a then BT else B := by cases a <;> exact le_max_left ..
      have hg : 1 ≤ growth n ^ (m + 1) := one_le_pow₀ (hg₁ n)
      change activity a * seed ≤ activity a * growth n ^ (m + 1) * _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (hcap.trans (le_mul_of_one_le_left (hseed.le.trans hcap) hg)) (hact a)
    let budget (a : Bool) (u : ℕ) :=
      if h : u < m then lower ⟨u, h⟩ a else if a then BT else B
    have hBudgetFull a : budget a m = if a then BT else B := dite_eq_right (Nat.lt_irrefl m)
    have hBudget₀ a u (_ : u ≤ m) : 0 ≤ budget a u := by
      unfold budget
      split
      · exact hLower₀ a _
      · cases a <;> assumption
    have hBudgetLower a u (hu : u < m) :
        budget a u + (if a = false ∧ u = 0 then S else 0) ≤ K := by
      simpa only [budget, dite_eq_left hu] using hLowerK a ⟨u, hu⟩
    have hPrior u (hu : u < m) := (ih u hu).choose_spec.choose_spec.2.2
      AD P hP tags hTag hτ hwide hrate hbb hδ hδε hq hη hsmall hzδ hℓ₀ hℓ hℓsmall hUδ hLamδ F hOrd
    intro n
    induction n with
    | zero => exact fun _ a => hseedDepth 0 (by omega) a
    | succ n hd =>
      intro hn a
      cases n with
      | zero => exact hseedDepth 1 le_rfl a
      | succ j =>
        have hj : j + 1 ≤ J := by omega
        have hPred u (hu : u ≤ m) tag :
            let s := infraredScale D.shell (j + 1)
            Env (item5RelativeOccurrenceRow (X.addressRemainder (j + 1))
              (D.item5PositiveAddressTransport.remainder X (j + 1) u) F (w tag) κ b s s)
              (ENNReal.ofReal (activity tag * growth (j + 1) ^ (u + 1) * budget tag u)) := by
          rcases lt_or_eq_of_le hu with hlt | rfl
          · simpa only [budget, dite_eq_left hlt, lower] using
              hPrior u hlt (j + 1) (by omega) tag
          · rw [hBudgetFull]
            exact hd (by omega) tag
        have hNext := hStep AD P hP tags hTag hτ hrate hb hc₁ hcΓ hM hCs hδ hq hB₀ hη
          hsmall hzδ hdegree hℓ₀ hℓ hℓsmall F j hj (hValid (j + 1)) budget K hK
          hBudget₀ hBudgetLower hUδ hLamδ (hOrd (j + 1) hj) hPred a
        refine hNext.of_le (fun _ _ => le_rfl) (ENNReal.ofReal_le_ofReal ?_)
        let E : ℝ := if a then BT else B
        have hE : 0 ≤ E := by cases a <;> assumption
        let next := item5SideDiagonal C cΓ b lam U δ * E +
          (if a then cross * B else 0) + force
        have hNextCap : next ≤ E := by
          have hm : item5SideDiagonal C cΓ b lam U δ * E ≤ diagonal * E :=
            mul_le_mul_of_nonneg_right hDiag hE
          cases a
          · exact (add_le_add (add_le_add hm le_rfl) le_rfl).trans (by simpa [E] using hclose)
          · exact (add_le_add (add_le_add hm le_rfl) le_rfl).trans (by simpa [E] using hcloseT)
        change activity a * growth (j + 1) ^ (m + 1) *
          (item5SideDiagonal C cΓ b lam U δ * budget a m +
            (if a then C * (2 * lam * U) * budget false m else 0) + force) ≤
          activity a * growth (j + 2) ^ (m + 1) * E
        simp only [hBudgetFull, Bool.false_eq_true, ite_false]
        change activity a * growth (j + 1) ^ (m + 1) * next ≤ _
        refine (mul_le_mul_of_nonneg_left hNextCap (mul_nonneg (hact a)
          (pow_nonneg (zero_le_one.trans (hg₁ _)) _))).trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (zero_le_one.trans (hg₁ _)) (hGrowth _) _) (hact a)) hE

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
