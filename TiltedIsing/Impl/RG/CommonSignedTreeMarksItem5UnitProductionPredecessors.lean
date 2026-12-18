-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitInitialProductionEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveProductionEnvelope

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveProfileTrim
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitOrdinaryAddresses
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitSourceLaw
import Mathlib.Tactic

/-! # Unit-inserted predecessor envelopes at every production source order -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (inheritedSingletonConstant)

/-- Qualitative exhaustion of the fixed-edge unit uses bounds finite at
each depth and source order. The ordinary predecessors are those of
the original expansion. A single induction covers all allocated source
orders of the unit-inserted prefix. -/
theorem unitSourceRemainder_production_env_of_ordinaryCutoff
    (D : KernelChart) {c₁ cΓ M : ℝ} (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
      ∀ (P : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
        {κWide τ b bWide ρ Cend Cz Cs δ η B₀ ℓ : ℝ} {J : ℕ},
        P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        0 ≤ τ → κ + 12 * τ ≤ κWide → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
        1 ≤ b → b ≤ bWide → 0 ≤ B₀ → 0 ≤ δ →
        Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
        4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
        0 < ℓ → ℓ ≤ 1 / 192 → Cz * δ ^ 2 ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)) →
        let U := max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M)
        let weight := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
        let X := P.toPrimitive.withUnitSource k e v w
        U * δ ≤ 1 → c₁ / cΓ * (U * δ) ≤ 1 →
        (∀ n ≤ J, ∀ F : Item5Cutoff, let s := infraredScale D.shell n
          Item5OrdinaryRow.mass (fun r => (P.toPrimitive.addressRemainder n r.slot).cutoffMass F weight)
            κ b s s ≤ ENNReal.ofReal (B₀ * δ)) →
        ∀ n ≤ J + 1, ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ F : Item5Cutoff,
          let s := infraredScale D.shell n
          Env (item5RelativeOccurrenceRow (X.addressRemainder n)
            (D.item5PositiveAddressTransport.remainder X n m) F weight κ b s s) (ENNReal.ofReal B) := by
  obtain ⟨cap₀, hcap₀, hSeeds⟩ := unitSourceRemainder_seeds_env_of_admissible D hc₁ hcΓ hM
  obtain ⟨cap₁, hcap₁, hStep⟩ := sourceRemainder_profileEnv_step_of_admissible D
  refine ⟨min cap₀ cap₁, lt_min hcap₀ hcap₁, ?_⟩
  intro κ hκ hκcap P k e v w κWide τ b bWide ρ Cend Cz Cs δ η B₀ ℓ J hP
    hτ hspace hrate hb hbb hB₀ hδ hsmall hzδ hdegree hℓ₀ hℓ hℓsmall U weight X hUδ hLamδ hOrd
  let seeds := hSeeds κ hκ (hκcap.trans (min_le_left ..)) b hb hdegree
  obtain ⟨C, _, step⟩ := hStep κ hκ (hκcap.trans (min_le_right ..))
  let lam := c₁ / cΓ
  let tags : Set (Option ℕ) := ∅
  let keep (tag : Bool) : List (Option ℕ) → Prop :=
    if tag then fun ts => ∃ a ∈ ts, a ∈ tags else fun _ => True
  let wt tag := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
  have hTags : P.OrdinaryEndpointBudget κWide bWide J tags 0 :=
    ⟨fun h => (Set.notMem_empty _ h).elim, fun _ _ h => (Set.notMem_empty _ h).elim⟩
  have hδU : δ ≤ U * δ := le_mul_of_one_le_left hδ (le_max_left 1 _)
  have hδ₁ := hδU.trans hUδ
  have hlamδ : lam * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hδU (div_nonneg hc₁ hcΓ.le)).trans hLamδ
  have hseed (n : ℕ) (hn : n ≤ 1) (m : ℕ) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ F : Item5Cutoff, let s := infraredScale D.shell n
        Env (item5RelativeOccurrenceRow (X.addressRemainder n)
          (D.item5PositiveAddressTransport.remainder X n m) F weight κ b s s) (ENNReal.ofReal B) := by
    obtain ⟨K, hK, h⟩ := seeds m P k e v w tags (hValid 0) hτ hspace hrate hbb hδ hδ₁
      le_rfl hlamδ hP hTags n hn false
    exact ⟨K.toReal, ENNReal.toReal_nonneg, fun F => by
      rw [ENNReal.ofReal_toReal hK.ne]
      exact h F⟩
  have hwf : wt false = weight := by simp [wt, keep, weight]
  have hwt : wt true = fun _ _ _ => 0 := by
    funext ts lines edges
    simp [wt, keep, tags, Item5AddressFamily.allSegmentsWeight]
  intro n
  induction n with
  | zero => exact fun _ => hseed 0 (by omega)
  | succ n ih =>
    intro hn m
    cases n with
    | zero => exact hseed 1 le_rfl m
    | succ j =>
      have hj : j + 1 ≤ J := by omega
      choose B hB prior using ih (by omega : j + 1 ≤ J + 1)
      let budget (tag : Bool) (o : ℕ) := if tag then 0 else B o
      let S := inheritedSingletonConstant b 1
      let K := 1 + S + ∑ o ∈ Finset.range (m + 1), B o
      have hS : 0 ≤ S := by unfold S inheritedSingletonConstant; positivity
      have hsum : 0 ≤ ∑ o ∈ Finset.range (m + 1), B o := Finset.sum_nonneg fun o _ => hB o
      have hK : 1 ≤ K := by unfold K; linarith
      have hLower tag o (ho : o < m) :
          budget tag o + (if tag = false ∧ o = 0 then S else 0) ≤ K := by
        have ho' : B o ≤ ∑ i ∈ Finset.range (m + 1), B i :=
          Finset.single_le_sum (fun i _ => hB i) (Finset.mem_range.mpr (by omega))
        have hBudget : budget tag o ≤ B o := by cases tag <;> simp [budget, hB o]
        have hLocal : (if tag = false ∧ o = 0 then S else 0) ≤ S := by
          split <;> first | exact le_rfl | exact hS
        exact (add_le_add hBudget hLocal).trans (by unfold K; linarith only [ho'])

      let s := infraredScale D.shell (j + 1)
      let t := infraredScale D.shell (j + 2)
      let L := ((ENNReal.ofReal K) ^ (m + 3) * item5SourceAllocationCount lam m).toReal
      let N := item5SideDiagonal C cΓ b lam U δ * B m + item5SideForcing C lam U b 1 L
      refine ⟨max 0 N, le_max_left .., fun F => ?_⟩
      have hOX tag : Item5OrdinaryRow.mass
          (fun r => (X.addressRemainder (j + 1) r.slot).cutoffMass F (wt tag)) κ b s s ≤
            ENNReal.ofReal (B₀ * (if tag then 0 else δ)) := by
        cases tag
        · have he : (fun r : Item5OrdinaryRow =>
              (X.addressRemainder (j + 1) r.slot).cutoffMass F (wt false)) =
            fun r => (P.toPrimitive.addressRemainder (j + 1) r.slot).cutoffMass F weight := by
            funext r
            rw [P.toPrimitive.withUnitSource_addressRemainder_nil (j + 1) k e v w r.slot rfl]
            rfl
          rw [he]
          exact hOrd (j + 1) hj F
        · simp [hwt, Item5AddressFamily.cutoffMass, Item5OrdinaryRow.mass]
      have hPrior o (ho : o ≤ m) tag :
          Env (item5RelativeOccurrenceRow (X.addressRemainder (j + 1))
            (D.item5PositiveAddressTransport.remainder X (j + 1) o) F (wt tag) κ b s s)
            (ENNReal.ofReal ((if tag then 0 else 1) * (1 : ℝ) ^ (o + 1) * budget tag o)) := by
        cases tag
        · simpa only [hwf, budget, ite_false, Bool.false_eq_true, one_pow, one_mul] using prior o F
        · refine ⟨fun _ => 0, ?_, by simp⟩
          intro u i
          unfold item5RelativeOccurrenceRow
          simp [hwt]
      have hSource f v' w' : ‖X.source (j + 1) f v' w'‖ ≤ (1 : ℝ) * 1 := by
        by_cases hn : j + 1 = k <;> by_cases he : f = e ∧ v' = v ∧ w' = w <;>
          simp [X, Item5PrimitivePrefix.withUnitSource, hn, he]
      have hh := step P X (Cprofile := 1) (m := m) rfl rfl
        (P.toPrimitive.withUnitSource_initial_law k e v w) hP tags hTags
        hτ hrate hb hc₁ hcΓ hM zero_le_one hδ le_rfl hB₀ hsmall hzδ hdegree hℓ₀ hℓ hℓsmall
        F j hj (hValid (j + 1)) 1 zero_le_one hSource budget K hK
        (fun tag o _ => by cases tag <;> simp [budget, hB o])
        hLower hUδ hLamδ hOX hPrior false
      have hN : Env (item5RelativeOccurrenceRow (X.addressRemainder (j + 2))
          (D.item5PositiveAddressTransport.remainder X (j + 2) m) F weight κ b t t)
          (ENNReal.ofReal N) := by
        simpa only [N, L, budget, Bool.false_eq_true, ite_false, one_pow, one_mul, add_zero] using hh
      exact hN.of_le (fun _ _ => le_rfl) (ENNReal.ofReal_le_ofReal (le_max_right ..))

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
