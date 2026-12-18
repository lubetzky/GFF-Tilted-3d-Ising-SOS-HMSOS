-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthRemainder
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialEndpointFieldEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchEstimate
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthEmptyLabelBudget

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveBirthRemainder
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthInitialEnvelope
import Mathlib.Tactic

public import TiltedIsing.Impl.RG.RouteBUniformItem5SourceSeeds

/-! # The marked positive seeds with the spatial rate chosen first -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (emptyBirthPredecessorRows)

/-- The initial endpoint and all primitive births have a common marked seed
bound at each positive source order. The spatial rate is chosen before
the degree reserve, so it can also be used in the inherited size estimate.
The predecessor envelopes used by a primitive birth are one-sided. -/
theorem physical_sourceRemainder_markedSeeds_of_admissible :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ AD : AdaptedInfraredCutoffData, let D := physicalKernelChart AD false
      ∀ {b c₁ cΓ M ρ Cend Cs B₀ : ℝ}, 1 ≤ b → 0 ≤ c₁ → 0 < cΓ → 0 ≤ M →
      0 < ρ → 0 ≤ Cend → 0 ≤ Cs → 0 ≤ B₀ →
      4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
      let components := (Item5InputComponent.all.card : ℝ)
      let U := max components (max 1 (components * (B₀ + D.item5OrdinaryBranchLocalConstant b M)))
      ∀ (m : ℕ) (B : ℝ), 0 ≤ B → ∃ C : ℝ, 0 < C ∧
      ∀ (P Q : Item5PrescribedExpansion D) (J : ℕ)
        (F : Item5Cutoff) (tags : Set (Option ℕ)) {κWide τ bWide δ q Cz η aIn : ℝ} {a : ℕ → ℝ},
        0 ≤ τ → κ + 12 * τ ≤ κWide →
        (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
        0 ≤ δ → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
        U * δ ≤ 1 → c₁ / cΓ * (U * δ) ≤ 1 →
        P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
        P.OrdinaryEndpointBudget κWide bWide J tags q →
        Q.OrdinaryEndpointBudget κWide bWide J tags q →
        ∀ birth : Option ℕ,
          let j := birth.getD 0
          j ≤ J → D.sampler.Valid D.shell (j + 1) →
          let old := birth.elim P.toPrimitive (P.toPrimitive.replaceBefore Q.toPrimitive)
          let new := P.toPrimitive.replaceBefore Q.toPrimitive (birth.elim 0 Nat.succ)
          let s := infraredScale D.shell j
          let t := infraredScale D.shell (j + 1)
          let G := (2 : ℝ) ^ (η * (j : ℝ))
          let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
          let w tag := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
          let T := D.item5PositiveAddressTransport
          (0 < j → ∀ Z : Item5PrimitivePrefix D, Z = old ∨ Z = new → ∀ tag,
            Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z j F τ (keep tag)) κ b s s ≤
              ENNReal.ofReal (B₀ * (if tag then q else δ))) →
          (∀ Z : Item5PrimitivePrefix D, Z = old ∨ Z = new → ∀ tag u, u ≤ m →
            Env (item5RelativeOccurrenceRow (Z.addressRemainder j) (T.remainder Z j u) F (w tag)
              κ b s s) (ENNReal.ofReal ((if tag then q else 1) * G ^ (u + 1) * B))) →
          ∀ tag, Env (item5RelativeOccurrenceRow (old.addressRemainderChange new (j + 1))
            (T.marked old new (j + 1) m) F (w tag) κ b t t)
            (ENNReal.ofReal (C * (if tag then q else 1) * G ^ (m + 1) * birth.elim aIn a)) := by
  obtain ⟨capE, hcapE, hTrim⟩ := Item5PrimitivePrefix.physical_addressRemainderChange_canonicalTrim_env_of_valid
  obtain ⟨capP, hcapP, hBirth⟩ := physical_addressRemainderChange_birth_env_of_admissible_and_wick
  refine ⟨min capE capP, lt_min hcapE hcapP, fun κ hκ hcap => ?_⟩
  obtain ⟨TE, hTE, hTE₁, hTrim⟩ := hTrim κ hκ (hcap.trans (min_le_left ..))
  obtain ⟨TP, hTP, hTP₁, hBirth⟩ := hBirth κ hκ (hcap.trans (min_le_right ..))
  have hTEpos := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hTE₁)) hTE
  have hTPpos := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hTP₁)) hTP
  intro AD D b c₁ cΓ M ρ Cend Cs B₀ hb h₁ hΓ hM hρ hCend hCs hB₀ hdegree components U m B hB
  obtain ⟨CE, hCE, hEndpoint⟩ := markedTrimInput_initialEndpoint_env_of_admissible hb h₁ hΓ hM hρ hdegree m
  obtain ⟨CI, hCI, hInitial⟩ :=
    sourceWick_initialBirth_env_of_admissible hb h₁ hΓ hM hρ hCend hdegree m
  obtain ⟨CP, hCP, hPositive⟩ :=
    sourceWick_positiveBirth_env_of_admissible (D := D) hb h₁ hΓ hM hCs hB₀ hdegree m B hB
  let W := max CI CP
  let localCost := (Fintype.card (Fin 2 → JetLeg) : ℝ) * (3 * (b ^ 2 / 2))
  let C := max (TE.toReal * CE) (TP.toReal * (3 * B + localCost + (W + W)))
  have hW : 0 < W := hCI.trans_le (le_max_left ..)
  have hlocal : 0 ≤ localCost := by unfold localCost; positivity
  have hU₁ : 1 ≤ U := (le_max_left ..).trans (le_max_right ..)
  let lam := c₁ / cΓ
  have hlam : 0 ≤ lam := div_nonneg h₁ hΓ.le
  refine ⟨C, (mul_pos hTEpos hCE).trans_le (le_max_left ..), ?_⟩
  intro P Q J F tags κWide τ bWide δ q Cz η aIn a
    hτ hwide hrate hbb hδ hq hz hzδ hUδ hLamδ hP hQ hDiff hPT hQT birth j hj hv
    old new s t G keep w T hOrd hPred tag
  have htag : 0 ≤ (if tag then q else 1 : ℝ) := by cases tag <;> simp [hq]
  have hG : 0 ≤ G := by unfold G; positivity
  have hδ₁ : δ ≤ 1 := (le_mul_of_one_le_left hδ hU₁).trans hUδ
  have hLam : lam * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hδ hU₁) hlam).trans hLamδ
  have hguard {U' : ℝ} (hU' : U' ≤ U) : U' * δ ≤ 1 ∧ lam * (U' * δ) ≤ 1 := by
    have hu := mul_le_mul_of_nonneg_right hU' hδ
    exact ⟨hu.trans hUδ, (mul_le_mul_of_nonneg_left hu hlam).trans hLamδ⟩
  cases birth with
  | none =>
    have h := hEndpoint P Q J F tags hκ.le hτ hwide hrate hbb hδ hδ₁ hq hLam
      hP hQ hDiff hPT hQT tag
    have hout := hTrim AD old new 0 hv F m b τ (keep tag) (zero_lt_one.trans_le hb) _ h
    refine hout.of_le (fun _ _ => le_rfl) ?_
    have hbase := hDiff.1
    have h0 : G = 1 := by simp [G, j]
    rw [h0, one_pow, mul_one, ← ENNReal.ofReal_toReal hTE, ← ENNReal.ofReal_mul hTEpos.le]
    exact ENNReal.ofReal_le_ofReal (by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) htag) hbase)
  | some k =>
    have ha : 0 ≤ a j := (hDiff.2.2.2 j hj).1
    let act := (if tag then q else 1 : ℝ) * G ^ (m + 1)
    have hact : 0 ≤ act := mul_nonneg htag (pow_nonneg hG _)
    have price {A : ℝ} (hA : A ≤ W) :
        ENNReal.ofReal (A * (if tag then q else 1) * G ^ (m + 1) * a j) ≤
          ENNReal.ofReal (W * act * a j) := ENNReal.ofReal_le_ofReal (by
      calc
        _ ≤ W * (if tag then q else 1) * G ^ (m + 1) * a j :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA htag) (pow_nonneg hG _)) ha
        _ = _ := by unfold act; ring)
    have wick (unary : Bool) :
        Env (item5RelativeOccurrenceRow (old.sourceWickAddresses new j unary)
          (T.wick old new j unary m) F (w tag) κ b s t) (ENNReal.ofReal (W * act * a j)) := by
      cases k with
      | zero =>
        obtain ⟨hc, hl⟩ := hguard (show components ≤ U from le_max_left ..)
        have h := hInitial P Q J F tags hκ.le hτ hwide hrate hbb hδ hq hz hc hl hP hQ hDiff hQT unary tag
        have h0 : G = 1 := by simp [G, j]
        have hj0 : j = 0 := rfl
        refine h.of_le (fun _ _ => le_rfl) ?_
        simpa only [h0, hj0, one_pow, mul_one] using price (le_max_left CI CP)
      | succ k =>
        obtain ⟨hc, hl⟩ := hguard
          (show max 1 (components * (B₀ + D.item5OrdinaryBranchLocalConstant b M)) ≤ U from
            le_max_right ..)
        have h := hPositive P Q k J F tags hj hκ.le hτ hrate hδ hq hz hzδ hc hl hP hQ hDiff
          hPT hQT (hOrd (Nat.succ_pos _)) hPred unary tag
        exact h.of_le (fun _ _ => le_rfl) (price (le_max_right CI CP))
    have h := hBirth AD P Q j J hj hv F m b τ (keep tag) (zero_lt_one.trans_le hb) hz hP hQ hDiff
      _ _ _ (hPred old (Or.inl rfl) tag m le_rfl) (wick true) (wick false)
    refine h.of_le (fun _ _ => le_rfl) ?_
    have hl := carryBirth_localCap_le m (keep tag) tag (b := b) (q := q) (G := G) (a := a j)
      (fun htag hk => by simp [keep, htag] at hk)
    have hratio : ENNReal.ofReal (3 * a j) * ENNReal.ofReal (act * B) =
        ENNReal.ofReal (3 * B * act * a j) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact congrArg ENNReal.ofReal (by ring)
    change TP * ((ENNReal.ofReal (3 * a j) * ENNReal.ofReal (act * B) + _) + _) ≤ _
    rw [hratio]
    refine (mul_le_mul_right (add_le_add (add_le_add le_rfl hl) le_rfl) _).trans ?_
    change TP * ((ENNReal.ofReal (3 * B * act * a j) + ENNReal.ofReal (localCost * act * a j)) +
      (ENNReal.ofReal (W * act * a j) + ENNReal.ofReal (W * act * a j))) ≤ _
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_toReal hTP, ← ENNReal.ofReal_mul hTPpos.le]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (TP.toReal * (3 * B + localCost + (W + W))) * act * a j := by ring
      _ ≤ C * act * a j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hact) ha
      _ = _ := by rw [show (some k : Option ℕ).elim aIn a = a j from rfl]; unfold act; ring

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
