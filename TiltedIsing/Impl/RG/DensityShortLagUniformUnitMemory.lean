-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FixedSourceBirthTrim
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialCovarianceProfile
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialMarkedProfileSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileInherited
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfilePositiveBirth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileWickBirth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileZeroBirth
public import TiltedIsing.Impl.RG.DensityShortLagUniformUnitLocal
public import TiltedIsing.Impl.RG.RouteBUniformItem5SourceSeeds
public import TiltedIsing.Impl.RG.RouteBUniformItem5UnitBirth
public import TiltedIsing.Impl.RG.RouteBUniformItem5UnitInheritance
public import TiltedIsing.Impl.RG.RouteBUniformItem5UnitMemoryReserve
import Mathlib.Tactic
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialCarryEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MarkedFieldEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimInduction
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthInitialChildZero
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthRemainder
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveCarrySupport
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveSibling
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileEndpointSeed
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialAdmissible

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (inheritedSingletonConstant emptyBirthPredecessorRows)

/-- The positive unit birth bound uses one coefficient for every chart. -/
theorem physical_unitSourceRemainder_positiveBirth_env_of_admissible_uniform
    {Sjet : ℝ} (hSjet : 0 ≤ Sjet) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∀ {b c₁ cΓ M B₀ : ℝ}, 1 ≤ b → 0 ≤ c₁ → 0 < cΓ → 0 ≤ M → 0 ≤ B₀ →
    4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
    ∀ (m : ℕ) (B : ℝ), 0 ≤ B → ∃ Cₘ : ℝ, 0 < Cₘ ∧
    ∀ AD : AdaptedInfraredCutoffData, let D := physicalKernelChart AD false
    (∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) ≤ Sjet →
    let U := max 1 ((Item5InputComponent.all.card : ℝ) *
      (B₀ + D.item5OrdinaryBranchLocalConstant b M))
    ∀ (P Q : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w₀ : Fin 2) (j J : ℕ)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κWide τ bWide ρ Cend Cz Cs δ q η aIn : ℝ}
      {a : ℕ → ℝ},
      j + 1 ≤ J → D.sampler.Valid D.shell (j + 2) → 0 ≤ τ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
      0 ≤ δ → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
      U * δ ≤ 1 → c₁ / cΓ * (U * δ) ≤ 1 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      Q.OrdinaryEndpointBudget κWide bWide J tags q →
      let t := j + 1
      let s := infraredScale D.shell t
      let G := item5UnitProfile k t
      let P₀ := P.toPrimitive.withUnitSource k e v w₀
      let Q₀ := Q.toPrimitive.withUnitSource k e v w₀
      let X := P₀.replaceBefore Q₀ t
      let Y := P₀.replaceBefore Q₀ (t + 1)
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
      let w (tag : Bool) := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
      let T := D.item5PositiveAddressTransport
      (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ tag,
        Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z t F τ (keep tag)) κ b s s ≤
          ENNReal.ofReal (B₀ * (if tag then q else δ))) →
      (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ tag o, o ≤ m →
        Env (item5RelativeOccurrenceRow (Z.addressRemainder t) (T.remainder Z t o) F (w tag) κ b s s)
          (ENNReal.ofReal ((if tag then q else 1) * G ^ (o + 1) * B))) →
      ∀ tag, Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y (t + 1))
        (T.marked X Y (t + 1) m) F (w tag) κ b (infraredScale D.shell (t + 1))
        (infraredScale D.shell (t + 1)))
        (ENNReal.ofReal (Cₘ * (if tag then q else 1) * G ^ (m + 1) * a t)) := by
  obtain ⟨κ₀, hκ₀, hBirth⟩ := Item5PrimitivePrefix.physical_addressRemainderChange_fixedSourceBirth_env_of_wick
  refine ⟨κ₀, hκ₀, fun κ hκ hκle => ?_⟩
  obtain ⟨K, hK, hK₁, hBirth⟩ := hBirth κ hκ hκle
  intro b c₁ cΓ M B₀ hb hc₁ hcΓ hM hB₀ hdegree m B hB
  obtain ⟨Cw, hCw, hWick⟩ :=
    unitSourceWick_positiveBirth_env_of_admissible_uniform hb hc₁ hcΓ hM hB₀ hdegree m B hB hSjet
  have hKpos : 0 < K.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hK₁)) hK
  refine ⟨K.toReal * (3 * B + (Cw + Cw)), mul_pos hKpos (by positivity), ?_⟩
  intro AD D hJet U P Q k e v w₀ j J F tags κWide τ bWide ρ Cend Cz Cs δ q η aIn a hj hv hτ hrate hδ hq hz hzδ
    hUδ hLam hP hQ hDiff hTagsP hTagsQ t s G P₀ Q₀ X Y keep w T hOrd hPred tag
  have hW := hWick AD hJet P Q k e v w₀ j J F tags hj hκ.le hτ hrate hδ hq hz hzδ hUδ hLam hP hQ
    hDiff hTagsP hTagsQ hOrd hPred
  have hCosts := (hDiff.2.2.2 t hj).2.1
  have hRatioCost : ‖(Q.history t).2 - (P.history t).2‖ ≤ a t := by
    rw [norm_sub_rev]
    linarith [hCosts, norm_nonneg ((P.history t).1 - (Q.history t).1), norm_nonneg (P.outgoing t - Q.outgoing t)]
  have h := hBirth AD P₀ Q₀ t m F b τ (keep tag) (zero_lt_one.trans_le hb) hv
    ((hP.2.2.2.2.2.2 t hj).2.1.trans hz) ((hQ.2.2.2.2.2.2 t hj).2.1.trans hz)
    hRatioCost rfl _ _ _ (hPred X (Or.inl rfl) tag m le_rfl) (hW true tag) (hW false tag)
  refine h.of_le (fun _ _ => le_rfl) ?_
  let act := (if tag then q else 1 : ℝ) * G ^ (m + 1)
  have ha := (hDiff.2.2.2 t hj).1
  have hG : 0 ≤ G := by unfold G item5UnitProfile memory; split <;> positivity
  have hact : 0 ≤ act := mul_nonneg (by cases tag <;> simp [hq]) (pow_nonneg hG _)
  have hRatio :
      ENNReal.ofReal (3 * a t) * ENNReal.ofReal (act * B) =
        ENNReal.ofReal ((3 * B) * act * a t) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact congrArg ENNReal.ofReal (by ring)
  have hWickSum :
      ENNReal.ofReal (Cw * (if tag then q else 1) * G ^ (m + 1) * a t) +
        ENNReal.ofReal (Cw * (if tag then q else 1) * G ^ (m + 1) * a t) =
      ENNReal.ofReal ((Cw + Cw) * act * a t) := by
    have he : Cw * (if tag then q else 1) * G ^ (m + 1) = Cw * act :=
      mul_assoc _ _ _
    rw [he, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact congrArg ENNReal.ofReal (by ring)
  change K * (ENNReal.ofReal (3 * a t) * ENNReal.ofReal (act * B) + _) ≤ _
  rw [hRatio, hWickSum]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  nth_rw 1 [← ENNReal.ofReal_toReal hK]
  rw [← ENNReal.ofReal_mul hKpos.le]
  apply le_of_eq (congrArg ENNReal.ofReal ?_)
  unfold act
  ring

private theorem uniformUnitSeed_price {k n : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    item5UnitProfile k n * a ≤ (2 : ℝ) ^ (3 / 4 : ℝ) *
      (a * memory (1 / 2) (n + 1) n * item5UnitProfile k (n + 1)) := by
  have hm : memory (1 / 2) (n + 1) n = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    unfold memory
    rw [show n + 1 - n = 1 by omega]
    norm_num
  have h := item5UnitProfile_succ k n
  have hl : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * item5UnitProfile k n ≤ item5UnitProfile k (n + 1) := by
    rw [h]
    exact le_add_of_nonneg_right (by split <;> norm_num)
  rw [hm]
  calc
    _ = (2 : ℝ) ^ (3 / 4 : ℝ) * (a * (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * item5UnitProfile k n)) := by
      have hpow : (2 : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
          (2 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        norm_num
      rw [show (2 : ℝ) ^ (3 / 4 : ℝ) * (a * (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
          ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * item5UnitProfile k n)) =
          ((2 : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
            (2 : ℝ) ^ (-(1 / 4 : ℝ))) * (item5UnitProfile k n * a) by ring, hpow, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by positivity)) (by positivity)

/-- The marked memory constants are uniform over physical charts. -/
theorem physical_unitSourceRemainder_markedMemory_of_cutoffs_uniform {Sjet : ℝ} (hSjet : 0 ≤ Sjet) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
      ∃ T : ENNReal, T < ⊤ ∧
      ∀ {b c₁ cΓ M B₀ COrd CTag B BT : ℝ}, 1 ≤ b → 0 ≤ c₁ → 0 < cΓ → 0 ≤ M → 0 ≤ B₀ →
        0 ≤ COrd → 0 ≤ CTag → 0 ≤ B → 0 ≤ BT →
        4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
        T.toReal * ((2 : ℝ)⁻¹ * item5SourceUnaryCost cΓ b) ≤
          ((2 : ℝ) ^ (-(3 / 4 : ℝ)) - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 4 →
        let U := max 1 (B₀ + (6 * b ^ 2 + 5 * b ^ 4))
        let ε := ((2 : ℝ) ^ (-(3 / 4 : ℝ)) - (2 : ℝ) ^ (-(15 / 16 : ℝ))) /
          (4 * (1 + T.toReal * (2 * (c₁ / cΓ) * U)))
        0 < ε ∧ ∃ E ET : ℝ, 0 ≤ E ∧ 0 ≤ ET ∧
        ∀ AD : AdaptedInfraredCutoffData, let D := physicalKernelChart AD false
        (∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) ≤ Sjet →
        ∀ (P Q : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
          (J : ℕ) (F : Item5Cutoff) (tags : Set (Option ℕ))
          {κWide τ bWide ρ Cend Cz Cs δ q η ℓ aIn : ℝ} {a : ℕ → ℝ},
          (∀ j, D.sampler.Valid D.shell (j + 1)) →
          0 ≤ τ → κ + 12 * τ ≤ κWide → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
          0 ≤ δ → δ ≤ ε → 0 ≤ q → 0 < ℓ → ℓ ≤ 1 / 192 →
          Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
          Cz * δ ^ 2 ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)) →
          P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
          Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
          P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
          P.OrdinaryEndpointBudget κWide bWide J tags q →
          Q.OrdinaryEndpointBudget κWide bWide J tags q →
          let U' := max U (max (Item5InputComponent.all.card : ℝ)
            (max 1 ((Item5InputComponent.all.card : ℝ) * (B₀ + D.item5OrdinaryBranchLocalConstant b M))))
          U' * δ ≤ 1 → c₁ / cΓ * (U' * δ) ≤ 1 →
          ∀ (birth : Option ℕ), birth.getD 0 ≤ J →
          let old := birth.elim P.toPrimitive (P.toPrimitive.replaceBefore Q.toPrimitive)
          let new := P.toPrimitive.replaceBefore Q.toPrimitive (birth.elim 0 Nat.succ)
          let X := old.withUnitSource k e v w
          let Y := new.withUnitSource k e v w
          let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
          let weight tag := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
          let N (A : Item5RemainderSlot → Item5AddressFamily) (n : ℕ) (tag : Bool) :=
            let s := infraredScale D.shell n
            Item5OrdinaryRow.mass (fun r => (A r.slot).cutoffMass F (weight tag)) κ b s s
          let A := D.item5PositiveAddressTransport
          let g n := item5UnitProfile k n
          (∀ Z : Item5PrimitivePrefix D, Z = old ∨ Z = new → ∀ n ≤ J, ∀ tag,
            N (Z.addressRemainder n) n tag ≤ ENNReal.ofReal (B₀ * (if tag then q else δ))) →
          (∀ j, birth.getD 0 ≤ j → j ≤ J → ∀ tag,
            N (old.addressRemainderChange new (j + 1)) (j + 1) tag ≤
              ENNReal.ofReal ((if tag then CTag * q else COrd) *
                birth.elim aIn a * memory (3 / 4) j (birth.getD 0))) →
          (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ n ≤ J, ∀ tag,
            let s := infraredScale D.shell n
            Env (item5RelativeOccurrenceRow (Z.addressRemainder n) (A.remainder Z n 0) F (weight tag) κ b s s)
              (ENNReal.ofReal ((if tag then q else 1) * g n * (if tag then BT else B)))) →
          ∀ j, birth.getD 0 ≤ j → j ≤ J → ∀ tag,
            let s := infraredScale D.shell (j + 1)
            Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y (j + 1))
              (A.marked X Y (j + 1) 0) F (weight tag) κ b s s)
              (ENNReal.ofReal ((if tag then U * q else 1) *
                (birth.elim aIn a * memory (1 / 2) (j + 1) (birth.getD 0)) *
                g (j + 1) * (if tag then ET else E))) := by
  obtain ⟨capM, hcapM, memoryStep⟩ := physical_unitSourceRemainder_memory_of_birth_and_cutoffs
  obtain ⟨capE, hcapE, endpoint⟩ := physical_unitSourceRemainder_endpointSeed_of_admissible
  obtain ⟨capZ, hcapZ, shellZero⟩ := physical_unitSourceRemainder_zeroBirth_env_of_admissible
  obtain ⟨capP, hcapP, shellPositive⟩ := physical_unitSourceRemainder_positiveBirth_env_of_admissible_uniform hSjet
  refine ⟨min (min capM capE) (min capZ capP),
    lt_min (lt_min hcapM hcapE) (lt_min hcapZ hcapP), fun κ hκ hcap => ?_⟩
  obtain ⟨T, hT, _, memoryStep⟩ := memoryStep κ hκ (hcap.trans ((min_le_left ..).trans (min_le_left ..)))
  refine ⟨T, (lt_top_iff_ne_top.mpr hT), ?_⟩
  intro b c₁ cΓ M B₀ COrd CTag B BT hb hc₁ hcΓ hM hB₀ hCO hCT hB hBT hdegree hUnary U ε
  have hε : 0 < ε := by
    have hgap : 0 < (2 : ℝ) ^ (-(3 / 4 : ℝ)) - (2 : ℝ) ^ (-(15 / 16 : ℝ)) :=
      sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num))
    have hU₀ : 0 ≤ U := zero_le_one.trans (le_max_left ..)
    unfold ε
    positivity
  refine ⟨hε, ?_⟩
  obtain ⟨CE, hCE, endpoint⟩ := endpoint κ hκ (hcap.trans ((min_le_left ..).trans (min_le_right ..)))
    hb hc₁ hcΓ hM hdegree
  obtain ⟨CZ, hCZ, shellZero⟩ := shellZero κ hκ (hcap.trans ((min_le_right ..).trans (min_le_left ..))) hb hc₁ hcΓ hM hdegree
  let lam := c₁ / cΓ
  let Bmax := max B BT
  have hBmax : 0 ≤ Bmax := hB.trans (le_max_left ..)
  let S := inheritedSingletonConstant b 1
  have hS : 0 ≤ S := by unfold S inheritedSingletonConstant; positivity
  let K := max 1 (max (2 * max COrd CTag) (max (B + S) BT))
  have hK : 1 ≤ K := le_max_left ..
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  obtain ⟨CP, hCP, shellPositive⟩ :=
    shellPositive κ hκ (hcap.trans ((min_le_right ..).trans (min_le_right ..)))
      hb hc₁ hcΓ hM hB₀ hdegree 0 Bmax hBmax
  let CSeed := max CE.toReal ((2 : ℝ) ^ (3 / 4 : ℝ) * max CZ.toReal CP)
  have hSeed : 0 ≤ CSeed := ENNReal.toReal_nonneg.trans (le_max_left ..)
  have hU : 1 ≤ U := le_max_left _ _
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hlam : 0 ≤ lam := div_nonneg hc₁ hcΓ.le
  obtain ⟨_, E, ET, hE, hET, contract⟩ :=
    item5UnitMemory_reserve_at_uniform_cap_of_unary (K := ENNReal.ofReal K) (lt_top_iff_ne_top.mpr hT)
      ENNReal.ofReal_lt_top hcΓ.le hlam hU₀ hSeed le_rfl hUnary
  refine ⟨E, ET, hSeed.trans hE, hSeed.trans hET, ?_⟩
  intro AD D hJet P Q k e v w J F tags κWide τ bWide ρ Cend Cz Cs δ q η ℓ aIn a
    hValid hτ hwide hrate hbb hδ hδε hq hℓ₀ hℓ hz hzδ hratio hP hQ hDiff hPT hQT
    U' hU' hLam birth hBirth old new X Y keep weight N A g hOrd hMark hSide j hj hJ tag s
  let c := birth.getD 0
  let d n := birth.elim aIn a * memory (1 / 2) n c
  let activity (z : Bool) := if z then ENNReal.ofReal (U * q) else 1
  let plainActivity (z : Bool) := if z then ENNReal.ofReal q else 1
  let cap (z : Bool) := ENNReal.ofReal (if z then ET else E)
  have hGuard {R : ℝ} (hR : R ≤ U') : R * δ ≤ 1 ∧ lam * (R * δ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hR hδ
    exact ⟨h.trans hU', (mul_le_mul_of_nonneg_left h hlam).trans hLam⟩
  obtain ⟨hUδ, hUlam⟩ := hGuard (show U ≤ U' from le_max_left ..)
  obtain ⟨hCardδ, hCardlam⟩ := hGuard ((le_max_left ..).trans (le_max_right ..) :
    (Item5InputComponent.all.card : ℝ) ≤ U')
  obtain ⟨hCompδ, hComplam⟩ := hGuard ((le_max_right ..).trans (le_max_right ..) :
    max 1 ((Item5InputComponent.all.card : ℝ) * (B₀ + D.item5OrdinaryBranchLocalConstant b M)) ≤ U')
  have hδ₁ : δ ≤ 1 := (le_mul_of_one_le_left hδ hU).trans hUδ
  have hδlam : lam * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hδ hU) hlam).trans hUlam
  have hCap (z : Bool) : CSeed ≤ if z then ET else E := by cases z <;> assumption
  have hAct z : plainActivity z ≤ activity z := by
    cases z
    · exact le_rfl
    · exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hq hU)
  have hact (z : Bool) : 0 ≤ (if z then q else 1 : ℝ) := by cases z <;> simp [hq]
  have hActEq z : plainActivity z = ENNReal.ofReal (if z then q else 1) := by cases z <;> simp [plainActivity]
  have hSide' Z (hZ : Z = X ∨ Z = Y) n (hn : n ≤ J) z :
      let s := infraredScale D.shell n
      Env (item5RelativeOccurrenceRow (Z.addressRemainder n) (A.remainder Z n 0)
        F (weight z) κ b s s) (ENNReal.ofReal ((if z then q else 1) * g n) *
          ENNReal.ofReal (if z then BT else B)) := by
    intro s
    refine (hSide Z hZ n hn z).of_le (fun _ _ => le_rfl) (le_of_eq ?_)
    have hg : 0 ≤ g n := by unfold g item5UnitProfile memory; split <;> positivity
    rw [← ENNReal.ofReal_mul (mul_nonneg (hact z) hg)]
  have hPrice (n : ℕ) (hn : n ≤ J) z {R : ENNReal}
      (hR : R ≤ ENNReal.ofReal (max CZ.toReal CP)) :
      R * plainActivity z * ENNReal.ofReal (a n * g n) ≤
        activity z * (ENNReal.ofReal (a n * memory (1 / 2) (n + 1) n) *
          ENNReal.ofReal (g (n + 1))) * cap z := by
    have ha := (hDiff.2.2.2 n hn).1
    let M := max CZ.toReal CP
    have hM₀ : 0 ≤ M := ENNReal.toReal_nonneg.trans (le_max_left ..)
    have hm : 0 ≤ a n * memory (1 / 2) (n + 1) n := by unfold memory; positivity
    have hg : 0 ≤ g n := by unfold g item5UnitProfile memory; split <;> positivity
    have hp : ENNReal.ofReal (a n * g n) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (3 / 4 : ℝ)) *
          (ENNReal.ofReal (a n * memory (1 / 2) (n + 1) n) * ENNReal.ofReal (g (n + 1))) := by
      rw [← ENNReal.ofReal_mul hm,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ (3 / 4 : ℝ)), mul_comm (a n) (g n)]
      exact ENNReal.ofReal_le_ofReal (uniformUnitSeed_price ha)
    have hconstant : R * ENNReal.ofReal ((2 : ℝ) ^ (3 / 4 : ℝ)) ≤ cap z := by
      refine (mul_le_mul_left hR _).trans ?_
      rw [← ENNReal.ofReal_mul hM₀]
      apply ENNReal.ofReal_le_ofReal
      change M * (2 : ℝ) ^ (3 / 4 : ℝ) ≤ if z then ET else E
      rw [mul_comm M]
      exact (le_max_right CE.toReal _ : (2 : ℝ) ^ (3 / 4 : ℝ) * M ≤ CSeed).trans (hCap z)
    calc
      _ ≤ R * activity z * (ENNReal.ofReal ((2 : ℝ) ^ (3 / 4 : ℝ)) *
          (ENNReal.ofReal (a n * memory (1 / 2) (n + 1) n) * ENNReal.ofReal (g (n + 1)))) :=
        mul_le_mul' (mul_le_mul_right (hAct z) R) hp
      _ = activity z * (ENNReal.ofReal (a n * memory (1 / 2) (n + 1) n) *
          ENNReal.ofReal (g (n + 1))) * (R * ENNReal.ofReal ((2 : ℝ) ^ (3 / 4 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_right hconstant _
  have hSeedEnv z :
      let t := infraredScale D.shell (c + 1)
      Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y (c + 1))
        (A.marked X Y (c + 1) 0) F (weight z) κ b t t)
        (activity z * (ENNReal.ofReal (d (c + 1)) * ENNReal.ofReal (g (c + 1))) * cap z) := by
    intro t
    cases birth with
    | none =>
      have h := endpoint AD P Q k e v w J F tags (hValid 0) hτ hwide hrate hbb
        hδ hδ₁ hq hδlam hP hQ hDiff hPT hQT z
      have he : (P.toPrimitive.withUnitSource k e v w).replaceBefore
          (Q.toPrimitive.withUnitSource k e v w) 0 = Y :=
        (P.toPrimitive.withUnitSource_replaceBefore Q.toPrimitive k e v w 0).symm
      rw [he] at h
      refine h.of_le (fun _ _ => le_rfl) ?_
      have hC : CE ≤ cap z := by
        rw [← ENNReal.ofReal_toReal hCE.ne]
        exact ENNReal.ofReal_le_ofReal ((le_max_left .. : CE.toReal ≤ CSeed).trans (hCap z))
      exact ((mul_le_mul_left (mul_le_mul' hC (hAct z)) _)).trans_eq (by
        unfold d c g
        simp only [Option.elim, Option.getD]
        ac_rfl)
    | some n =>
      cases n with
      | zero =>
        have h := shellZero AD P Q k e v w J F tags (hValid 0) hτ hwide hrate hbb
          hδ hq hz hCardδ hCardlam hP hQ hDiff hQT z
        let X' := (P.toPrimitive.withUnitSource k e v w).replaceBefore (Q.toPrimitive.withUnitSource k e v w) 0
        let Y' := (P.toPrimitive.withUnitSource k e v w).replaceBefore (Q.toPrimitive.withUnitSource k e v w) 1
        have hX : X' = X := (P.toPrimitive.withUnitSource_replaceBefore Q.toPrimitive k e v w 0).symm
        have hY : Y' = Y := (P.toPrimitive.withUnitSource_replaceBefore Q.toPrimitive k e v w 1).symm
        change Env (item5RelativeOccurrenceRow (X'.addressRemainderChange Y' 1)
          (A.marked X' Y' 1 0) F (weight z) κ b t t) _ at h
        rw [hX, hY] at h
        refine h.of_le (fun _ _ => le_rfl) (hPrice 0 (Nat.zero_le J) z ?_)
        nth_rw 1 [← ENNReal.ofReal_toReal hCZ.ne]
        exact ENNReal.ofReal_le_ofReal (le_max_left ..)
      | succ n =>
        let t' := n + 1
        let X' := (P.toPrimitive.withUnitSource k e v w).replaceBefore (Q.toPrimitive.withUnitSource k e v w) t'
        let Y' := (P.toPrimitive.withUnitSource k e v w).replaceBefore (Q.toPrimitive.withUnitSource k e v w) (t' + 1)
        have hX : X' = X := (P.toPrimitive.withUnitSource_replaceBefore Q.toPrimitive k e v w t').symm
        have hY : Y' = Y := (P.toPrimitive.withUnitSource_replaceBefore Q.toPrimitive k e v w (t' + 1)).symm
        have hn : t' ≤ J := hBirth
        have hOrd' Z (hZ : Z = X' ∨ Z = Y') z :
            Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z t' F τ (keep z)) κ b
              (infraredScale D.shell t') (infraredScale D.shell t') ≤
              ENNReal.ofReal (B₀ * (if z then q else δ)) := by
          rcases hZ with rfl | rfl
          · rw [hX]
            have he : emptyBirthPredecessorRows X t' F τ (keep z) = emptyBirthPredecessorRows old t' F τ (keep z) := by
              funext r
              unfold emptyBirthPredecessorRows X
              rw [old.withUnitSource_addressRemainder_nil t' k e v w r.slot rfl]
            rw [he]
            exact hOrd old (Or.inl rfl) t' hn z
          · rw [hY]
            have he : emptyBirthPredecessorRows Y t' F τ (keep z) = emptyBirthPredecessorRows new t' F τ (keep z) := by
              funext r
              unfold emptyBirthPredecessorRows Y
              rw [new.withUnitSource_addressRemainder_nil t' k e v w r.slot rfl]
            rw [he]
            exact hOrd new (Or.inr rfl) t' hn z
        have hPred Z (hZ : Z = X' ∨ Z = Y') z o (ho : o ≤ 0) :
            let s := infraredScale D.shell t'
            Env (item5RelativeOccurrenceRow (Z.addressRemainder t') (A.remainder Z t' o)
              F (weight z) κ b s s) (ENNReal.ofReal ((if z then q else 1) * g t' ^ (o + 1) * Bmax)) := by
          intro s
          have he := Nat.eq_zero_of_le_zero ho
          subst o
          have hz : Z = X ∨ Z = Y := by simpa only [hX, hY] using hZ
          refine (hSide Z hz t' hn z).of_le (fun _ _ => le_rfl) (ENNReal.ofReal_le_ofReal ?_)
          simp only [zero_add, pow_one]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hact z) ?_)
          · cases z
            · exact le_max_left ..
            · exact le_max_right ..
          · unfold g item5UnitProfile memory
            split <;> positivity
        have h := shellPositive AD hJet P Q k e v w n J F tags hn (hValid (n + 1)) hτ hrate hδ hq hz hzδ
          hCompδ hComplam hP hQ hDiff hPT hQT hOrd' hPred z
        change Env (item5RelativeOccurrenceRow (X'.addressRemainderChange Y' (t' + 1))
          (A.marked X' Y' (t' + 1) 0) F (weight z) κ b t t) _ at h
        rw [hX, hY] at h
        refine h.of_le (fun _ _ => le_rfl) ?_
        have hmono : ENNReal.ofReal CP ≤ ENNReal.ofReal (max CZ.toReal CP) :=
          ENNReal.ofReal_le_ofReal (le_max_right ..)
        calc
          _ = ENNReal.ofReal ((CP * (if z then q else 1)) * (a t' * g t')) := by
            apply congrArg ENNReal.ofReal
            simp only [zero_add, pow_one]
            unfold g t'
            ring
          _ = ENNReal.ofReal CP * plainActivity z * ENNReal.ofReal (a t' * g t') := by
            rw [ENNReal.ofReal_mul (mul_nonneg hCP.le (hact z)), ENNReal.ofReal_mul hCP.le, hActEq]
          _ ≤ _ := hPrice t' hn z hmono
  have hOut := memoryStep AD P Q k e v w J birth hBirth F tags hP hPT hDiff hValid hτ hrate hb
    hc₁ hcΓ hM hδ hq hB₀ (hSeed.trans hE) (hSeed.trans hET) hCO hCT hB hBT hℓ₀ hℓ hz hzδ
    hratio hdegree (K := ENNReal.ofReal K) (by simpa using ENNReal.ofReal_le_ofReal hK)
    ENNReal.ofReal_lt_top hUδ hUlam
    (fun z => ENNReal.ofReal_le_ofReal (by
      cases z
      · exact (mul_le_mul_of_nonneg_left (le_max_left COrd CTag) (by norm_num)).trans
          ((le_max_left ..).trans (le_max_right ..))
      · exact (mul_le_mul_of_nonneg_left (le_max_right COrd CTag) (by norm_num)).trans
          ((le_max_left ..).trans (le_max_right ..))))
    (fun z => by
      cases z
      · simp only [Bool.false_eq_true, ite_false]
        rw [← ENNReal.ofReal_add hB hS]
        exact ENNReal.ofReal_le_ofReal (((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..))
      · simp only [ite_true, add_zero]
        exact ENNReal.ofReal_le_ofReal (((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)))
    (contract δ hδ hδε) hOrd hMark hSide' hSeedEnv j hj hJ tag
  have hg : 0 ≤ g (j + 1) := by unfold g item5UnitProfile memory; split <;> positivity
  have hd : 0 ≤ d (j + 1) := by
    have ha : 0 ≤ birth.elim aIn a := by
      cases birth with
      | none => exact hDiff.1
      | some n => exact (hDiff.2.2.2 n hBirth).1
    unfold d memory
    positivity
  refine hOut.of_le (fun _ _ => le_rfl) (le_of_eq ?_)
  have hfact : activity tag = ENNReal.ofReal (if tag then U * q else 1) := by cases tag <;> simp [activity]
  change activity tag * (ENNReal.ofReal (d (j + 1)) * ENNReal.ofReal (g (j + 1))) * cap tag = _
  have hac : 0 ≤ (if tag then U * q else 1 : ℝ) := by cases tag <;> simp [mul_nonneg hU₀ hq]
  rw [hfact, ← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_mul hac,
    ← ENNReal.ofReal_mul (mul_nonneg hac (mul_nonneg hd hg))]
  congr 1
  ring

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
