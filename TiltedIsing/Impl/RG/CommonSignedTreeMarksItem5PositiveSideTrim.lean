-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveSideSuccessor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedStep

import Mathlib.Tactic

/-! # The triangular recurrence for the untouched positive remainder -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Item5BranchPlacementLabel (inheritedSingletonConstant)

/-- Coefficient of the same-order remainder in the positive induction.
The sharp inherited carry, self-contraction, and a full allocation
with ordinary siblings contribute separately. -/
@[expose] noncomputable def item5SideDiagonal (C cΓ b lam U δ : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(15 / 16 : ℝ)) + C * (item5SourceUnaryCost cΓ b + 2 * lam * U ^ 2 * δ)

/-- Forcing from strict lower source orders, the direct local source,
and the singleton in a full untagged allocation. -/
@[expose] noncomputable def item5SideForcing (C lam U b Cs L : ℝ) : ℝ :=
  C * (inheritedSingletonConstant b Cs + U * (2 * lam * inheritedSingletonConstant b Cs + L))

namespace Item5PrescribedExpansion

/-- The untouched successor on the original cutoff is triangular in the
two tag choices. Its tagged off-diagonal cost comes from the branch with
a distinct ordinary tagged sibling. -/
theorem sourceRemainder_sideEnv_step_of_admissible (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
    ∃ C : ℝ, 0 < C ∧
    ∀ (P : Item5PrescribedExpansion D)
      {κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ η q B₀ ℓ : ℝ} {J m : ℕ},
    P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
    ∀ (tags : Set (Option ℕ)), P.OrdinaryEndpointBudget κWide bWide J tags q →
    0 ≤ τ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
    1 ≤ b → 0 ≤ c₁ → 0 < cΓ → 0 ≤ M → 0 ≤ Cs → 0 ≤ δ → 0 ≤ q → 0 ≤ B₀ → 0 ≤ η →
    Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
    4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
    0 < ℓ → ℓ ≤ 1 / 192 → Cz * δ ^ 2 ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)) →
    ∀ (F : Item5Cutoff) (j : ℕ), j + 1 ≤ J → D.sampler.Valid D.shell (j + 2) →
    ∀ (B : Bool → ℕ → ℝ) (K : ℝ), 1 ≤ K →
    (∀ tag u, u ≤ m → 0 ≤ B tag u) →
    (∀ tag u, u < m → B tag u + (if tag = false ∧ u = 0 then inheritedSingletonConstant b Cs else 0) ≤ K) →
    let X := P.toPrimitive
    let n := j + 1
    let s := infraredScale D.shell n
    let t := infraredScale D.shell (n + 1)
    let keep (tag : Bool) : List (Option ℕ) → Prop :=
      if tag then fun ts => ∃ v ∈ ts, v ∈ tags else fun _ => True
    let w tag := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
    let U := max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M)
    let lam := c₁ / cΓ
    let G := (2 : ℝ) ^ (η * (n : ℝ))
    let activity (tag : Bool) := if tag then q else 1
    let L := ((ENNReal.ofReal K) ^ (m + 3) * item5SourceAllocationCount lam m).toReal
    U * δ ≤ 1 → lam * (U * δ) ≤ 1 →
    (∀ tag, Item5OrdinaryRow.mass
      (fun r => (X.addressRemainder n r.slot).cutoffMass F (w tag)) κ b s s ≤
        ENNReal.ofReal (B₀ * (if tag then q else δ))) →
    (∀ u ≤ m, ∀ tag, Env (item5RelativeOccurrenceRow (X.addressRemainder n)
      (D.item5PositiveAddressTransport.remainder X n u) F (w tag) κ b s s)
      (ENNReal.ofReal (activity tag * G ^ (u + 1) * B tag u))) →
    ∀ tag, Env (item5RelativeOccurrenceRow (X.addressRemainder (n + 1))
      (D.item5PositiveAddressTransport.remainder X (n + 1) m) F (w tag) κ b t t)
      (ENNReal.ofReal (activity tag * G ^ (m + 1) *
        (item5SideDiagonal C cΓ b lam U δ * B tag m +
          (if tag then C * (2 * lam * U) * B false m else 0) +
          item5SideForcing C lam U b Cs L))) := by
  obtain ⟨cap, hcap, htrim⟩ := Item5PrimitivePrefix.remainder_env_of_predecessor_and_nonCarry D
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C₀, hCfin, hC₁, htrim⟩ := htrim κ hκ hκcap
  let C := C₀.toReal
  have hC₀ : ENNReal.ofReal C = C₀ := ENNReal.ofReal_toReal hCfin
  have hC : 0 < C := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hC₁)) hCfin
  refine ⟨C, hC, ?_⟩
  classical
  intro P κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ η q B₀ ℓ J m hP tags hTags
    hτ hrate hb hc₁ hcΓ hM hCs hδ hq hB₀ hη hsmall hzδ hdegree hℓ₀ hℓ hℓsmall
    F j hj hv B K hK hB hLower X n s t keep w U lam G activity L hUδ hLamδ hOrd hPred tag
  let S := inheritedSingletonConstant b Cs
  have hS : 0 ≤ S := by unfold S inheritedSingletonConstant; positivity
  have hU : 1 ≤ U := le_max_left _ _
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hG : 0 ≤ G := by unfold G; positivity
  have hGone : 1 ≤ G :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hη (Nat.cast_nonneg _))
  have hGpow : G ≤ G ^ (m + 1) := le_self_pow₀ hGone (Nat.succ_ne_zero _)

  let side (a : Bool) u := ENNReal.ofReal (B a u)
  let E := B false m + S
  let ET := B true m
  have hE : 0 ≤ E := add_nonneg (hB false m le_rfl) hS
  have hET : 0 ≤ ET := hB true m le_rfl
  have hact (a : Bool) : 0 ≤ activity a := by cases a <;> simp [activity, hq]
  have hactCast (a : Bool) : ENNReal.ofReal (activity a) = if a then ENNReal.ofReal q else 1 := by
    cases a <;> simp [activity]
  have hFactor (a : Bool) k (V : ℝ) :
      ENNReal.ofReal (activity a * G ^ k * V) =
        (if a then ENNReal.ofReal q else 1) * (ENNReal.ofReal G) ^ k * ENNReal.ofReal V := by
    rw [ENNReal.ofReal_mul (mul_nonneg (hact a) (pow_nonneg hG _)),
      ENNReal.ofReal_mul (hact a), hactCast, ENNReal.ofReal_pow hG]
  have hPred' u (hu : u ≤ m) a :
      Env (item5RelativeOccurrenceRow (X.addressRemainder n)
        (D.item5PositiveAddressTransport.remainder X n u) F (w a) κ b s s)
        ((if a then ENNReal.ofReal q else 1) * (ENNReal.ofReal G) ^ (u + 1) * side a u) :=
    hFactor a (u + 1) (B a u) ▸ hPred u hu a
  have hLower' a u (hu : u < m) :
      side a u + (if a = false ∧ u = 0 then ENNReal.ofReal S else 0) ≤ ENNReal.ofReal K := by
    have hh : ENNReal.ofReal (B a u + (if a = false ∧ u = 0 then S else 0)) ≤ ENNReal.ofReal K :=
      ENNReal.ofReal_le_ofReal (hLower a u hu)
    by_cases h : a = false ∧ u = 0
    · rw [ite_eq_left h, ENNReal.ofReal_add (hB a u hu.le) hS] at hh
      rw [ite_eq_left h]
      exact hh
    · rw [ite_eq_right h, add_zero] at hh ⊢
      exact hh
  have hFull : side false m + (if m = 0 then ENNReal.ofReal S else 0) ≤ ENNReal.ofReal E ∧
      side true m ≤ ENNReal.ofReal ET := by
    refine ⟨?_, le_rfl⟩
    rw [show ENNReal.ofReal E = side false m + ENNReal.ofReal S from
      ENNReal.ofReal_add (hB false m le_rfl) hS]
    exact add_le_add le_rfl (by split <;> simp)
  have hK' : 1 ≤ ENNReal.ofReal K := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hK
  have hSource := (hP.2.2.2.2.2.2 n hj).2.2.2.1
  have hWick := P.sourceWick_sideEnv_of_admissible hP tags hTags hκ.le hτ hrate hb
    hc₁ hcΓ hM hCs hδ hq hB₀ hsmall hzδ hdegree F j hj side hK' ENNReal.ofReal_lt_top
    hE hET hLower' hFull hUδ hLamδ hOrd hPred' tag
  have hInput := X.nonCarryTrimInput_env_of_wick_and_sourceActivity n m F τ (keep tag)
    (zero_le_one.trans hb) hSource hWick
  have hz := (hP.2.2.2.2.2.2 n hj).2.1.trans hℓsmall
  have hNext := htrim X hP.2.2.1 j hv F m b ℓ (w tag)
    (zero_lt_one.trans_le hb) hℓ₀ hℓ hz _ _ (hPred m le_rfl tag) hInput
  refine hNext.of_le (fun _ _ => le_rfl) ?_
  have hUcost := item5SourceUnaryCost_nonneg (b := b) hcΓ.le
  have hlam : 0 ≤ lam := div_nonneg hc₁ hcΓ.le
  have hLfinite : (ENNReal.ofReal K) ^ (m + 3) * item5SourceAllocationCount lam m < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
      (item5SourceAllocationCount_lt_top lam m)
  have hLreal : (ENNReal.ofReal K) ^ (m + 3) * item5SourceAllocationCount lam m =
      ENNReal.ofReal L := (ENNReal.ofReal_toReal hLfinite.ne).symm
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  let localMass : ENNReal := (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
    (3 * ENNReal.ofReal (b ^ 2 / 2 * (Cs * G)))
  have hlocalMass : localMass = ENNReal.ofReal (S / 2 * G) := by
    unfold localMass S inheritedSingletonConstant
    have he : 2 * (Fintype.card (Fin 2 → JetLeg) : ℝ) * (3 * (b ^ 2 / 2 * Cs)) / 2 * G =
        (Fintype.card (Fin 2 → JetLeg) : ℝ) * (3 * (b ^ 2 / 2 * (Cs * G))) := by ring
    rw [he]
    conv_rhs =>
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (Fintype.card (Fin 2 → JetLeg) : ℝ)),
        ENNReal.ofReal_mul (by norm_num : 0 ≤ (3 : ℝ)),
        ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  have hLocal : (if m = 0 ∧ keep tag [] then localMass else 0) ≤
      ENNReal.ofReal (activity tag * G ^ (m + 1) * S) := by
    cases tag
    · refine le_trans (b := localMass) (by split <;> simp) ?_
      rw [hlocalMass]
      apply ENNReal.ofReal_le_ofReal
      change S / 2 * G ≤ 1 * G ^ (m + 1) * S
      calc
        _ ≤ S * G := mul_le_mul_of_nonneg_right (by linarith) hG
        _ ≤ _ := by rw [one_mul, mul_comm S]; exact mul_le_mul_of_nonneg_right hGpow hS
    · simp [keep]
  let carry := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  let gain := G ^ (m + 1)
  let a := activity tag
  let c := item5SourceUnaryCost cΓ b
  let W := if tag then U * (2 * lam * (U * δ * ET + E) + L)
    else 2 * lam * (U * δ) * E + L
  have ha : 0 ≤ a := hact tag
  have hW : 0 ≤ W := by cases tag <;> simp only [W, Bool.false_eq_true, ite_false, ite_true] <;> positivity
  have hBel : 0 ≤ B tag m := hB tag m le_rfl
  have hBranch :
      (if tag then ENNReal.ofReal (U * q) else 1) * (ENNReal.ofReal G) ^ (m + 1) *
          ((if tag then ENNReal.ofReal (2 * lam * (U * δ * ET + E))
            else ENNReal.ofReal (2 * lam * (U * δ) * E)) +
            (ENNReal.ofReal K) ^ (m + 3) * item5SourceAllocationCount lam m) =
        ENNReal.ofReal (a * gain * W) := by
    rw [hLreal, ← ENNReal.ofReal_pow hG]
    cases tag <;> simp (disch := positivity) only [a, activity, gain, W, Bool.false_eq_true,
      ite_true, ite_false, ← ENNReal.ofReal_add, ← ENNReal.ofReal_mul, one_mul]
    rw [show q * G ^ (m + 1) * (U * (2 * lam * (U * δ * ET + E) + L)) =
      (U * q) * G ^ (m + 1) * (2 * lam * (U * δ * ET + E) + L) by ring]
  rw [hBranch, ← hFactor tag (m + 1) (B tag m), ← hC₀]
  refine (add_le_add le_rfl (mul_le_mul_right (add_le_add hLocal le_rfl) _)).trans ?_
  have hsettle :
      carry * B tag m + C * (S + (c * B tag m + W)) ≤
        item5SideDiagonal C cΓ b lam U δ * B tag m +
          (if tag then C * (2 * lam * U) * B false m else 0) +
          item5SideForcing C lam U b Cs L := by
    cases tag
    · simp only [Bool.false_eq_true, ite_false, add_zero]
      change carry * B false m + C * (S + (c * B false m +
          (2 * lam * (U * δ) * (B false m + S) + L))) ≤
          (carry + C * (c + 2 * lam * U ^ 2 * δ)) * B false m + C * (S + U * (2 * lam * S + L))
      have hmain : 2 * lam * (U * δ) * S ≤ U * (2 * lam * S) := by
        calc
          _ = (U * δ) * (2 * lam * S) := by ring
          _ ≤ 1 * (2 * lam * S) := mul_le_mul_of_nonneg_right hUδ (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right hU (by positivity)
      calc
        _ = (carry + C * (c + 2 * lam * U * δ)) * B false m +
            C * (S + (2 * lam * (U * δ) * S + L)) := by ring
        _ ≤ (carry + C * (c + 2 * lam * U ^ 2 * δ)) * B false m +
            C * (S + (U * (2 * lam * S) + U * L)) := by
          have hV : U ≤ U ^ 2 := by
            simpa only [pow_two] using le_mul_of_one_le_left hU₀ hU
          have hc' : 2 * lam * U * δ ≤ 2 * lam * U ^ 2 * δ := by gcongr
          exact add_le_add
            (mul_le_mul_of_nonneg_right (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (add_le_add le_rfl hc') hC.le)) (hB false m le_rfl))
            (mul_le_mul_of_nonneg_left (add_le_add le_rfl
              (add_le_add hmain (le_mul_of_one_le_left hL hU))) hC.le)
        _ = _ := by ring
    · change carry * B true m + C * (S + (c * B true m +
          U * (2 * lam * (U * δ * B true m + (B false m + S)) + L))) ≤
          (carry + C * (c + 2 * lam * U ^ 2 * δ)) * B true m +
            C * (2 * lam * U) * B false m + C * (S + U * (2 * lam * S + L))
      ring_nf
      exact le_rfl
  have hfactor :
      ENNReal.ofReal carry * ENNReal.ofReal (a * gain * B tag m) +
        ENNReal.ofReal C * (ENNReal.ofReal (a * gain * S) +
          (ENNReal.ofReal c * ENNReal.ofReal (a * gain * B tag m) +
            ENNReal.ofReal (a * gain * W))) =
        ENNReal.ofReal (a * gain * (carry * B tag m + C * (S + (c * B tag m + W)))) := by
    have hc : 0 ≤ c := hUcost
    have hcarry : 0 ≤ carry := by unfold carry; positivity
    simp (disch := positivity) only [← ENNReal.ofReal_add, ← ENNReal.ofReal_mul]
    congr 1
    ring
  rw [hfactor]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsettle (by positivity))

end Item5PrescribedExpansion
end TiltedIsing.Impl.RG.Packet3
