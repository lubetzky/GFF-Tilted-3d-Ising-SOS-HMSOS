-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveProfileTrim
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileAllDepth
public import TiltedIsing.Impl.RG.RouteBUniformItem5SourceSide

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveSideSuccessor
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialAdmissible
import Mathlib.Tactic

/-! # Uniform one-sided Item 5 fixed-edge profiles -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (inheritedSingletonConstant)

/-- The positive successor propagates a source profile to the actual trimmed
remainder on the original cutoff. A profile value of zero gives a zero
remainder envelope at the next depth. Both tag choices use the same
coefficient on the diagonal. -/
theorem physical_sourceRemainder_profileEnv_step_of_admissible :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
    ∃ C : ℝ, 0 < C ∧
    ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
    ∀ (P : Item5PrescribedExpansion D) (X : Item5PrimitivePrefix D)
      {κWide τ b bWide ρ Cend Cz Cs Cprofile c₁ cΓ M δ η q B₀ ℓ : ℝ} {J m : ℕ},
    X.history = P.history → X.paired = P.toPrimitive.paired → SourceLaw X.initial →
    P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
    ∀ (tags : Set (Option ℕ)), P.OrdinaryEndpointBudget κWide bWide J tags q →
    0 ≤ τ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
    1 ≤ b → 0 ≤ c₁ → 0 < cΓ → 0 ≤ M → 0 ≤ Cprofile → 0 ≤ δ → 0 ≤ q → 0 ≤ B₀ →
    Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
    4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
    0 < ℓ → ℓ ≤ 1 / 192 → Cz * δ ^ 2 ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)) →
    ∀ (F : Item5Cutoff) (j : ℕ), j + 1 ≤ J → D.sampler.Valid D.shell (j + 2) →
    ∀ (G : ℝ), 0 ≤ G → (∀ e v w, ‖X.source (j + 1) e v w‖ ≤ Cprofile * G) →
    ∀ (B : Bool → ℕ → ℝ) (K : ℝ), 1 ≤ K →
    (∀ tag u, u ≤ m → 0 ≤ B tag u) →
    (∀ tag u, u < m → B tag u + (if tag = false ∧ u = 0 then inheritedSingletonConstant b Cprofile else 0) ≤ K) →
    let n := j + 1
    let s := infraredScale D.shell n
    let t := infraredScale D.shell (n + 1)
    let keep (tag : Bool) : List (Option ℕ) → Prop :=
      if tag then fun ts => ∃ v ∈ ts, v ∈ tags else fun _ => True
    let w tag := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
    let U := max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M)
    let lam := c₁ / cΓ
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
          item5SideForcing C lam U b Cprofile L))) := by
  obtain ⟨cap, hcap, htrim⟩ := Item5PrimitivePrefix.physical_remainder_env_of_predecessor_and_nonCarry
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C₀, hCfin, hC₁, htrim⟩ := htrim κ hκ hκcap
  let C := C₀.toReal
  have hC₀ : ENNReal.ofReal C = C₀ := ENNReal.ofReal_toReal hCfin
  have hC : 0 < C := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hC₁)) hCfin
  refine ⟨C, hC, ?_⟩
  classical
  intro AD D P X κWide τ b bWide ρ Cend Cz Cs Cprofile c₁ cΓ M δ η q B₀ ℓ J m hHistory hPairing hLaw hP tags hTags
    hτ hrate hb hc₁ hcΓ hM hCs hδ hq hB₀ hsmall hzδ hdegree hℓ₀ hℓ hℓsmall
    F j hj hv G hG hSource B K hK hB hLower n s t keep w U lam activity L hUδ hLamδ hOrd hPred tag
  let S := inheritedSingletonConstant b Cprofile
  have hS : 0 ≤ S := by unfold S inheritedSingletonConstant; positivity
  have hU : 1 ≤ U := le_max_left _ _
  have hU₀ : 0 ≤ U := zero_le_one.trans hU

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
  have hWick := P.sourceWick_profileEnv_of_admissible X hHistory hPairing (G := G) hP tags hTags hκ.le hτ hrate hb
    hc₁ hcΓ hM hCs hδ hq hB₀ hsmall hzδ hdegree F j hj hSource side hK' ENNReal.ofReal_lt_top
    hE hET hLower' hFull hUδ hLamδ hOrd hPred' tag
  have hInput := X.nonCarryTrimInput_env_of_wick_and_sourceActivity n m F τ (keep tag)
    (zero_le_one.trans hb) hSource hWick
  have hz : ‖(X.history n).2‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)) := by
    rw [hHistory]
    exact (hP.2.2.2.2.2.2 n hj).2.1.trans hℓsmall
  have hNext := htrim AD X hLaw j hv F m b ℓ (w tag)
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
    (3 * ENNReal.ofReal (b ^ 2 / 2 * (Cprofile * G)))
  have hlocalMass : localMass = ENNReal.ofReal (S / 2 * G) := by
    unfold localMass S inheritedSingletonConstant
    have he : 2 * (Fintype.card (Fin 2 → JetLeg) : ℝ) * (3 * (b ^ 2 / 2 * Cprofile)) / 2 * G =
        (Fintype.card (Fin 2 → JetLeg) : ℝ) * (3 * (b ^ 2 / 2 * (Cprofile * G))) := by ring
    rw [he]
    conv_rhs =>
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (Fintype.card (Fin 2 → JetLeg) : ℝ)),
        ENNReal.ofReal_mul (by norm_num : 0 ≤ (3 : ℝ)),
        ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  have hLocal : (if m = 0 ∧ keep tag [] then localMass else 0) ≤
      ENNReal.ofReal (activity tag * G ^ (m + 1) * S) := by
    by_cases hm : m = 0
    · subst m
      cases tag
      · simp only [activity, Bool.false_eq_true, ite_false, keep, true_and,
          ite_true, zero_add, pow_one, one_mul, hlocalMass]
        apply ENNReal.ofReal_le_ofReal
        rw [mul_comm G S]
        exact mul_le_mul_of_nonneg_right (by linarith only [hS]) hG
      · simp [keep]
    · simp [hm]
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
          item5SideForcing C lam U b Cprofile L := by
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

/-- Seed the unit profile before and after the first trim. The positive
child at shell zero uses its anchor-uniform local envelope, while each
empty child uses the ordinary endpoint with its own tag. -/
theorem physical_unitSourceRemainder_seedEnv_of_admissible
    {c₁ cΓ M : ℝ} (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
    ∀ b, 1 ≤ b → 4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
    ∃ seed : ℝ, 0 < seed ∧
    ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
    ∀ (P : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κWide τ bWide δ q ρ Cend Cz Cs η : ℝ} {J : ℕ},
      D.sampler.Valid D.shell 1 → 0 ≤ τ → κ + 12 * τ ≤ κWide →
      (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
      0 ≤ δ → δ ≤ 1 → 0 ≤ q → c₁ / cΓ * δ ≤ 1 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      let X := P.toPrimitive.withUnitSource k e v w
      let keep (tag : Bool) : List (Option ℕ) → Prop :=
        if tag then fun ts => ∃ a ∈ ts, a ∈ tags else fun _ => True
      ∀ n ≤ 1, ∀ tag, let s := infraredScale D.shell n
        Env (item5RelativeOccurrenceRow (X.addressRemainder n)
          (D.item5PositiveAddressTransport.remainder X n 0) F
          (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b s s)
          (ENNReal.ofReal ((if tag then q else 1) * item5UnitProfile k n * seed)) := by
  obtain ⟨cap, hcap, trim⟩ := Item5PrimitivePrefix.physical_addressRemainder_canonicalTrim_env_of_valid
  refine ⟨cap, hcap, fun κ hκ hκcap b hb hdegree => ?_⟩
  obtain ⟨K, hK, _, trim⟩ := trim κ hκ hκcap
  let lam := c₁ / cΓ
  let S := inheritedSingletonConstant b 1
  let U := item5SourceUnaryCost cΓ b
  let L := ENNReal.ofReal (2 * lam) + item5SourceAllocationCount lam 0
  let W := 1 + ENNReal.ofReal U + L
  have hS : 0 ≤ S := by unfold S inheritedSingletonConstant; positivity
  have hU : 0 ≤ U := item5SourceUnaryCost_nonneg hcΓ.le
  have hW : W < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩,
      ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, item5SourceAllocationCount_lt_top lam 0⟩⟩
  have hKW : K * W < ⊤ := ENNReal.mul_lt_top hK.lt_top hW
  let seed := (1 + (K * W).toReal * (2 : ℝ) ^ (1 / 4 : ℝ)) * S + 1
  refine ⟨seed, by unfold seed; positivity, ?_⟩
  intro AD D P k e v w F tags κWide τ bWide δ q ρ Cend Cz Cs η J hv hτ hwide hrate hbb
    hδ hδ₁ hq hsmall hP hTag X keep n hn tag t
  let s := infraredScale D.shell 0
  let weight := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
  let Q := if tag then ENNReal.ofReal q else 1
  let G := ENNReal.ofReal (item5UnitProfile k 0 * S)
  have hG : 0 ≤ item5UnitProfile k 0 := by unfold item5UnitProfile memory; split <;> positivity
  have hz : (X.history 0).2 = 0 := hP.1
  have hpair : X.paired 0 = P.oldPair 0 := by
    change rescalePairing (P.oldPair 0) (1 + (P.history 0).2) = _
    rw [hP.1, add_zero, item5_rescalePairing_one]
  have hPrim := (hP.2.2.2.2.2.2 0 (Nat.zero_le J)).2.2.2.2
  have hBranchControl : D.item5ShellControl 0 (X.paired 0)
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M := by
    rw [hpair]
    exact KernelChart.item5ShellControl_initial_lowerRate (by positivity) hrate hPrim
  have hUnaryControl : Nonempty (JetKernelTreeShellControl (P.oldPair 0) κWide s c₁ cΓ) := by
    cases hloc : D.loc <;> simpa only [KernelChart.item5ShellControl, hloc] using hPrim
  obtain ⟨S₀⟩ := hUnaryControl
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hOrd : wickJoinedNormAt X.ordinary κWide b s ≤ ENNReal.ofReal δ :=
    (joinedEndpoint_le_of_degree _ (zero_le_one.trans hb) hbb hs).trans hP.2.1
  have hOrdTag (ht : none ∈ tags) : wickJoinedNormAt X.ordinary κWide b s ≤ ENNReal.ofReal q :=
    (joinedEndpoint_le_of_degree _ (zero_le_one.trans hb) hbb hs).trans (hTag.1 ht)
  have hPred (a : Bool) : Env (item5RelativeOccurrenceRow (X.addressRemainder 0)
      (D.item5PositiveAddressTransport.remainder X 0 0) F
      (Item5AddressFamily.allSegmentsWeight D τ (keep a)) κ b s s) (if a then 0 else G) := by
    refine (P.toPrimitive.withUnitSource_initialSourceOccurrence_env k e v w
      (zero_le_one.trans hb) hτ hwide F (keep a)).of_le (fun _ _ => le_rfl) ?_
    cases a
    · simp only [keep, Bool.false_eq_true, ite_false, ite_true]
      rw [show (if k = 0 then 1 else 0 : ℝ) = item5UnitProfile k 0 by
        by_cases hk : k = 0 <;> simp [hk, item5UnitProfile, memory]]
      unfold G S inheritedSingletonConstant
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [mul_nonneg (show 0 ≤ (Fintype.card (Fin 2 → JetLeg) : ℝ) *
        (3 * (b ^ 2 / 2)) by positivity) hG]
    · simp [keep]
  have hQ : Q = ENNReal.ofReal (if tag then q else 1) := by cases tag <;> simp [Q]
  have hq' : 0 ≤ (if tag then q else 1 : ℝ) := by cases tag <;> simp [hq]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · refine (hPred tag).of_le (fun _ _ => le_rfl) ?_
    cases tag
    · simp only [Bool.false_eq_true, ite_false, one_mul, G]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (by unfold seed; nlinarith only [hS,
        (mul_nonneg (ENNReal.toReal_nonneg (a := K * W))
          (show 0 ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * S by positivity))]) hG
    · exact zero_le
  have hUnaryReserve :
      1 / Real.sqrt (2 * ‖1 + (X.history 0).2‖) + Real.sqrt cΓ / b ≤ 4 / 5 := by
    rw [hz, add_zero, norm_one]
    exact jetKernelOneStep_history_self_reserve _ _ (by norm_num) hdegree
  have hBranchReserve : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have hroot : (5 / 4 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hinv : 1 / Real.sqrt 2 ≤ (4 / 5 : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hκw : κ ≤ κWide := by linarith
  have hp : X.paired 0 = rescalePairing (P.oldPair 0) (1 + (X.history 0).2) := rfl
  have hUnary := X.unchangedWickUnary_env_of_shellControl 0 0 hκ.le (zero_lt_one.trans_le hb) F weight
    (S₀.lowerRate hκ.le hκw) hp
    (by rw [hz, add_zero]; exact one_ne_zero) hUnaryReserve (hPred tag)
  let pivot (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)) :
      Fin (d.family.words i).length := ⟨0, by rw [d.length i]; omega⟩
  have hBranch := Item5UntouchedRootedLabel.untouchedWickBranch_initial_env_of_predecessorEnvelope
    X hz [e] rfl pivot F tags (G := G) ENNReal.ofReal_lt_top hκ.le hτ (zero_lt_one.trans_le hb)
    hwide hc₁ hcΓ hM hδ hδ₁ hsmall hBranchReserve hBranchControl hOrd hOrdTag
    (fun o a ho => by
      have he : o = 0 := Nat.eq_zero_of_le_zero ho
      subst o
      simpa only [zero_add, pow_one] using hPred a) tag
  have hBranch' : Env (item5RelativeOccurrenceRow (X.unchangedWickAddresses 0 false)
      (X.unchangedWickTransport 0 0) F weight κ b s t) (Q * G * L) := by
    refine hBranch.of_le (fun _ _ => le_rfl) ?_
    change Q * G ^ [e].length * ((if tag then ENNReal.ofReal (2 * lam)
      else ENNReal.ofReal (2 * lam * δ)) + _) ≤ _
    rw [show [e].length = 1 by rfl, pow_one]
    apply mul_le_mul_right
    change (if tag then ENNReal.ofReal (2 * lam)
      else ENNReal.ofReal (2 * lam * δ)) + item5SourceAllocationCount lam 0 ≤ L
    apply add_le_add ?_ le_rfl
    cases tag
    · exact ENNReal.ofReal_le_ofReal (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ₁
          (mul_nonneg zero_le_two (div_nonneg hc₁ hcΓ.le)))
    · exact le_rfl
  have hWick := X.unchangedWick_env_of_arity 0 0 F τ (keep tag) hUnary hBranch'
  have hField := X.addressField_initial_env_of_wick_and_endpoint hz F 0 τ (keep tag)
    (zero_le_one.trans hb) (hPred tag) hWick
  have hOut := trim AD X 0 hv F 0 b τ (keep tag) (zero_lt_one.trans_le hb) _ hField
  refine hOut.of_le (fun _ _ => le_rfl) ?_
  have hE : (if tag then 0 else G) ≤ Q * G := by cases tag <;> simp [Q]
  have hU' : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (0 + 1 : ℕ) * U) ≤ ENNReal.ofReal U := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_of_le_one_left hU (by norm_num)
  calc
    _ ≤ K * (Q * G + (ENNReal.ofReal U * (Q * G) + Q * G * L)) :=
      mul_le_mul_right (add_le_add hE (add_le_add (mul_le_mul' hU' hE) le_rfl)) K
    _ = Q * (G * (K * W)) := by unfold W; ring
    _ = ENNReal.ofReal ((if tag then q else 1) * (item5UnitProfile k 0 * S * (K * W).toReal)) := by
      rw [hQ]
      unfold G
      conv_lhs => rw [← ENNReal.ofReal_toReal hKW.ne]
      simp only [← ENNReal.ofReal_mul (mul_nonneg hG hS), ← ENNReal.ofReal_mul hq']
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc (if tag then q else 1) (item5UnitProfile k 1) seed]
      apply mul_le_mul_of_nonneg_left _ hq'
      have hP := item5UnitProfile_succ k 0
      have hBirth : 0 ≤ (if k = 0 + 1 then 1 else 0 : ℝ) := by split <;> norm_num
      have hDecay : 0 < (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
      have hRec : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * item5UnitProfile k 0 ≤ item5UnitProfile k 1 := by
        rw [hP]; exact le_add_of_nonneg_right hBirth
      have hCancel : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ (1 / 4 : ℝ) = 1 := by
        rw [← Real.rpow_add (by norm_num)]; norm_num
      calc
        _ = ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * item5UnitProfile k 0) *
            ((2 : ℝ) ^ (1 / 4 : ℝ) * S * (K * W).toReal) := by
          linear_combination -item5UnitProfile k 0 * S * (K * W).toReal * hCancel
        _ ≤ item5UnitProfile k 1 * ((2 : ℝ) ^ (1 / 4 : ℝ) * S * (K * W).toReal) :=
          mul_le_mul_of_nonneg_right hRec (by positivity)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ ((mul_nonneg hDecay.le hG).trans hRec)
          have he : seed = (2 : ℝ) ^ (1 / 4 : ℝ) * S * (K * W).toReal + (S + 1) := by
            unfold seed
            ring
          rw [he]
          exact le_add_of_nonneg_right (add_nonneg hS zero_le_one)

/-- The one-sided unit envelope on the original cutoff follows from the
ordinary cutoff bound. The tagged and untagged constants are fixed before
the unit's birth shell, the prefix, and the cutoff. -/
theorem physical_unitSourceRemainder_profileEnv_allDepth_of_ordinaryCutoff
    {c₁ cΓ M : ℝ}
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
    ∃ C : ℝ, 0 < C ∧
    ∀ {b B₀ ε : ℝ}, 1 ≤ b → 0 ≤ B₀ →
      4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
      let lam := c₁ / cΓ
      let U := max 1 (B₀ + (6 * b ^ 2 + 5 * b ^ 4))
      item5SideDiagonal C cΓ b lam U ε < (2 : ℝ) ^ (-(1 / 4 : ℝ)) →
      ∃ B BT : ℝ, 0 ≤ B ∧ 0 ≤ BT ∧
        ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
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
  obtain ⟨capSeed, hcapSeed, seeds⟩ := physical_unitSourceRemainder_seedEnv_of_admissible hc₁ hcΓ hM
  obtain ⟨capStep, hcapStep, step⟩ := physical_sourceRemainder_profileEnv_step_of_admissible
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
  intro AD D P k e v w κWide τ bWide ρ Cend Cz Cs δ η q ℓ J hP tags hTags hτ hwide hrate hbb
    hδ hδε hq hsmall hzδ hℓ₀ hℓ hℓsmall hUδ hLamδ X keep weight activity F hOrd
  have hValid (j : ℕ) : D.sampler.Valid D.shell (j + 1) :=
    jetF54SamplingKernel_valid (physicalNativeShellChart AD) (j + 1)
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
    have h := seeds AD P k e v w F tags (hValid 0) hτ hwide hrate hbb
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
      have hNext := step AD P X (Cprofile := 1) (m := 0) rfl rfl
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
