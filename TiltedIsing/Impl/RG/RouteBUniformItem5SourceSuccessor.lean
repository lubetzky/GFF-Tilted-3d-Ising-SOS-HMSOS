-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBUniformItem5SourceTrim
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedStep
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveInheritedStep
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveMarkedStep
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedStep
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveSideTrim
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveMarkedMemoryStep
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryCutoffEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent
import Mathlib.Tactic

/-! # Uniform marked and untouched source trim succession -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- The unchanged source remainder step uses one constant for the
noncarry trim on the physical Taylor charts. -/
theorem physical_remainder_env_of_predecessor_and_nonCarry :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ K : ENNReal, K ≠ ⊤ ∧ 1 ≤ K ∧
      ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
      ∀ (X : Item5PrimitivePrefix D) (_hX : SourceLaw X.initial)
        (j : ℕ), D.sampler.Valid D.shell (j + 2) →
      ∀ (F : Item5Cutoff) (m : ℕ) (b ℓ : ℝ)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal),
        0 < b → 0 < ℓ → ℓ ≤ 1 / 192 →
        ‖(X.history (j + 1)).2‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)) →
        let t := infraredScale D.shell (j + 2)
        let s := infraredScale D.shell (j + 1)
        let A := X.addressRemainder (j + 1)
        let T := D.item5PositiveAddressTransport
        ∀ carried other : ENNReal,
          Env (item5RelativeOccurrenceRow A (T.remainder X (j + 1) m) F w κ b s s) carried →
          Env (item5RelativeOccurrenceRow (X.nonCarryTrimInput (j + 1))
            (X.inheritedCarryTrimInputTransport (j + 1) m) F w κ b s t) other →
          Env (item5RelativeOccurrenceRow (X.addressRemainder (j + 2))
            (T.remainder X (j + 2) m) F w κ b t t)
            (ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * carried + K * other) := by
  obtain ⟨κ₀, hκ₀, hcolumns⟩ := Item5PositiveTrimColumn.physical_tsum_weight_le
  refine ⟨κ₀, hκ₀, fun κ hκ hk => ?_⟩
  obtain ⟨K, hK, hK₁, hcolumns⟩ := hcolumns κ hκ hk
  refine ⟨K, hK, hK₁, ?_⟩
  intro G D X hX j hv F m b ℓ w hb hℓ₀ hℓ hz t s A T carried other hCarry hOther
  let k := j + 1
  let M p := X.addressField k p A
  let I := Item5PositiveTrimOccurrence D k m (F.1.sourceTrim k) M
  let pull := X.inheritedCarryTrimInputTransport k
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hc := hcolumns G k b s hb hs (infraredScale_succ D.shell k).le m (F.1.sourceTrim k)
  have hLeft := X.inheritedCarryTrimRow_env_of_predecessor hX j m F w κ b ℓ
    hκ.le hb hℓ₀ hℓ hz hCarry
  have hRight := item5PositiveTrimRow_env_of_columnMass D k F
    (X.nonCarryTrimInput k) pull w κ b s t hb ht hc hOther
  have hL : Env (item5PositiveTrimRow D k F (X.inheritedCarryTrimInput k) pull w κ b t :
      Pt → I → ENNReal) _ := hLeft
  have hR : Env (item5PositiveTrimRow D k F (X.nonCarryTrimInput k) pull w κ b t :
      Pt → I → ENNReal) _ := hRight
  have hSelected : Env (item5PositiveTrimRow D k F M pull w κ b t : Pt → I → ENNReal) _ :=
    (hL.add hR).of_le (fun u o => (X.positiveTrimRow_eq_add k m F w κ b t u o).le) le_rfl
  exact item5RelativeOccurrenceRow_trimFamily_env_of_selected D k M
    (fun u => X.translateField k u (X.translateRemainder u k)) F w κ b t hSelected

/-- The chronological marked remainder uses the same uniform
noninherited trim constant. -/
theorem physical_markedRemainder_env_of_predecessor_and_nonInherited :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ K : ENNReal, K ≠ ⊤ ∧ 1 ≤ K ∧
      ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
      ∀ (X Y : Item5PrimitivePrefix D) (_hX : SourceLaw X.initial) (_hY : SourceLaw Y.initial)
        (j : ℕ), D.sampler.Valid D.shell (j + 2) →
      ∀ (F : Item5Cutoff) (m : ℕ) (b ℓ : ℝ)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal),
        0 < b → 0 < ℓ → ℓ ≤ 1 / 192 →
        ‖(Y.history (j + 1)).2‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)) →
        let t := infraredScale D.shell (j + 2)
        let s := infraredScale D.shell (j + 1)
        let A := X.addressRemainderChange Y (j + 1)
        let T := D.item5PositiveAddressTransport
        ∀ carried other : ENNReal,
          Env (item5RelativeOccurrenceRow A (T.marked X Y (j + 1) m) F w κ b s s) carried →
          Env (item5RelativeOccurrenceRow (X.markedNonInheritedTrimInput Y (j + 1))
            (X.markedInheritedTrimInputTransport Y (j + 1) m) F w κ b s t) other →
          Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y (j + 2))
            (T.marked X Y (j + 2) m) F w κ b t t)
            (ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * carried + K * other) := by
  obtain ⟨κ₀, hκ₀, hcolumns⟩ := Item5PositiveTrimColumn.physical_tsum_weight_le
  refine ⟨κ₀, hκ₀, fun κ hκ hk => ?_⟩
  obtain ⟨K, hK, hK₁, hcolumns⟩ := hcolumns κ hκ hk
  refine ⟨K, hK, hK₁, ?_⟩
  intro G D X Y hX hY j hv F m b ℓ w hb hℓ₀ hℓ hz t s A T carried other hCarry hOther
  let k := j + 1
  let M p := X.addressFieldChange Y k p (X.addressRemainder k) (Y.addressRemainder k) A
  let I := Item5PositiveTrimOccurrence D k m (F.1.sourceTrim k) M
  let pull := X.markedInheritedTrimInputTransport Y k
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hc := hcolumns G k b s hb hs (infraredScale_succ D.shell k).le m (F.1.sourceTrim k)
  have hLeft := X.markedInheritedTrimRow_env_of_predecessor Y hX hY j m F w κ b ℓ
    hκ.le hb hℓ₀ hℓ hz hCarry
  have hRight := item5PositiveTrimRow_env_of_columnMass D k F
    (X.markedNonInheritedTrimInput Y k) pull w κ b s t hb ht hc hOther
  have hL : Env (item5PositiveTrimRow D k F (X.markedInheritedTrimInput Y k) pull w κ b t :
      Pt → I → ENNReal) _ := hLeft
  have hR : Env (item5PositiveTrimRow D k F (X.markedNonInheritedTrimInput Y k) pull w κ b t :
      Pt → I → ENNReal) _ := hRight
  have hSelected : Env (item5PositiveTrimRow D k F M pull w κ b t : Pt → I → ENNReal) _ :=
    (hL.add hR).of_le (fun u o => (X.markedPositiveTrimRow_eq_add Y k m F w κ b t u o).le) le_rfl
  exact item5RelativeOccurrenceRow_trimFamily_env_of_selected D k M
    (fun u => X.translateFieldChange Y k u (X.translateRemainder u k)
      (Y.translateRemainder u k) (X.translateRemainderChange Y u k)) F w κ b t hSelected

/-- The uniform noninherited trim applies to the actual unary and
branching Wick rows. -/
theorem physical_markedRemainder_inherited_env_of_predecessor_and_wick :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ K : ENNReal, K ≠ ⊤ ∧ 1 ≤ K ∧
      ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
      ∀ (X Y : Item5PrimitivePrefix D) (_hX : SourceLaw X.initial) (_hY : SourceLaw Y.initial)
        (j : ℕ), D.sampler.Valid D.shell (j + 2) →
      X.history (j + 1) = Y.history (j + 1) →
      X.source (j + 1) = Y.source (j + 1) →
      ∀ (F : Item5Cutoff) (m : ℕ) (b ℓ : ℝ)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal),
        0 < b → 0 < ℓ → ℓ ≤ 1 / 192 →
        ‖(Y.history (j + 1)).2‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)) →
        let k := j + 1
        let t := infraredScale D.shell (k + 1)
        let s := infraredScale D.shell k
        let A := X.addressRemainderChange Y k
        let T := D.item5PositiveAddressTransport
        ∀ carried unary branch : ENNReal,
          Env (item5RelativeOccurrenceRow A (T.marked X Y k m) F w κ b s s) carried →
          Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y k true)
            (T.wick X Y k true m) F w κ b s t) unary →
          Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y k false)
            (T.wick X Y k false m) F w κ b s t) branch →
          Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y (k + 1))
            (T.marked X Y (k + 1) m) F w κ b t t)
            (ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * carried + K * (unary + branch)) := by
  obtain ⟨κ₀, hκ₀, hstep⟩ := physical_markedRemainder_env_of_predecessor_and_nonInherited
  refine ⟨κ₀, hκ₀, fun κ hκ hk => ?_⟩
  obtain ⟨K, hK, hK₁, hstep⟩ := hstep κ hκ hk
  refine ⟨K, hK, hK₁, ?_⟩
  intro G D X Y hX hY j hv hH hΓ F m b ℓ w hb hℓ₀ hℓ hz k t s A T carried unary branch hCarry hUnary hBranch
  exact hstep G X Y hX hY j hv F m b ℓ w hb hℓ₀ hℓ hz carried (unary + branch) hCarry
    (X.markedNonInheritedTrimInput_env_of_current Y k m hH hΓ F w κ b unary branch hUnary hBranch)

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (inheritedSingletonConstant)

/-- A chart-uniform coefficient controls the same-order contribution
in the untouched source recurrence. -/
theorem physical_sourceRemainder_sideEnv_step_of_admissible :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
    ∃ C : ℝ, 0 < C ∧
    ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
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
  obtain ⟨cap, hcap, htrim⟩ := Item5PrimitivePrefix.physical_remainder_env_of_predecessor_and_nonCarry
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C₀, hCfin, hC₁, htrim⟩ := htrim κ hκ hκcap
  let C := C₀.toReal
  have hC₀ : ENNReal.ofReal C = C₀ := ENNReal.ofReal_toReal hCfin
  have hC : 0 < C := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hC₁)) hCfin
  refine ⟨C, hC, ?_⟩
  classical
  intro A D P κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ η q B₀ ℓ J m hP tags hTags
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
  have hNext := htrim A X hP.2.2.1 j hv F m b ℓ (w tag)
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

/-- The marked recurrence admits a chart-uniform trim coefficient
at a common spatial rate. -/
theorem physical_sourceRemainder_markedMemory_step_of_predecessors :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ Ctrim : ℝ, 0 < Ctrim ∧
      ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
    ∀ (P Q : Item5PrescribedExpansion D)
        {κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ η q ℓ d B₀ Ctag₀ E ET K : ℝ} {J m : ℕ},
        P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        0 ≤ τ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
        1 ≤ b → 0 ≤ c₁ → 0 < cΓ → 0 ≤ M → 0 ≤ Cs →
        0 ≤ δ → 0 ≤ q → 0 ≤ d → 0 ≤ B₀ → 0 ≤ E → 0 ≤ ET →
        Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
        0 < ℓ → ℓ ≤ 1 / 192 → Cz * δ ^ 2 ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)) →
        4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
        ∀ (tags : Set (Option ℕ)), P.OrdinaryEndpointBudget κWide bWide J tags q →
        ∀ (F : Item5Cutoff) (j : ℕ), j + 1 ≤ J → D.sampler.Valid D.shell (j + 2) →
        ∀ (birth : Option ℕ), (∀ k, birth = some k → k < j + 1) →
        ∀ (B V : Bool → ℕ → ℝ), (∀ tag u, u ≤ m → 0 ≤ B tag u) →
        1 ≤ K → B₀ ≤ K → Ctag₀ ≤ K →
        (∀ tag u, u ≤ m → B tag u + (if tag then 0 else inheritedSingletonConstant b Cs) ≤ K) →
        (∀ tag u, u < m → V tag u ≤ K) →
        let old := birth.elim P.toPrimitive (P.toPrimitive.replaceBefore Q.toPrimitive)
        let new := P.toPrimitive.replaceBefore Q.toPrimitive (birth.elim 0 Nat.succ)
        let s := infraredScale D.shell (j + 1)
        let t := infraredScale D.shell (j + 2)
        let T := D.item5PositiveAddressTransport
        let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ v ∈ ts, v ∈ tags
        let w (tag : Bool) := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
        let N₀ (A : Item5RemainderSlot → Item5AddressFamily) (tag : Bool) :=
          Item5OrdinaryRow.mass (fun r => (A r.slot).cutoffMass F (w tag)) κ b s s
        let N (A : Item5RemainderSlot → Item5AddressFamily)
            (pull : Item5RelativeOccurrenceTransport A) (tag : Bool) (u : ℕ) (cap : ℝ) :=
          Env (item5RelativeOccurrenceRow A (pull u) F (w tag) κ b s s) (ENNReal.ofReal cap)
        let G := (2 : ℝ) ^ (η * (j + 1 : ℕ))
        let cap (tag : Bool) := if tag then ET else E
        let V' (tag : Bool) u := if u = m then cap tag else V tag u
        let activity (tag : Bool) := if tag then q else 1
        let U := max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M)
        let lam := c₁ / cΓ
        let L := ((ENNReal.ofReal K) ^ (m + 3) * item5SourceAllocationCount lam m).toReal + 1
        let Cb := max 1 (2 * lam * U ^ 2)
        let decay := (2 : ℝ) ^ (-(3 / 4 : ℝ))
        let gap := decay - (2 : ℝ) ^ (-(15 / 16 : ℝ))
        U * δ ≤ 1 → lam * (U * δ) ≤ 1 →
        Ctrim * ((item5SourceUnaryCost cΓ b + Cb * δ) * E + L) ≤ gap * E →
        Ctrim * ((item5SourceUnaryCost cΓ b + Cb * δ) * ET + Cb * E + U * L) ≤ gap * ET →
        (∀ Z : Item5PrimitivePrefix D, Z = old ∨ Z = new → ∀ tag,
          N₀ (Z.addressRemainder (j + 1)) tag ≤ ENNReal.ofReal (B₀ * (if tag then q else δ))) →
        (∀ tag, N₀ (old.addressRemainderChange new (j + 1)) tag ≤
          ENNReal.ofReal (d * activity tag * (if tag then Ctag₀ else B₀))) →
        (∀ Z : Item5PrimitivePrefix D, Z = old ∨ Z = new → ∀ tag u, u ≤ m →
          N (Z.addressRemainder (j + 1)) (T.remainder Z (j + 1)) tag u
            (activity tag * G ^ (u + 1) * B tag u)) →
        (∀ tag u, u ≤ m → N (old.addressRemainderChange new (j + 1))
          (T.marked old new (j + 1)) tag u (d * activity tag * G ^ (u + 1) * V' tag u)) →
        ∀ tag, Env (item5RelativeOccurrenceRow (old.addressRemainderChange new (j + 2))
          (T.marked old new (j + 2) m) F (w tag) κ b t t)
          (ENNReal.ofReal (decay * cap tag * activity tag * G ^ (m + 1) * d)) := by
  obtain ⟨κ₀, hκ₀, hstep⟩ := Item5PrimitivePrefix.physical_markedRemainder_inherited_env_of_predecessor_and_wick
  refine ⟨κ₀, hκ₀, fun κ hκ hk => ?_⟩
  obtain ⟨A, hA, hA₁, hstep⟩ := hstep κ hκ hk
  have htrim : 0 < A.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hA₁)) hA
  refine ⟨A.toReal, htrim, ?_⟩
  intro AD D P Q κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ η q ℓ d B₀ Ctag₀ E ET K J m
    hP hQ hτ hrate hb h₁ hΓ hM hCs hδ hq hd hB₀ hE hET hsmall hzδ hℓ₀ hℓ hratio hdegree
    tags hTag F j hj hv birth hbirth B V hB hK hK₀ hKt hKB hKV
    old new s t T keep w N₀ N G cap V' activity U lam L Cb decay gap hU hLam hPlain hTagged
    hOrd hOrdMark hSide hChanged
  have root : (1 : ℝ) ≤ Real.sqrt (Real.sqrt 2) :=
    Real.le_sqrt_of_sq_le (by simp)
  have hwide : κ ≤ κWide :=
    (le_add_of_nonneg_right hτ).trans ((le_mul_of_one_le_right (add_nonneg hκ.le hτ) root).trans hrate)
  have hG : 0 ≤ G := by unfold G; positivity
  have hU₀ : 0 ≤ U := zero_le_one.trans (le_max_left ..)
  have hL : 0 ≤ L := add_nonneg ENNReal.toReal_nonneg zero_le_one
  have hCb : 0 ≤ Cb := zero_le_one.trans (le_max_left ..)
  have hCu := item5SourceUnaryCost_nonneg (b := b) hΓ.le
  have lawOld : SourceLaw old.initial := by
    cases birth
    · exact hP.2.2.1
    · exact hQ.2.2.1
  have lawNew : SourceLaw new.initial := hQ.2.2.1
  obtain ⟨hHistory, hSource, _⟩ :=
    P.toPrimitive.inheritedCursors_current Q.toPrimitive (j + 1) birth hbirth
  have hNewHistory : new.history (j + 1) = P.history (j + 1) := by
    have hle : birth.elim 0 Nat.succ ≤ j + 1 := by
      cases birth with
      | none => exact Nat.zero_le _
      | some k => exact Nat.succ_le_of_lt (hbirth k rfl)
    simp only [new, Item5PrimitivePrefix.replaceBefore, Nat.not_lt.mpr hle, ite_false, toPrimitive]
  have hz : ‖(new.history (j + 1)).2‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)) := by
    rw [hNewHistory]
    exact (hP.2.2.2.2.2.2 (j + 1) hj).2.1.trans hratio
  obtain ⟨hBranch, hBranchTag⟩ := P.sourceWickBranch_env_of_admissible Q hP hκ.le hτ hrate
    hb h₁ hΓ hM hCs hδ hq hd hB₀ hE hET hsmall hzδ hdegree tags hTag F j hj birth hbirth
    B V hB hK hK₀ hKt hKB hKV hU hLam hOrd hOrdMark hSide hChanged
  have pred (tag : Bool) :
      N (old.addressRemainderChange new (j + 1)) (T.marked old new (j + 1)) tag m
        (cap tag * (activity tag * G ^ (m + 1) * d)) := by
    have h := hChanged tag m le_rfl
    rwa [show d * activity tag * G ^ (m + 1) * V' tag m =
        cap tag * (activity tag * G ^ (m + 1) * d) by simp only [V', ite_eq_left rfl]; ring] at h
  let forcing (tag : Bool) := if tag then Cb * E + U * L else L
  have branch (tag : Bool) :
      Env (item5RelativeOccurrenceRow (old.sourceWickAddresses new (j + 1) false)
        (T.wick old new (j + 1) false m) F (w tag) κ b s t)
        (ENNReal.ofReal ((Cb * δ * cap tag + forcing tag) * (activity tag * G ^ (m + 1) * d))) := by
    cases tag
    · have he : (Cb * δ * E + L) * G ^ (m + 1) * d =
          (Cb * δ * cap false + forcing false) * (activity false * G ^ (m + 1) * d) := by
        simp only [cap, forcing, activity, Bool.false_eq_true, ite_false, one_mul, mul_assoc]
      unfold L item5SourceAllocationCount at he
      with_reducible exact hBranch.of_le (fun _ _ => le_rfl) (le_of_eq (congrArg ENNReal.ofReal he))
    · have he : (Cb * δ * ET + Cb * E + U * L) * q * G ^ (m + 1) * d =
          (Cb * δ * cap true + forcing true) * (activity true * G ^ (m + 1) * d) := by
        simp only [cap, forcing, activity, ite_true, mul_assoc, ← add_assoc]
      unfold L item5SourceAllocationCount at he
      with_reducible exact hBranchTag.of_le (fun _ _ => le_rfl) (le_of_eq (congrArg ENNReal.ofReal he))
  intro tag
  let factor := activity tag * G ^ (m + 1) * d
  have hf : 0 ≤ factor := by
    have hact : 0 ≤ activity tag := by cases tag <;> simp [activity, hq]
    unfold factor
    positivity
  have hcap : 0 ≤ cap tag := by cases tag <;> simp [cap, hE, hET]
  have hforce : 0 ≤ forcing tag := by cases tag <;> simp only [forcing, Bool.false_eq_true, ite_true, ite_false] <;> positivity
  have hu := P.sourceWickUnary_env_of_admissible Q hP hκ.le hwide (zero_lt_one.trans_le hb)
    hsmall hdegree F τ m (keep tag) (j + 1) (Nat.succ_pos j) hj birth hbirth (pred tag)
  have hunary : Env (item5RelativeOccurrenceRow (old.sourceWickAddresses new (j + 1) true)
        (T.wick old new (j + 1) true m) F (w tag) κ b s t)
        (ENNReal.ofReal (item5SourceUnaryCost cΓ b * (cap tag * factor))) := by
    refine hu.of_le (fun _ _ => le_rfl) ?_
    rw [ENNReal.ofReal_mul hCu]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_of_le_one_left hCu (pow_le_one₀ (by norm_num) (by norm_num))
  let carry := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  have hcarry : 0 ≤ carry := by unfold carry; positivity
  have hout := hstep AD old new lawOld lawNew j hv hHistory hSource F m b ℓ (w tag)
    (zero_lt_one.trans_le hb) hℓ₀ hℓ hz _ _ _ (pred tag) hunary (branch tag)
  refine hout.of_le (fun _ _ => le_rfl) ?_
  have hbound : A.toReal * ((item5SourceUnaryCost cΓ b + Cb * δ) * cap tag + forcing tag) ≤
      gap * cap tag := by
    cases tag
    · exact hPlain
    · simpa only [cap, forcing, ite_true, ← add_assoc] using hTagged
  have hbranch : 0 ≤ (Cb * δ * cap tag + forcing tag) * factor := by positivity
  have hu₀ : 0 ≤ item5SourceUnaryCost cΓ b * (cap tag * factor) := by positivity
  rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul hcarry,
    ← ENNReal.ofReal_add hu₀ hbranch, ← ENNReal.ofReal_mul htrim.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = carry * (cap tag * factor) +
        (A.toReal * ((item5SourceUnaryCost cΓ b + Cb * δ) * cap tag + forcing tag)) * factor := by ring
    _ ≤ carry * (cap tag * factor) + (gap * cap tag) * factor :=
      add_le_add_right (mul_le_mul_of_nonneg_right hbound hf) _
    _ = _ := by unfold gap factor decay carry; ring

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
