-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionKineticRowRead
public import TiltedIsing.Impl.Reference.PositionTorusSubsetEngineering
public import TiltedIsing.Impl.Reference.PositionTorusUnaryBudget
public import TiltedIsing.Impl.Reference.PositionTorusTupleMass
public import TiltedIsing.Impl.Reference.PositionTorusUnaryReadout
public import TiltedIsing.Impl.Reference.PositionShellConnectedMass
import TiltedIsing.Impl.Reference.SquareChartConnectedSeries
import TiltedIsing.Impl.Reference.PositionOrdinaryLogReadout
import Mathlib.Tactic

/-! # Engineering budget of the untrimmed undivided torus rows

For one ordered ordinary tuple, the untrimmed undivided torus rows of
`nativePositionUndividedTupleRow` (unit input conversions, unit order
factor, outgoing divisor one) are indexed by positive balanced slot
families, which inject into the retained subsets of the tuple. Their
pretrim engineering masses are bounded by the incoming prices: one
vertex through the proper unary budget and the uncontracted full
subset, two or more vertices through the connected tuple budget. -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The connected tuple constant with unit order factor and unit input
conversions is at most `R^2 θ^r` times the product of the incoming
engineering weights. -/
theorem positionUndividedConnected_weight_le {r : ℕ} (_hr : 0 < r)
    (f k : Fin (r+1) → ℕ) (R A θ : ℝ) (hR : 0 < R) (hA : 0 ≤ A) (hθ : 0 ≤ θ)
    (Win : Fin (r+1) → ℝ≥0∞) :
    (∏ i, Win i) * ((‖((r.factorial : ℂ)⁻¹)‖ₑ *
      ENNReal.ofReal ((Real.sqrt R)^(∑ i, f i) * R^(∑ i, k i) / R^(2*r))) *
      ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * θ^r * A^(∑ i, f i))) ≤
    ENNReal.ofReal (R^2) * ENNReal.ofReal θ ^ r *
      ∏ i, ENNReal.ofReal (A^(f i) * (Real.sqrt R)^(f i) * R^(k i) / R^2) * Win i := by
  have hNorm : ‖((r.factorial : ℂ)⁻¹)‖ₑ = ENNReal.ofReal ((r.factorial : ℝ)⁻¹) := by
    rw [← ofReal_norm, norm_inv, Complex.norm_natCast]
  have hsR : 0 ≤ Real.sqrt R := Real.sqrt_nonneg _
  have hx (i : Fin (r+1)) : 0 ≤ A^(f i) * (Real.sqrt R)^(f i) * R^(k i) / R^2 := by positivity
  rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => hx i), hNorm,
    ← ENNReal.ofReal_pow hθ]
  have hProd : (∏ i, A^(f i) * (Real.sqrt R)^(f i) * R^(k i) / R^2) =
      A^(∑ i, f i) * (Real.sqrt R)^(∑ i, f i) * R^(∑ i, k i) / (R^2)^(r+1) := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hProd]
  let Y := θ^r * (A^(∑ i, f i) * (Real.sqrt R)^(∑ i, f i) * R^(∑ i, k i) / R^(2*r))
  have hY : 0 ≤ Y := by positivity
  have hRHS : R^2 * θ^r * (A^(∑ i, f i) * (Real.sqrt R)^(∑ i, f i) * R^(∑ i, k i) / (R^2)^(r+1)) = Y := by
    have hR2 : R^2 ≠ 0 := by positivity
    simp only [Y, pow_succ]
    field_simp
    rw [pow_mul]
  have hFact : ((r-1).factorial : ℝ) ≤ (r.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le r 1)
  have hrf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hc : (r.factorial : ℝ)⁻¹ * (((r-1).factorial : ℝ) / 4^(r+1)) ≤ 1 := by
    rw [inv_mul_le_iff₀ hrf, mul_one]
    refine (div_le_self (by positivity) ?_).trans hFact
    exact one_le_pow₀ (by norm_num)
  have hLHS : (r.factorial : ℝ)⁻¹ * ((Real.sqrt R)^(∑ i, f i) * R^(∑ i, k i) / R^(2*r)) *
      (((r-1).factorial : ℝ) / 4^(r+1) * θ^r * A^(∑ i, f i)) =
      ((r.factorial : ℝ)⁻¹ * (((r-1).factorial : ℝ) / 4^(r+1))) * Y := by
    simp only [Y]
    ring
  set a := (r.factorial : ℝ)⁻¹ with ha_def
  set E := (Real.sqrt R)^(∑ i, f i) * R^(∑ i, k i) / R^(2*r) with hE_def
  set Q := ((r-1).factorial : ℝ) / 4^(r+1) * θ^r * A^(∑ i, f i) with hQ_def
  set Z := A^(∑ i, f i) * (Real.sqrt R)^(∑ i, f i) * R^(∑ i, k i) / (R^2)^(r+1) with hZ_def
  have ha : 0 ≤ a := by positivity
  have hE : 0 ≤ E := by positivity
  have hQ : 0 ≤ Q := by positivity
  have hZ : 0 ≤ Z := by positivity
  have hl : ENNReal.ofReal a * ENNReal.ofReal E * ENNReal.ofReal Q = ENNReal.ofReal (a * E * Q) := by
    rw [ENNReal.ofReal_mul (p := a * E) (q := Q) (mul_nonneg ha hE),
      ENNReal.ofReal_mul (p := a) (q := E) ha]
  have hr' : ENNReal.ofReal (R^2) * ENNReal.ofReal (θ^r) * ENNReal.ofReal Z =
      ENNReal.ofReal (R^2 * θ^r * Z) := by
    rw [ENNReal.ofReal_mul (p := R^2 * θ^r) (q := Z) (by positivity),
      ENNReal.ofReal_mul (p := R^2) (q := θ^r) (by positivity)]
  calc
    _ = ENNReal.ofReal (a * E * Q) * ∏ i, Win i := by rw [← hl]; ring
    _ ≤ ENNReal.ofReal (R^2 * θ^r * Z) * ∏ i, Win i := by
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      rw [hRHS, hLHS]
      exact mul_le_of_le_one_left hY hc
    _ = _ := by rw [← hr']; ring

private theorem positionUndivided_tsum_le_of_subsingleton {α : Type*} [Subsingleton α]
    (g : α → ℝ≥0∞) (c : ℝ≥0∞) (h : ∀ x, g x ≤ c) : (∑' x, g x) ≤ c := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simp
  · obtain ⟨x⟩ := hα
    rw [tsum_eq_single x]
    · exact h x
    · intro y hy
      exact absurd (Subsingleton.elim y x) hy

/-- **One-vertex engineering budget.** On a single incoming word, the
untrimmed undivided rows of all retained subsets (proper contractions and
the uncontracted full subset) have total pretrim engineering mass at most a
constant times the engineering price of the word. -/
theorem selectedPositionTorusOneVertexUndivided_engineeringMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ N Γ κ₀ : ℝ, 0 ≤ N ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < (packet7InitialRadius D / 2) * L)]
        [Fact (0 < R * ((packet7InitialRadius D / 2) * L))]
        (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {f src : Fin (0+1) → ℕ} (β : ∀ l, Fin (f l) → Bool × Bool)
        (dirs : ∀ l, Fin (f l) → List (Fin 2)),
        (∀ l a, (dirs l a).length ≤ 2) → (∀ l, Even (f l)) → (∀ l, src l = 0) →
      ∀ (keep : Fin 0 → Σ l, Fin (src l))
        (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ)
        [∀ l, IsFiniteMeasure (U l).variation] (a A : ℝ),
        0 ≤ a → 0 < A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      let T := (packet7InitialRadius D / 2) * L
      let row (K : NativePositionRetainedSubset f β) :=
        K.coefficient (nativePositionShellGeometryT D g j L) 0 dirs keep U (fun _ => 1) 1
      (∀ K, IsFiniteMeasure (row K).variation) ∧
      (∑' K : NativePositionRetainedSubset f β,
        ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
          ∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • z l) ∂(row K).variation) ≤
        ENNReal.ofReal N * (ENNReal.ofReal (A^(f 0) * (Real.sqrt R)^(f 0) *
          R^(ordinaryJetOrder (dirs 0))) *
          ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U 0).variation) := by
  classical
  obtain ⟨Γu, κu, hΓu, hκu, hUnary⟩ := selectedPositionTorusProperUnary_engineeringMass_of_inputMass P
  obtain ⟨Bs, Γs, κs, hBs, hΓs, hκs, hSub⟩ :=
    selectedPositionTorusRetainedSubset_engineeringMass_of_inputMass P
  let N₀ : ℝ := (Nat.card (JetKernelOneStepAssignedWickTrees (fun _ : Fin (0+1) => (0 : ℕ))) : ℝ)
  refine ⟨N₀ + 1, Γu, min κu κs, by positivity, hΓu, lt_min hκu hκs, ?_⟩
  intro i g j D R hz L hL _ _ κ hκ hcap f src β dirs hDirs hEven hsrc keep U hUfin a A ha hA hRes hGram
    T row
  obtain ⟨n, rfl⟩ : ∃ n, f = fun _ => n := ⟨f 0, funext fun l => by rw [Fin.eq_zero l]⟩
  obtain rfl : src = fun _ => 0 := funext hsrc
  obtain ⟨β', rfl⟩ : ∃ β' : Fin n → Bool × Bool, β = fun _ => β' :=
    ⟨β 0, funext fun l => by rw [Fin.eq_zero l]⟩
  obtain ⟨dirs', rfl⟩ : ∃ d' : Fin n → List (Fin 2), dirs = fun _ => d' :=
    ⟨dirs 0, funext fun l => by rw [Fin.eq_zero l]⟩
  obtain ⟨U', rfl⟩ : ∃ U' : VectorMeasure ((Fin n ⊕ Fin 0) → ℝ × ℝ) ℂ, U = fun _ => U' :=
    ⟨U 0, funext fun l => by rw [Fin.eq_zero l]⟩
  obtain rfl : keep = fun l => ⟨0, l⟩ := funext fun l => l.elim0
  have hU0 : IsFiniteMeasure U'.variation := hUfin 0
  have : ∀ _ : Fin (0+1), IsFiniteMeasure U'.variation := fun _ => hU0
  let S : Set (NativePositionRetainedSubset (fun _ : Fin (0+1) => n) (fun _ => β')) :=
    {K | 0 < K.pairs}
  have hR : 0 < R := by dsimp [R]; positivity
  have haA : a ≤ A := by linarith
  let Win := ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂U'.variation
  let X := ENNReal.ofReal (A^n * (Real.sqrt R)^n * R^(ordinaryJetOrder dirs')) * Win
  have hK (K : NativePositionRetainedSubset (fun _ : Fin (0+1) => n) (fun _ => β')) :=
    (hSub i g j hz hL κ hκ (hcap.trans (min_le_right _ _)) K 0 (fun _ => dirs') hDirs hEven
      (fun l => ⟨0, l⟩) (fun _ => 1) 1 a ha).1 (fun _ => U')
  refine ⟨fun K => (hK K).1, ?_⟩
  let F (K : NativePositionRetainedSubset (fun _ : Fin (0+1) => n) (fun _ => β')) :=
    ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions fun _ => dirs'))) *
      ∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • z l) ∂(row K).variation
  change (∑' K, F K) ≤ ENNReal.ofReal (N₀ + 1) * X
  rw [← Summable.tsum_add_tsum_compl (s := S) ENNReal.summable ENNReal.summable]
  have hProper : (∑' K : S, F K) ≤ X := by
    have h := (hUnary i g j hz hL κ hκ (hcap.trans (min_le_left _ _)) (hEven 0) β' dirs'
      (hDirs 0) U' 1 a A ha hA hRes (hGram.trans' le_rfl)).2
    refine h.trans ?_
    have h16 : 16 * Γu / A^2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    calc
      _ = Win * ENNReal.ofReal ((Real.sqrt R)^n * R^(ordinaryJetOrder dirs')) *
          ENNReal.ofReal ((16*Γu/A^2)*A^n) := by simp only [one_pow, enorm_one, mul_one]; rfl
      _ ≤ Win * ENNReal.ofReal ((Real.sqrt R)^n * R^(ordinaryJetOrder dirs')) *
          ENNReal.ofReal (A^n) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (by positivity) h16))
      _ = X := by
        dsimp only [X]
        rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm Win]
        congr 2
        ring
  have hSingle : Subsingleton (Sᶜ : Set _) := by
    refine ⟨fun x y => Subtype.ext (NativePositionRetainedSubset.eq_of_slots_eq (funext fun l => ?_))⟩
    have hx : x.val.pairs = 0 := Nat.eq_zero_of_not_pos x.property
    have hy : y.val.pairs = 0 := Nat.eq_zero_of_not_pos y.property
    rw [x.val.slots_eq_univ_of_pairs_eq_zero hx l, y.val.slots_eq_univ_of_pairs_eq_zero hy l]
  have hFull : (∑' K : (Sᶜ : Set _), F K) ≤ ENNReal.ofReal N₀ * X := by
    refine positionUndivided_tsum_le_of_subsingleton _ _ fun K => ?_
    have hp : K.val.pairs = 0 := Nat.eq_zero_of_not_pos K.property
    have hDeg : K.val.degree = n := by
      have h := K.val.pairs_add_degree
      rw [hp] at h
      simpa using h
    have hfun : (fun l : Fin (0+1) => n - (K.val.slots l).card) = fun _ => 0 :=
      funext fun l => by
        rw [K.val.slots_eq_univ_of_pairs_eq_zero hp l, Finset.card_univ, Fintype.card_fin,
          Nat.sub_self]
    have hTree : (Nat.card (JetKernelOneStepAssignedWickTrees
        (fun l : Fin (0+1) => n - (K.val.slots l).card)) : ℝ≥0∞) = ENNReal.ofReal N₀ := by
      rw [hfun, ENNReal.ofReal_natCast]
    have h := (hK K.val).2
    dsimp only at h
    simp only [hTree, hp, Finset.prod_const,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, zero_add, one_smul, pow_one,
      Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, one_pow,
      pow_zero, Nat.mul_zero, div_one, Nat.sub_zero, mul_one, enorm_one] at h
    refine h.trans ?_
    rw [hDeg]
    have hP : (Real.sqrt R)^n * R^(ordinaryJetOrder dirs') * a^n ≤
        A^n * (Real.sqrt R)^n * R^(ordinaryJetOrder dirs') := by
      have := pow_le_pow_left₀ ha haA n
      have h0 : 0 ≤ (Real.sqrt R)^n * R^(ordinaryJetOrder dirs') := by positivity
      nlinarith
    calc
      _ = ENNReal.ofReal N₀ * (ENNReal.ofReal ((Real.sqrt R)^n * R^(ordinaryJetOrder dirs')) *
          ENNReal.ofReal (a^n) * Win) := by ring
      _ ≤ ENNReal.ofReal N₀ * X := by
        refine mul_le_mul' le_rfl (mul_le_mul' ?_ le_rfl)
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hP
  calc
    _ ≤ X + ENNReal.ofReal N₀ * X := add_le_add hProper hFull
    _ = ENNReal.ofReal (N₀ + 1) * X := by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one]
      ring

section UndividedMass

variable {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L κ a : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))]
    (U : NativePositionWords labels) {r : ℕ} (p : NativePositionShellTuple I 0 r)

/-- The pretrim engineering mass, at fermion weight `a`, of all untrimmed
undivided rows of one ordinary tuple. -/
@[expose] noncomputable def nativePositionUndividedTupleEngineeringMass : ℝ≥0∞ :=
  let R := ((2 : ℝ)^j)⁻¹
  let T := packet7InitialRadius D / 2 * L
  ∑ k, ENNReal.ofReal ((a * Real.sqrt R)^(nativePositionRetainedSubsetOfSlots
      (fun l => labels.even _ (p l)) (fun l => labels.colors _ (p l)) k).degree *
      R^(ordinaryJetOrder ((nativePositionRetainedSubsetOfSlots (fun l => labels.even _ (p l))
        (fun l => labels.colors _ (p l)) k).directions fun l => labels.directions _ (p l)))) *
    ∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • z l)
      ∂(nativePositionUndividedTupleRow labels D g j L U p k).variation

end UndividedMass

/-- The positive balanced slot families of a tuple inject into its
retained subsets. -/
theorem nativePositionRetainedSubsetOfSlots_injective {r : ℕ} {f : Fin (r+1) → ℕ}
    (hf : ∀ i, Even (f i)) (β : ∀ i, Fin (f i) → Bool × Bool) :
    Function.Injective (nativePositionRetainedSubsetOfSlots hf β) := by
  intro k k' h
  exact Subtype.ext (congrArg NativePositionRetainedSubset.slots h)

/-- **Tuple engineering budget.** One-vertex tuples cost a constant times
the price of their word; tuples of `r+1 ≥ 2` words cost `θ^r` times the
product of the prices. Every untrimmed undivided row has finite
variation. -/
theorem selectedPositionUndividedTuple_engineeringMass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ N κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 ≤ N ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < (packet7InitialRadius D / 2) * L)]
        [Fact (0 < R * ((packet7InitialRadius D / 2) * L))]
        (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I),
      (∀ n l k, (labels.directions n l k).length ≤ 2) →
      ∀ (U : NativePositionWords labels) [∀ n l, IsFiniteMeasure (U n l).variation] (a A : ℝ),
        0 ≤ a → 0 < A → a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      let T := (packet7InitialRadius D / 2) * L
      let e (n : Fin 2) (l : I n) :=
        ENNReal.ofReal (A^(labels.degree n l) * (Real.sqrt R)^(labels.degree n l) *
          R^(ordinaryJetOrder (labels.directions n l)) / R^2) *
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U n l).variation
      ∀ {r : ℕ} (p : NativePositionShellTuple I 0 r),
      (∀ k, IsFiniteMeasure (nativePositionUndividedTupleRow labels D g j L U p k).variation) ∧
      (r = 0 → nativePositionUndividedTupleEngineeringMass labels D g j L κ a U p ≤
        ENNReal.ofReal N * (ENNReal.ofReal (R^2) * e _ (p 0))) ∧
      (0 < r → nativePositionUndividedTupleEngineeringMass labels D g j L κ a U p ≤
        ENNReal.ofReal (R^2) * ENNReal.ofReal θ ^ r * ∏ l, e _ (p l)) := by
  classical
  obtain ⟨N, Γ1, κ1, hN, hΓ1, hκ1, hOne⟩ := selectedPositionTorusOneVertexUndivided_engineeringMass P
  obtain ⟨Bc, Γc, κc, hBc, hΓc, hκc, hConn⟩ :=
    selectedPositionTorusConnectedTuple_engineeringMass_of_inputMass P
  obtain ⟨Bs, Γs, κs, hBs, hΓs, hκs, hSub⟩ :=
    selectedPositionTorusRetainedSubset_engineeringMass_of_inputMass P
  refine ⟨Bc/Γc, max Γc Γ1, N, min κc (min κ1 κs), div_pos hBc (zero_lt_one.trans_le hΓc),
    hΓc.trans (le_max_left _ _), hN, lt_min hκc (lt_min hκ1 hκs), ?_⟩
  intro i g j D R hz L hL _ _ κ hκ hcap I labels hDirs U _ a A ha hA hRes4 hRes hGram T e r p
  have hR : 0 < R := by dsimp [R]; positivity
  let f (l : Fin (r+1)) := labels.degree _ (p l)
  let β (l : Fin (r+1)) := labels.colors _ (p l)
  let dirs (l : Fin (r+1)) := labels.directions _ (p l)
  let hf (l : Fin (r+1)) := labels.even _ (p l)
  let keep : Fin 0 → Σ l : Fin (r+1), Fin (nativePositionTupleSector 0 l).val := Fin.elim0
  let Wout (K : NativePositionRetainedSubset f β) :=
    ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
      ∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • z l)
        ∂(K.coefficient (nativePositionShellGeometryT D g j L) 0 dirs keep
          (fun l => U _ (p l)) (fun _ => 1) 1).variation
  have hInj : nativePositionUndividedTupleEngineeringMass labels D g j L κ a U p ≤ ∑' K, Wout K := by
    have hfin : (∑ k, Wout (nativePositionRetainedSubsetOfSlots hf β k)) =
        ∑' k, Wout (nativePositionRetainedSubsetOfSlots hf β k) := (tsum_fintype _).symm
    exact hfin.trans_le (ENNReal.tsum_comp_le_tsum_of_injective
      (nativePositionRetainedSubsetOfSlots_injective hf β) Wout)
  refine ⟨fun k => ((hSub i g j hz hL κ hκ (hcap.trans ((min_le_right _ _).trans (min_le_right _ _)))
    (nativePositionRetainedSubsetOfSlots hf β k) 0 dirs (fun l a => hDirs _ _ a) hf keep
    (fun _ => 1) 1 a ha).1 (fun l => U _ (p l))).1, ?_, ?_⟩
  · intro hr
    subst hr
    have h := (hOne i g j hz hL κ hκ (hcap.trans ((min_le_right _ _).trans (min_le_left _ _)))
      β dirs (fun l a => hDirs _ _ a) hf
      (fun l => by rw [nativePositionTupleSector_zero]; rfl) keep (fun l => U _ (p l)) a A ha hA hRes
      ((le_max_right _ _).trans hGram)).2
    refine hInj.trans (h.trans (le_of_eq ?_))
    have hcanc (x : ℝ) (W' : ℝ≥0∞) :
        ENNReal.ofReal (R^2) * (ENNReal.ofReal (x / R^2) * W') = ENNReal.ofReal x * W' := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp
    congr 1
    dsimp only [e]
    rw [hcanc]
  · intro hr
    have hResC : a + 4 * Real.sqrt Γc ≤ A :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left _ _))
        (by norm_num))).trans hRes4
    have h := ((hConn i g j hz hL κ hκ (hcap.trans (min_le_left _ _)) β hr 0 dirs
      (fun l a => hDirs _ _ a) hf keep (fun _ => 1) 1 a A ha hResC).1 (fun l => U _ (p l))).2
    simp only [one_mul, one_pow, Finset.prod_const_one, mul_one] at h
    refine hInj.trans (h.trans ?_)
    exact positionUndividedConnected_weight_le hr f (fun l => ordinaryJetOrder (dirs l)) R A
      (Bc/Γc) hR hA.le (div_pos hBc (zero_lt_one.trans_le hΓc)).le _

/-- **Summed engineering budget of the undivided rows.** Under the
ordinary activity guard `θ·E ≤ 1/2`, the pretrim engineering masses of the
untrimmed undivided rows of all ordinary tuples of all orders sum to at
most `R^2 (N E + 8 θ E^2)`, `E` the total ordinary price. -/
theorem selectedPositionUndividedRows_engineeringBudget
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ N κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 ≤ N ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < (packet7InitialRadius D / 2) * L)]
        [Fact (0 < R * ((packet7InitialRadius D / 2) * L))]
        (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I),
      (∀ n l k, (labels.directions n l k).length ≤ 2) →
      ∀ (U : NativePositionWords labels) [∀ n l, IsFiniteMeasure (U n l).variation] (a A : ℝ),
        0 ≤ a → 0 < A → a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      let T := (packet7InitialRadius D / 2) * L
      let e (l : I 0) :=
        ENNReal.ofReal (A^(labels.degree 0 l) * (Real.sqrt R)^(labels.degree 0 l) *
          R^(ordinaryJetOrder (labels.directions 0 l)) / R^2) *
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U 0 l).variation
      ENNReal.ofReal θ * (∑' l, e l) ≤ 1/2 →
      (∑' r, ∑' p : NativePositionShellTuple I 0 r,
          nativePositionUndividedTupleEngineeringMass labels D g j L κ a U p) ≤
        ENNReal.ofReal (R^2) * (ENNReal.ofReal N * (∑' l, e l) +
          8 * ENNReal.ofReal θ * (∑' l, e l) * (∑' l, e l)) := by
  classical
  obtain ⟨θ, Γ, N, κ₀, hθ, hΓ, hN, hκ₀, H⟩ := selectedPositionUndividedTuple_engineeringMass_le P
  refine ⟨θ, Γ, N, κ₀, hθ, hΓ, hN, hκ₀, ?_⟩
  intro i g j D R hz L hL _ _ κ hκ hcap I labels hDirs U _ a A ha hA hRes4 hRes hGram T e hsmall
  let S {r : ℕ} (p : NativePositionShellTuple I 0 r) :=
    nativePositionUndividedTupleEngineeringMass labels D g j L κ a U p
  let E := ∑' l, e l
  have hroot (r : ℕ) : (∑' p : NativePositionShellTuple I 0 r, S p) =
      ∑' h : I 0, ∑' t : Fin r → I 0, S (nativePositionRootedTuple h t) := by
    rw [← (nativePositionRootedTupleEquiv (I := I) 0 r).tsum_eq, ENNReal.tsum_prod']
    rfl
  have h0 : (∑' p : NativePositionShellTuple I 0 0, S p) ≤
      ENNReal.ofReal (R^2) * (ENNReal.ofReal N * E) := by
    rw [hroot 0]
    calc
      _ ≤ ∑' h : I 0, ∑' _t : Fin 0 → I 0, ENNReal.ofReal N * (ENNReal.ofReal (R^2) * e h) :=
        ENNReal.tsum_le_tsum fun h => ENNReal.tsum_le_tsum fun t =>
          (H i g j hz hL κ hκ hcap labels hDirs U a A ha hA hRes4 hRes hGram
            (nativePositionRootedTuple h t)).2.1 rfl
      _ = ∑' h : I 0, ENNReal.ofReal N * (ENNReal.ofReal (R^2) * e h) := by
        congr 1
        funext h
        exact tsum_eq_single (Fin.elim0 : Fin 0 → I 0)
          fun t (ht : t ≠ Fin.elim0) => (ht (funext fun k => k.elim0)).elim
      _ = _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        ring
  have h1 : (∑' n : ℕ, ∑' p : NativePositionShellTuple I 0 (n+1), S p) ≤
      ENNReal.ofReal (R^2) * (8 * ENNReal.ofReal θ * E * E) := by
    simp only [hroot]
    let C := ENNReal.ofReal (R^2)
    have hM (n : ℕ) (h : I 0) (t : Fin (n+1) → I 0) :
        S (nativePositionRootedTuple h t) ≤
          4 * (C * e h) * ENNReal.ofReal θ^(n+1) * ∏ k, e (t k) := by
      have h' := (H i g j hz hL κ hκ hcap labels hDirs U a A ha hA hRes4 hRes hGram
        (nativePositionRootedTuple h t)).2.2 (Nat.succ_pos n)
      rw [Fin.prod_univ_succ] at h'
      refine h'.trans ?_
      change C * ENNReal.ofReal θ^(n+1) * (e h * ∏ k, e (t k)) ≤ _
      calc
        _ = 1 * (C * e h * ENNReal.ofReal θ^(n+1) * ∏ k, e (t k)) := by ring
        _ ≤ 4 * (C * e h * ENNReal.ofReal θ^(n+1) * ∏ k, e (t k)) :=
          mul_le_mul' (by norm_num) le_rfl
        _ = _ := by ring
    have hTot := (nativeSquareRootedConnected_mass_le_of_tupleRows e (fun _ => 0) e (fun _ => 0)
      (ENNReal.ofReal θ) C hsmall (fun n h t => S (nativePositionRootedTuple h t))
      (fun _ _ _ => 0) hM (fun _ _ _ => zero_le)).1
    refine hTot.trans_eq ?_
    dsimp only [C, E]
  rw [tsum_eq_zero_add' ENNReal.summable, mul_add]
  exact add_le_add h0 h1

end TiltedIsing.Impl.Reference.Packet7R1
