-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ergodic.MaximalErgodic

/-!
# Pointwise ergodic theorem for bounded observables (existence of the limit)

For a measure-preserving `T` of a finite measure space and a measurable `g` with
`|g| ≤ C` everywhere, the Birkhoff averages `birkhoffAverage ℝ T g n x` converge almost
everywhere to a finite limit. Neither ergodicity nor invertibility is assumed.

The proof is the classical one: for rationals `a < b` the set
`E_{a,b} = {liminf A_n ≤ a, b ≤ limsup A_n}` is invariant, the maximal ergodic inequality
(`ErgodicTheory.setIntegral_birkhoffSum_pos_nonneg_of_measurable`, Garsia's proof) applied to
`1_E (g - b')` and `1_E (a' - g)` gives `μ E = 0`, and boundedness gives finiteness.

## Main results

* `ErgodicTheory.ae_exists_tendsto_birkhoffAverage_of_bounded`: a.e. existence of the limit.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace ErgodicTheory

/-! ### Deterministic lemmas on bounded real sequences -/

/-- `liminf x ≤ a`, expressed without `liminf`. -/
def LowOften (a : ℝ) (x : ℕ → ℝ) : Prop := ∀ ε > 0, ∃ᶠ n in atTop, x n < a + ε

/-- `b ≤ limsup x`, expressed without `limsup`. -/
def HighOften (b : ℝ) (x : ℕ → ℝ) : Prop := ∀ ε > 0, ∃ᶠ n in atTop, b - ε < x n

/-- A bounded real sequence that does not oscillate across any rational interval converges. -/
theorem exists_tendsto_of_not_oscillating {x : ℕ → ℝ} {C : ℝ} (hC : ∀ n, |x n| ≤ C)
    (H : ∀ a b : ℚ, (a : ℝ) < b → ¬ (LowOften a x ∧ HighOften b x)) :
    ∃ ℓ : ℝ, Tendsto x atTop (𝓝 ℓ) := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop x :=
    isBoundedUnder_of ⟨C, fun n => (abs_le.1 (hC n)).2⟩
  have hbdd' : IsBoundedUnder (· ≥ ·) atTop x :=
    isBoundedUnder_of ⟨-C, fun n => (abs_le.1 (hC n)).1⟩
  refine ⟨limsup x atTop, ?_⟩
  refine tendsto_of_le_liminf_of_limsup_le ?_ le_rfl hbdd hbdd'
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hlt
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn ha2
  refine H a b hb1 ⟨fun ε hε => ?_, fun ε hε => ?_⟩
  · refine (frequently_lt_of_liminf_lt hbdd.isCoboundedUnder_ge ha1).mono fun n hn => ?_
    linarith
  · refine (frequently_lt_of_lt_limsup hbdd'.isCoboundedUnder_le hb2).mono fun n hn => ?_
    linarith

/-- Shifting an index of a frequently true predicate. -/
theorem frequently_succ_of_frequently {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n) :
    ∃ᶠ n in atTop, P (n + 1) := by
  rw [frequently_atTop] at h ⊢
  intro N
  obtain ⟨m, hm, hP⟩ := h (N + 1)
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact ⟨n, by omega, hP⟩

theorem eventually_div_lt {K ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, K / ((n : ℝ) + 1) < ε / 2 := by
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * K / ε)
  filter_upwards [eventually_ge_atTop N0] with n hn
  have hn' : (N0 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hN0
  nlinarith

/-- If `x (n+1)` and `y n` are within `K/(n+1)`, then `LowOften` transfers from `y` to `x`. -/
theorem lowOften_of_close {x y : ℕ → ℝ} {K : ℝ} (hxy : ∀ n : ℕ, |x (n + 1) - y n| ≤ K / (n + 1))
    {a : ℝ} (hy : LowOften a y) : LowOften a x := by
  intro ε hε
  have h1 := (hy (ε / 2) (by positivity)).and_eventually (eventually_div_lt (K := K) hε)
  have h2 : ∃ᶠ n : ℕ in atTop, x (n + 1) < a + ε := h1.mono fun n ⟨hn, hn'⟩ => by
    have := (abs_le.1 (hxy n)).2
    linarith
  exact (tendsto_add_atTop_nat 1).frequently h2

/-- If `x (n+1)` and `y n` are within `K/(n+1)`, then `LowOften` transfers from `x` to `y`. -/
theorem lowOften_of_close' {x y : ℕ → ℝ} {K : ℝ} (hxy : ∀ n : ℕ, |x (n + 1) - y n| ≤ K / (n + 1))
    {a : ℝ} (hx : LowOften a x) : LowOften a y := by
  intro ε hε
  have h1 := (frequently_succ_of_frequently (hx (ε / 2) (by positivity))).and_eventually
    (eventually_div_lt (K := K) hε)
  refine h1.mono fun n ⟨hn, hn'⟩ => ?_
  have := (abs_le.1 (hxy n)).1
  linarith

theorem highOften_iff_lowOften_neg {b : ℝ} {x : ℕ → ℝ} :
    HighOften b x ↔ LowOften (-b) (fun n => - x n) := by
  constructor
  · intro h ε hε
    exact (h ε hε).mono fun n hn => by linarith
  · intro h ε hε
    exact (h ε hε).mono fun n hn => by linarith

theorem highOften_of_close {x y : ℕ → ℝ} {K : ℝ} (hxy : ∀ n : ℕ, |x (n + 1) - y n| ≤ K / (n + 1))
    {b : ℝ} (hy : HighOften b y) : HighOften b x := by
  rw [highOften_iff_lowOften_neg] at hy ⊢
  refine lowOften_of_close (K := K) (fun n => ?_) hy
  rw [show -x (n + 1) - -y n = -(x (n + 1) - y n) by ring, abs_neg]
  exact hxy n

theorem highOften_of_close' {x y : ℕ → ℝ} {K : ℝ} (hxy : ∀ n : ℕ, |x (n + 1) - y n| ≤ K / (n + 1))
    {b : ℝ} (hx : HighOften b x) : HighOften b y := by
  rw [highOften_iff_lowOften_neg] at hx ⊢
  refine lowOften_of_close' (K := K) (fun n => ?_) hx
  rw [show -x (n + 1) - -y n = -(x (n + 1) - y n) by ring, abs_neg]
  exact hxy n

/-! ### Birkhoff averages of bounded observables -/

section Bounded

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X} {g : X → ℝ} {C : ℝ}

omit [MeasurableSpace X] in
theorem birkhoffSum_eq_mul_birkhoffAverage {n : ℕ} (hn : n ≠ 0) (x : X) :
    birkhoffSum T g n x = n * birkhoffAverage ℝ T g n x := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [birkhoffAverage, smul_eq_mul]
  field_simp

omit [MeasurableSpace X] in
theorem abs_birkhoffAverage_le (hC : ∀ x, |g x| ≤ C) (n : ℕ) (x : X) :
    |birkhoffAverage ℝ T g n x| ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [birkhoffAverage_zero_apply] using hC0
  · have hs : |birkhoffSum T g n x| ≤ n * C := by
      calc |birkhoffSum T g n x| ≤ ∑ k ∈ Finset.range n, |g (T^[k] x)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range n, C := Finset.sum_le_sum fun k _ => hC _
        _ = n * C := by simp
    simp only [birkhoffAverage, smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast]
    have : (0 : ℝ) < n := by exact_mod_cast hn
    rw [inv_mul_le_iff₀ this]
    exact hs

omit [MeasurableSpace X] in
theorem birkhoffAverage_succ_sub (n : ℕ) (x : X) :
    birkhoffAverage ℝ T g (n + 1) x - birkhoffAverage ℝ T g n (T x) =
      ((n : ℝ) + 1)⁻¹ * (g x - birkhoffAverage ℝ T g n (T x)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [birkhoffAverage, birkhoffSum]
  · have : (n : ℝ) ≠ 0 := by positivity
    simp only [birkhoffAverage, smul_eq_mul, birkhoffSum_succ']
    push_cast
    simp only [Pi.add_apply, Function.comp_apply]
    field_simp
    ring

omit [MeasurableSpace X] in
theorem abs_birkhoffAverage_succ_sub_le (hC : ∀ x, |g x| ≤ C) (n : ℕ) (x : X) :
    |birkhoffAverage ℝ T g (n + 1) x - birkhoffAverage ℝ T g n (T x)| ≤
      (2 * C) / ((n : ℝ) + 1) := by
  rw [birkhoffAverage_succ_sub, abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < n + 1),
    div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 := abs_birkhoffAverage_le (T := T) hC n (T x)
  have h2 := hC x
  calc |g x - birkhoffAverage ℝ T g n (T x)| ≤ |g x| + |birkhoffAverage ℝ T g n (T x)| :=
        abs_sub _ _
    _ ≤ 2 * C := by linarith

theorem measurable_birkhoffAverage (hT : Measurable T) (hg : Measurable g) (n : ℕ) :
    Measurable (birkhoffAverage ℝ T g n) := by
  have := (measurable_birkhoffSum hT hg n).const_smul ((n : ℝ)⁻¹)
  exact this

/-- The set where `liminf A_n ≤ a` and `b ≤ limsup A_n`, for the Birkhoff averages `A_n`. -/
def oscSet (T : X → X) (g : X → ℝ) (a b : ℝ) : Set X :=
  {x | LowOften a (fun n => birkhoffAverage ℝ T g n x) ∧
    HighOften b (fun n => birkhoffAverage ℝ T g n x)}

theorem lowOften_iff_nat {a : ℝ} {x : ℕ → ℝ} :
    LowOften a x ↔ ∀ k : ℕ, ∃ᶠ n in atTop, x n < a + 1 / ((k : ℝ) + 1) := by
  constructor
  · intro h k
    exact h _ (by positivity)
  · intro h ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    exact (h k).mono fun n hn => by linarith

theorem highOften_iff_nat {b : ℝ} {x : ℕ → ℝ} :
    HighOften b x ↔ ∀ k : ℕ, ∃ᶠ n in atTop, b - 1 / ((k : ℝ) + 1) < x n := by
  constructor
  · intro h k
    exact h _ (by positivity)
  · intro h ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    exact (h k).mono fun n hn => by linarith

theorem measurableSet_frequently_lt {f : ℕ → X → ℝ} (hf : ∀ n, Measurable (f n)) (c : ℝ) :
    MeasurableSet {x | ∃ᶠ n in atTop, f n x < c} := by
  have : {x | ∃ᶠ n in atTop, f n x < c} = ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n), {x | f n x < c} := by
    ext x
    simp [frequently_atTop]
  rw [this]
  exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
    measurableSet_lt (hf n) measurable_const

theorem measurableSet_frequently_gt {f : ℕ → X → ℝ} (hf : ∀ n, Measurable (f n)) (c : ℝ) :
    MeasurableSet {x | ∃ᶠ n in atTop, c < f n x} := by
  have : {x | ∃ᶠ n in atTop, c < f n x} = ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n), {x | c < f n x} := by
    ext x
    simp [frequently_atTop]
  rw [this]
  exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
    measurableSet_lt measurable_const (hf n)

theorem measurableSet_oscSet (hT : Measurable T) (hg : Measurable g) (a b : ℝ) :
    MeasurableSet (oscSet T g a b) := by
  have hf := measurable_birkhoffAverage hT hg
  have : oscSet T g a b =
      (⋂ k : ℕ, {x | ∃ᶠ n in atTop, birkhoffAverage ℝ T g n x < a + 1 / ((k : ℝ) + 1)}) ∩
      (⋂ k : ℕ, {x | ∃ᶠ n in atTop, b - 1 / ((k : ℝ) + 1) < birkhoffAverage ℝ T g n x}) := by
    ext x
    simp only [oscSet, lowOften_iff_nat, highOften_iff_nat, Set.mem_inter_iff, Set.mem_iInter]
    rfl
  rw [this]
  exact (MeasurableSet.iInter fun k => measurableSet_frequently_lt hf _).inter
    (MeasurableSet.iInter fun k => measurableSet_frequently_gt hf _)

omit [MeasurableSpace X] in
theorem mem_oscSet_iff_comp (hC : ∀ x, |g x| ≤ C) (a b : ℝ) (x : X) :
    T x ∈ oscSet T g a b ↔ x ∈ oscSet T g a b := by
  have hxy : ∀ n : ℕ, |birkhoffAverage ℝ T g (n + 1) x - birkhoffAverage ℝ T g n (T x)| ≤
      (2 * C) / ((n : ℝ) + 1) := fun n => abs_birkhoffAverage_succ_sub_le hC n x
  constructor
  · rintro ⟨hl, hh⟩
    exact ⟨lowOften_of_close hxy hl, highOften_of_close hxy hh⟩
  · rintro ⟨hl, hh⟩
    exact ⟨lowOften_of_close' hxy hl, highOften_of_close' hxy hh⟩

omit [MeasurableSpace X] in
theorem preimage_oscSet (hC : ∀ x, |g x| ≤ C) (a b : ℝ) :
    T ⁻¹' oscSet T g a b = oscSet T g a b := by
  ext x
  exact mem_oscSet_iff_comp hC a b x

omit [MeasurableSpace X] in
theorem birkhoffSum_indicator_of_invariant {E : Set X} (hE : T ⁻¹' E = E) (φ : X → ℝ) (n : ℕ)
    (x : X) : birkhoffSum T (E.indicator φ) n x = E.indicator (birkhoffSum T φ n) x := by
  have hT1 : ∀ x, T x ∈ E ↔ x ∈ E := fun x => by
    have : x ∈ T ⁻¹' E ↔ x ∈ E := by rw [hE]
    exact this
  have hiter : ∀ k x, T^[k] x ∈ E ↔ x ∈ E := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [Function.iterate_succ_apply, ih (T x), hT1]
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx]
    unfold birkhoffSum
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Set.indicator_of_mem ((hiter k x).2 hx)]
  · rw [Set.indicator_of_notMem hx]
    unfold birkhoffSum
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Set.indicator_of_notMem (fun h => hx ((hiter k x).1 h))]

theorem setIntegral_nonneg_of_invariant (hT : MeasurePreserving T μ μ) {E : Set X}
    (hEm : MeasurableSet E) (hE : T ⁻¹' E = E) {φ : X → ℝ} (hφm : Measurable φ)
    (hφi : Integrable φ μ) (hpos : ∀ x ∈ E, ∃ n : ℕ, 0 < birkhoffSum T φ (n + 1) x) :
    0 ≤ ∫ x in E, φ x ∂μ := by
  have hfm : Measurable (E.indicator φ) := hφm.indicator hEm
  have hfi : Integrable (E.indicator φ) μ := hφi.indicator hEm
  have key := setIntegral_birkhoffSum_pos_nonneg_of_measurable hT hfi hfm
  have hset : {x | ∃ n : ℕ, 0 < birkhoffSum T (E.indicator φ) (n + 1) x} = E := by
    ext x
    constructor
    · rintro ⟨n, hn⟩
      by_contra hx
      rw [birkhoffSum_indicator_of_invariant hE, Set.indicator_of_notMem hx] at hn
      exact lt_irrefl _ hn
    · intro hx
      obtain ⟨n, hn⟩ := hpos x hx
      refine ⟨n, ?_⟩
      rw [birkhoffSum_indicator_of_invariant hE, Set.indicator_of_mem hx]
      exact hn
  rw [hset, setIntegral_indicator hEm, Set.inter_self] at key
  exact key

omit [MeasurableSpace X] in
theorem birkhoffSum_sub_const (c : ℝ) (n : ℕ) (x : X) :
    birkhoffSum T (fun y => g y - c) n x = birkhoffSum T g n x - n * c := by
  simp [birkhoffSum, Finset.sum_sub_distrib]

omit [MeasurableSpace X] in
theorem birkhoffSum_const_sub (c : ℝ) (n : ℕ) (x : X) :
    birkhoffSum T (fun y => c - g y) n x = n * c - birkhoffSum T g n x := by
  simp [birkhoffSum, Finset.sum_sub_distrib]

theorem measure_oscSet_eq_zero [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hgm : Measurable g) (hC : ∀ x, |g x| ≤ C) {a b : ℝ} (hab : a < b) :
    μ (oscSet T g a b) = 0 := by
  set E := oscSet T g a b with hEdef
  set δ : ℝ := (b - a) / 3 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hEm : MeasurableSet E := measurableSet_oscSet hT.measurable hgm a b
  have hE : T ⁻¹' E = E := preimage_oscSet hC a b
  have hgi : Integrable g μ :=
    Integrable.of_bound hgm.aestronglyMeasurable C (Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hC x)
  -- first inequality
  have h1 : 0 ≤ ∫ x in E, (g x - (b - δ)) ∂μ := by
    refine setIntegral_nonneg_of_invariant hT hEm hE (hgm.sub measurable_const)
      (hgi.sub (integrable_const _)) fun x hx => ?_
    obtain ⟨n, hn1, hn⟩ := frequently_atTop.1 (hx.2 δ hδpos) 1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨m, ?_⟩
    rw [birkhoffSum_sub_const, birkhoffSum_eq_mul_birkhoffAverage (Nat.succ_ne_zero m)]
    have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have h2 : 0 ≤ ∫ x in E, ((a + δ) - g x) ∂μ := by
    refine setIntegral_nonneg_of_invariant hT hEm hE (measurable_const.sub hgm)
      ((integrable_const _).sub hgi) fun x hx => ?_
    obtain ⟨n, hn1, hn⟩ := frequently_atTop.1 (hx.1 δ hδpos) 1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨m, ?_⟩
    rw [birkhoffSum_const_sub, birkhoffSum_eq_mul_birkhoffAverage (Nat.succ_ne_zero m)]
    have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  rw [integral_sub hgi.integrableOn (integrableOn_const (by finiteness)), setIntegral_const,
    smul_eq_mul] at h1
  rw [integral_sub (integrableOn_const (by finiteness)) hgi.integrableOn, setIntegral_const,
    smul_eq_mul] at h2
  have hm0 : 0 ≤ μ.real E := measureReal_nonneg
  have hm : μ.real E ≤ 0 := by nlinarith
  have hm' : μ.real E = 0 := le_antisymm hm hm0
  rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hm'
  exact hm'.resolve_right (measure_ne_top _ _)

/-- **Pointwise ergodic theorem for bounded observables (existence of the limit).** -/
theorem ae_exists_tendsto_birkhoffAverage_of_bounded [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hgm : Measurable g) (hC : ∀ x, |g x| ≤ C) :
    ∀ᵐ x ∂μ, ∃ ℓ : ℝ, Tendsto (fun n => birkhoffAverage ℝ T g n x) atTop (𝓝 ℓ) := by
  have h : ∀ᵐ x ∂μ, ∀ a b : ℚ, (a : ℝ) < b → x ∉ oscSet T g a b := by
    rw [ae_all_iff]
    intro a
    rw [ae_all_iff]
    intro b
    by_cases hab : (a : ℝ) < b
    · have := measure_oscSet_eq_zero hT hgm hC hab
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with x hx _ using hx
    · exact Eventually.of_forall fun x h => absurd h hab
  filter_upwards [h] with x hx
  exact exists_tendsto_of_not_oscillating (fun n => abs_birkhoffAverage_le hC n x)
    fun a b hab hh => hx a b hab hh

end Bounded

end ErgodicTheory
