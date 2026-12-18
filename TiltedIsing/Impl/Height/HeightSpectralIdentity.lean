-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosLeafSpectralVariance
import Mathlib.Tactic

/-!
# The spectral identity for finite zero-sum height weights

Path telescoping in `thm:height-spectral-density` (the proof of Theorem 5.54 [`thm:height-spectral-density`]): the
covariance of the pinned height is `∫ (e^{ip·x}-1)(e^{-ip·y}-1) s(p) dp/(2π)²` once the covariance
of the centered stationary increments is `d d^* s` with `d_i(p) = e^{ip_i} - 1`. The proof is two
inductions over the lattice `ℤ²` by unit steps, so no explicit path is needed.
-/

@[expose] public section

open MeasureTheory Set
open scoped ComplexConjugate

namespace TiltedIsing.Impl.Height
open TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer

noncomputable section

local notation "Plane" => HeightTestPlane

/-- The unit lattice steps of the diagonal height chart. -/
def heightStep (i : Fin 2) : ℤ × ℤ := if i = 0 then (1, 0) else (0, 1)

/-- The anchor shifts `s₁ = 0`, `s₂ = -e₁` of `eq:height-gradient-anchor-shift`. -/
def heightAnchor (i : Fin 2) : ℤ × ℤ := if i = 0 then 0 else (-1, 0)

/-- The Fourier symbol `d_i(p) = e^{i p_i} - 1` of the forward difference. -/
def heightDiff (p : Plane) (i : Fin 2) : ℂ := heightTestPhase p (heightStep i) - 1

/-- The centered increment `g(x+e_i) - g(x)` of the centered height. -/
def centeredHeightIncrement (μ : ProbabilityMeasure (ℤ × ℤ → ℤ)) (x : ℤ × ℤ) (i : Fin 2)
    (h : ℤ × ℤ → ℤ) : ℝ :=
  coefficientRgCenteredHeight μ (x + heightStep i) h - coefficientRgCenteredHeight μ x h

theorem heightTestPhase_add (p : Plane) (x y : ℤ × ℤ) :
    heightTestPhase p (x + y) = heightTestPhase p x * heightTestPhase p y := by
  have h : heightTestAngle p (x + y) = heightTestAngle p x + heightTestAngle p y := by
    simp only [heightTestAngle, Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring
  rw [heightTestPhase, h, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

theorem heightTestPhase_zero (p : Plane) : heightTestPhase p 0 = 1 := by
  simp [heightTestPhase, heightTestAngle]

theorem norm_heightTestPhase (p : Plane) (x : ℤ × ℤ) : ‖heightTestPhase p x‖ = 1 := by
  rw [heightTestPhase, Complex.norm_exp]
  simp

theorem conj_heightTestPhase (p : Plane) (x : ℤ × ℤ) :
    conj (heightTestPhase p x) = heightTestPhase p (-x) := by
  simp only [heightTestPhase, heightTestAngle, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  congr 1
  push_cast
  ring

theorem heightTestPhase_sub (p : Plane) (x y : ℤ × ℤ) :
    heightTestPhase p (x - y) = heightTestPhase p x * conj (heightTestPhase p y) := by
  rw [conj_heightTestPhase, sub_eq_add_neg, heightTestPhase_add]

theorem measurable_heightTestPhase (x : ℤ × ℤ) : Measurable fun p => heightTestPhase p x := by
  unfold heightTestPhase heightTestAngle
  fun_prop

theorem continuous_heightTestPhase (x : ℤ × ℤ) : Continuous fun p => heightTestPhase p x := by
  unfold heightTestPhase heightTestAngle
  fun_prop

/-- Induction over the lattice `ℤ²` from the origin by unit steps in both directions. -/
theorem lattice_induction (P : ℤ × ℤ → Prop) (h0 : P 0)
    (hup : ∀ z i, P z → P (z + heightStep i)) (hdown : ∀ z i, P z → P (z - heightStep i)) :
    ∀ z, P z := by
  have e0 : ∀ a b : ℤ, (a, b) + heightStep 0 = (a + 1, b) := by
    intro a b; simp [heightStep]
  have e1 : ∀ a b : ℤ, (a, b) + heightStep 1 = (a, b + 1) := by
    intro a b; simp [heightStep]
  have f0 : ∀ a b : ℤ, (a, b) - heightStep 0 = (a - 1, b) := by
    intro a b; simp [heightStep]
  have f1 : ∀ a b : ℤ, (a, b) - heightStep 1 = (a, b - 1) := by
    intro a b; simp [heightStep]
  have hA : ∀ a : ℤ, P (a, 0) := by
    intro a
    induction a using Int.induction_on with
    | zero => exact h0
    | succ n ih => have := hup _ 0 ih; rwa [e0] at this
    | pred n ih => have := hdown _ 0 ih; rwa [f0] at this
  intro ⟨a, b⟩
  induction b using Int.induction_on with
  | zero => exact hA a
  | succ n ih => have := hup _ 1 ih; rwa [e1] at this
  | pred n ih => have := hdown _ 1 ih; rwa [f1] at this

/-- A function on the lattice that is invariant under unit steps is constant. -/
theorem lattice_const {α : Type*} (f : ℤ × ℤ → α) (h : ∀ z i, f (z + heightStep i) = f z) :
    ∀ z, f z = f 0 := by
  refine lattice_induction (fun z => f z = f 0) rfl (fun z i hz => ?_) (fun z i hz => ?_)
  · rw [h, hz]
  · have := h (z - heightStep i) i
    rw [sub_add_cancel] at this
    rw [← this]; exact hz

/-- The symbol `e^{ip·x} - 1` of the height at a lattice point. -/
def heightSymbol (p : Plane) (x : ℤ × ℤ) : ℂ := heightTestPhase p x - 1

theorem heightSymbol_add (p : Plane) (z : ℤ × ℤ) (i : Fin 2) :
    heightSymbol p (z + heightStep i) = heightSymbol p z + heightTestPhase p z * heightDiff p i := by
  simp only [heightSymbol, heightDiff, heightTestPhase_add]
  ring

theorem heightSymbol_sub (p : Plane) (z : ℤ × ℤ) (i : Fin 2) :
    heightSymbol p (z - heightStep i) =
      heightSymbol p z - heightTestPhase p (z - heightStep i) * heightDiff p i := by
  have := heightSymbol_add p (z - heightStep i) i
  rw [sub_add_cancel] at this
  rw [this]; ring

/-- The weighted sum of the two difference symbols. -/
def heightDiffSum (p : Plane) : ℝ := ‖heightDiff p 0‖ + ‖heightDiff p 1‖

theorem heightDiffSum_nonneg (p : Plane) : 0 ≤ heightDiffSum p := by
  unfold heightDiffSum; positivity

theorem norm_heightDiff_le (p : Plane) (i : Fin 2) : ‖heightDiff p i‖ ≤ heightDiffSum p := by
  unfold heightDiffSum
  fin_cases i <;> simp

theorem heightSymbol_bound (x : ℤ × ℤ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p, ‖heightSymbol p x‖ ≤ M * heightDiffSum p := by
  refine lattice_induction (fun z => ∃ M : ℝ, 0 ≤ M ∧ ∀ p, ‖heightSymbol p z‖ ≤ M * heightDiffSum p)
    ⟨0, le_rfl, fun p => by simp [heightSymbol, heightTestPhase_zero]⟩ ?_ ?_ x
  · rintro z i ⟨M, hM, h⟩
    refine ⟨M + 1, by positivity, fun p => ?_⟩
    rw [heightSymbol_add]
    calc ‖heightSymbol p z + heightTestPhase p z * heightDiff p i‖
        ≤ ‖heightSymbol p z‖ + ‖heightTestPhase p z * heightDiff p i‖ := norm_add_le _ _
      _ ≤ M * heightDiffSum p + heightDiffSum p := by
          rw [norm_mul, norm_heightTestPhase, one_mul]
          exact add_le_add (h p) (norm_heightDiff_le p i)
      _ = (M + 1) * heightDiffSum p := by ring
  · rintro z i ⟨M, hM, h⟩
    refine ⟨M + 1, by positivity, fun p => ?_⟩
    rw [heightSymbol_sub]
    calc ‖heightSymbol p z - heightTestPhase p (z - heightStep i) * heightDiff p i‖
        ≤ ‖heightSymbol p z‖ + ‖heightTestPhase p (z - heightStep i) * heightDiff p i‖ :=
          norm_sub_le _ _
      _ ≤ M * heightDiffSum p + heightDiffSum p := by
          rw [norm_mul, norm_heightTestPhase, one_mul]
          exact add_le_add (h p) (norm_heightDiff_le p i)
      _ = (M + 1) * heightDiffSum p := by ring

theorem measurableSet_heightSpectralSquare : MeasurableSet heightSpectralSquare := by
  have : heightSpectralSquare = ⋂ i : Fin 2, {p : Plane | |p i| ≤ Real.pi} := by
    ext p; simp [heightSpectralSquare]
  rw [this]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le (by fun_prop) measurable_const

theorem measurable_heightDiff (i : Fin 2) : Measurable fun p => heightDiff p i := by
  unfold heightDiff
  exact (measurable_heightTestPhase _).sub measurable_const

theorem measurable_heightSymbol (x : ℤ × ℤ) : Measurable fun p => heightSymbol p x :=
  (measurable_heightTestPhase x).sub measurable_const

/-- A nonnegative measurable density `s` with `|d|² s` integrable on the momentum square. -/
structure HeightSpectralWeight (s : Plane → ℝ) : Prop where
  measurable : Measurable s
  nonneg : ∀ p ∈ heightSpectralSquare, 0 ≤ s p
  integrable : IntegrableOn
    (fun p => ‖heightDiff p 0‖ ^ 2 * s p + ‖heightDiff p 1‖ ^ 2 * s p) heightSpectralSquare

theorem HeightSpectralWeight.integrableOn_of_bound {s : Plane → ℝ} (hs : HeightSpectralWeight s)
    {E : Type*} [NormedAddCommGroup E] {f : Plane → E}
    (hf : AEStronglyMeasurable f (volume.restrict heightSpectralSquare)) (M : ℝ)
    (hM : ∀ p ∈ heightSpectralSquare, ‖f p‖ ≤ M * heightDiffSum p ^ 2 * s p) :
    IntegrableOn f heightSpectralSquare := by
  refine Integrable.mono' (hs.integrable.const_mul (2 * |M|)) hf ?_
  refine (ae_restrict_iff' measurableSet_heightSpectralSquare).2
    (Filter.Eventually.of_forall fun p hp => ?_)
  have h0 := hs.nonneg p hp
  refine (hM p hp).trans ?_
  have hD : heightDiffSum p ^ 2 ≤ 2 * (‖heightDiff p 0‖ ^ 2 + ‖heightDiff p 1‖ ^ 2) := by
    unfold heightDiffSum; nlinarith [sq_nonneg (‖heightDiff p 0‖ - ‖heightDiff p 1‖)]
  calc M * heightDiffSum p ^ 2 * s p ≤ |M| * heightDiffSum p ^ 2 * s p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg _)) h0
    _ ≤ |M| * (2 * (‖heightDiff p 0‖ ^ 2 + ‖heightDiff p 1‖ ^ 2)) * s p := by
        gcongr
    _ = 2 * |M| * (‖heightDiff p 0‖ ^ 2 * s p + ‖heightDiff p 1‖ ^ 2 * s p) := by ring

theorem HeightSpectralWeight.integrableOn_symbol_mul {s : Plane → ℝ} (hs : HeightSpectralWeight s)
    (x y : ℤ × ℤ) :
    IntegrableOn (fun p => heightSymbol p x * conj (heightSymbol p y) * (s p : ℂ))
      heightSpectralSquare := by
  obtain ⟨M, hM0, hM⟩ := heightSymbol_bound x
  obtain ⟨N, hN0, hN⟩ := heightSymbol_bound y
  refine hs.integrableOn_of_bound ((((measurable_heightSymbol x).mul
    (Complex.continuous_conj.measurable.comp (measurable_heightSymbol y))).mul
    (Complex.measurable_ofReal.comp hs.measurable)).aestronglyMeasurable) (M * N) fun p hp => ?_
  have h0 := hs.nonneg p hp
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg h0]
  calc ‖heightSymbol p x‖ * ‖heightSymbol p y‖ * s p
      ≤ (M * heightDiffSum p) * (N * heightDiffSum p) * s p :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hM p) (hN p) (norm_nonneg _)
          (mul_nonneg hM0 (heightDiffSum_nonneg p))) h0
    _ = M * N * heightDiffSum p ^ 2 * s p := by ring

theorem HeightSpectralWeight.integrableOn_diff_mul {s : Plane → ℝ} (hs : HeightSpectralWeight s)
    (x y : ℤ × ℤ) (i j : Fin 2) :
    IntegrableOn (fun p => heightTestPhase p (x - y) *
      (heightDiff p i * conj (heightDiff p j) * (s p : ℂ))) heightSpectralSquare := by
  refine hs.integrableOn_of_bound (((measurable_heightTestPhase _).mul
    (((measurable_heightDiff i).mul (Complex.continuous_conj.measurable.comp (measurable_heightDiff j))).mul
      (Complex.measurable_ofReal.comp hs.measurable))).aestronglyMeasurable) 1 fun p hp => ?_
  have h0 := hs.nonneg p hp
  rw [norm_mul, norm_heightTestPhase, one_mul, norm_mul, norm_mul, Complex.norm_conj,
    Complex.norm_real, Real.norm_of_nonneg h0]
  calc ‖heightDiff p i‖ * ‖heightDiff p j‖ * s p
      ≤ heightDiffSum p * heightDiffSum p * s p :=
        mul_le_mul_of_nonneg_right (mul_le_mul (norm_heightDiff_le p i) (norm_heightDiff_le p j)
          (norm_nonneg _) (heightDiffSum_nonneg p)) h0
    _ = 1 * heightDiffSum p ^ 2 * s p := by ring

section Heights

variable (μ : ProbabilityMeasure (ℤ × ℤ → ℤ))

/-- The pinned centered height `g(x) - g(0)`. -/
def pinnedCenteredHeight (x : ℤ × ℤ) (h : ℤ × ℤ → ℤ) : ℝ :=
  coefficientRgCenteredHeight μ x h - coefficientRgCenteredHeight μ 0 h

theorem measurable_centeredHeight (x : ℤ × ℤ) :
    Measurable fun h : ℤ × ℤ → ℤ => coefficientRgCenteredHeight μ x h := by
  unfold coefficientRgCenteredHeight
  exact ((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (measurable_pi_apply x)).sub
    measurable_const

theorem measurable_pinned (x : ℤ × ℤ) :
    Measurable fun h : ℤ × ℤ → ℤ => pinnedCenteredHeight μ x h :=
  (measurable_centeredHeight μ x).sub (measurable_centeredHeight μ 0)

theorem measurable_increment (x : ℤ × ℤ) (i : Fin 2) :
    Measurable fun h : ℤ × ℤ → ℤ => centeredHeightIncrement μ x i h :=
  (measurable_centeredHeight μ _).sub (measurable_centeredHeight μ _)

theorem increment_eq (x : ℤ × ℤ) (i : Fin 2) (h : ℤ × ℤ → ℤ) :
    centeredHeightIncrement μ x i h =
      pinnedCenteredHeight μ (x + heightStep i) h - pinnedCenteredHeight μ x h := by
  unfold centeredHeightIncrement pinnedCenteredHeight; ring

theorem pinned_zero (h : ℤ × ℤ → ℤ) : pinnedCenteredHeight μ 0 h = 0 := by
  unfold pinnedCenteredHeight; ring

/-- Almost-sure boundedness of a real random variable. -/
def ABounded (f : (ℤ × ℤ → ℤ) → ℝ) : Prop :=
  ∃ M : ℝ, ∀ᵐ h ∂(μ : Measure (ℤ × ℤ → ℤ)), |f h| ≤ M

variable {μ} in
theorem ABounded.add {f g : (ℤ × ℤ → ℤ) → ℝ} (hf : ABounded μ f) (hg : ABounded μ g) :
    ABounded μ (fun h => f h + g h) := by
  obtain ⟨M, hM⟩ := hf; obtain ⟨N, hN⟩ := hg
  exact ⟨M + N, by filter_upwards [hM, hN] with h h1 h2; exact (abs_add_le _ _).trans (add_le_add h1 h2)⟩

variable {μ} in
theorem ABounded.sub {f g : (ℤ × ℤ → ℤ) → ℝ} (hf : ABounded μ f) (hg : ABounded μ g) :
    ABounded μ (fun h => f h - g h) := by
  obtain ⟨M, hM⟩ := hf; obtain ⟨N, hN⟩ := hg
  exact ⟨M + N, by filter_upwards [hM, hN] with h h1 h2; exact (abs_sub _ _).trans (add_le_add h1 h2)⟩

variable {μ} in
theorem ABounded.mul {f g : (ℤ × ℤ → ℤ) → ℝ} (hf : ABounded μ f) (hg : ABounded μ g) :
    ABounded μ (fun h => f h * g h) := by
  obtain ⟨M, hM⟩ := hf; obtain ⟨N, hN⟩ := hg
  refine ⟨M * N, ?_⟩
  filter_upwards [hM, hN] with h h1 h2
  rw [abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

theorem ABounded.const (c : ℝ) : ABounded μ (fun _ => c) := ⟨|c|, Filter.Eventually.of_forall fun _ => le_rfl⟩

variable {μ} in
theorem ABounded.finset_sum {ι : Type*} (S : Finset ι) (f : ι → (ℤ × ℤ → ℤ) → ℝ)
    (hf : ∀ i ∈ S, ABounded μ (f i)) : ABounded μ (fun h => ∑ i ∈ S, f i h) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, Filter.Eventually.of_forall fun h => by simp⟩
  | insert a S ha ih =>
    have := (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using this

variable {μ} in
theorem ABounded.integrable {f : (ℤ × ℤ → ℤ) → ℝ} (hf : ABounded μ f) (hm : Measurable f) :
    Integrable f (μ : Measure (ℤ × ℤ → ℤ)) := by
  obtain ⟨M, hM⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable M (by filter_upwards [hM] with h h1; simpa using h1)

theorem heightBounded (hpin : ∀ᵐ h ∂(μ : Measure (ℤ × ℤ → ℤ)), h 0 = 0)
    (hinc : ∀ x i, ∀ᵐ h ∂(μ : Measure (ℤ × ℤ → ℤ)),
      |((h (x + heightStep i) : ℤ) : ℝ) - (h x : ℝ)| ≤ 1) (x : ℤ × ℤ) :
    ABounded μ (fun h => ((h x : ℤ) : ℝ)) := by
  refine lattice_induction (fun z => ABounded μ (fun h => ((h z : ℤ) : ℝ))) ?_ ?_ ?_ x
  · exact ⟨0, by filter_upwards [hpin] with h h1; simp [h1]⟩
  · rintro z i ⟨M, hM⟩
    refine ⟨M + 1, ?_⟩
    filter_upwards [hM, hinc z i] with h h1 h2
    have := abs_sub_abs_le_abs_sub (((h (z + heightStep i) : ℤ) : ℝ)) ((h z : ℤ) : ℝ)
    linarith
  · rintro z i ⟨M, hM⟩
    refine ⟨M + 1, ?_⟩
    filter_upwards [hM, hinc (z - heightStep i) i] with h h1 h2
    rw [sub_add_cancel] at h2
    have := abs_sub_abs_le_abs_sub (((h z : ℤ) : ℝ)) ((h (z - heightStep i) : ℤ) : ℝ)
    rw [abs_sub_comm] at h2
    linarith [abs_sub_abs_le_abs_sub (((h (z - heightStep i) : ℤ) : ℝ)) ((h z : ℤ) : ℝ)]

theorem centeredHeight_bounded (hpin : ∀ᵐ h ∂(μ : Measure (ℤ × ℤ → ℤ)), h 0 = 0)
    (hinc : ∀ x i, ∀ᵐ h ∂(μ : Measure (ℤ × ℤ → ℤ)),
      |((h (x + heightStep i) : ℤ) : ℝ) - (h x : ℝ)| ≤ 1) (x : ℤ × ℤ) :
    ABounded μ (fun h => coefficientRgCenteredHeight μ x h) := by
  unfold coefficientRgCenteredHeight
  exact (heightBounded μ hpin hinc x).sub (ABounded.const μ _)

theorem pinned_bounded (hpin : ∀ᵐ h ∂(μ : Measure (ℤ × ℤ → ℤ)), h 0 = 0)
    (hinc : ∀ x i, ∀ᵐ h ∂(μ : Measure (ℤ × ℤ → ℤ)),
      |((h (x + heightStep i) : ℤ) : ℝ) - (h x : ℝ)| ≤ 1) (x : ℤ × ℤ) :
    ABounded μ (fun h => pinnedCenteredHeight μ x h) :=
  (centeredHeight_bounded μ hpin hinc x).sub (centeredHeight_bounded μ hpin hinc 0)

section Identity

variable {s : Plane → ℝ}

/-- The complex covariance integral `K(x,y) = ∫ (e^{ipx}-1) conj(e^{ipy}-1) s dp`. -/
def symbolCovariance (s : Plane → ℝ) (x y : ℤ × ℤ) : ℂ :=
  ∫ p in heightSpectralSquare, heightSymbol p x * conj (heightSymbol p y) * (s p : ℂ)

theorem symbolCovariance_zero_left (s : Plane → ℝ) (y : ℤ × ℤ) : symbolCovariance s 0 y = 0 := by
  simp [symbolCovariance, heightSymbol, heightTestPhase_zero]

theorem symbolCovariance_zero_right (s : Plane → ℝ) (x : ℤ × ℤ) : symbolCovariance s x 0 = 0 := by
  simp [symbolCovariance, heightSymbol, heightTestPhase_zero]

theorem symbolCovariance_step (hs : HeightSpectralWeight s) (x y : ℤ × ℤ) (i j : Fin 2) :
    (symbolCovariance s (x + heightStep i) (y + heightStep j) - symbolCovariance s x (y + heightStep j)) -
      (symbolCovariance s (x + heightStep i) y - symbolCovariance s x y) =
      ∫ p in heightSpectralSquare, heightTestPhase p (x - y) *
        (heightDiff p i * conj (heightDiff p j) * (s p : ℂ)) := by
  unfold symbolCovariance
  have h1 := hs.integrableOn_symbol_mul (x + heightStep i) (y + heightStep j)
  have h2 := hs.integrableOn_symbol_mul x (y + heightStep j)
  have h3 := hs.integrableOn_symbol_mul (x + heightStep i) y
  have h4 := hs.integrableOn_symbol_mul x y
  have e1 := integral_sub h1 h2
  have e2 := integral_sub h3 h4
  have e3 := integral_sub (h1.sub h2) (h3.sub h4)
  simp only [Pi.sub_apply] at e3
  rw [← e1, ← e2, ← e3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [heightSymbol_add, map_add, map_mul]
  rw [heightTestPhase_sub]
  ring

theorem symbolCovariance_step_left (hs : HeightSpectralWeight s) (x y : ℤ × ℤ) (i : Fin 2) :
    symbolCovariance s (x + heightStep i) y - symbolCovariance s x y =
      ∫ p in heightSpectralSquare, (heightTestPhase p x * heightDiff p i) *
        conj (heightSymbol p y) * (s p : ℂ) := by
  unfold symbolCovariance
  rw [← integral_sub (hs.integrableOn_symbol_mul _ _) (hs.integrableOn_symbol_mul _ _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [heightSymbol_add]
  ring

/-- The pinned covariance `E[(g(x)-g(0))(g(y)-g(0))]` equals its spectral formula. -/
theorem pinned_cov_eq (hpin : ∀ᵐ h ∂(μ : Measure (ℤ × ℤ → ℤ)), h 0 = 0)
    (hinc : ∀ x i, ∀ᵐ h ∂(μ : Measure (ℤ × ℤ → ℤ)),
      |((h (x + heightStep i) : ℤ) : ℝ) - (h x : ℝ)| ≤ 1)
    (hs : HeightSpectralWeight s)
    (hcov : ∀ (x y : ℤ × ℤ) (i j : Fin 2),
      (((2 * Real.pi) ^ 2 : ℝ) : ℂ) *
        ((∫ h, centeredHeightIncrement μ x i h * centeredHeightIncrement μ y j h
          ∂(μ : Measure (ℤ × ℤ → ℤ)) : ℝ) : ℂ) =
      ∫ p in heightSpectralSquare, heightTestPhase p (x - y) *
        (heightDiff p i * conj (heightDiff p j) * (s p : ℂ)))
    (x y : ℤ × ℤ) :
    (((2 * Real.pi) ^ 2 : ℝ) : ℂ) *
      ((∫ h, pinnedCenteredHeight μ x h * pinnedCenteredHeight μ y h
        ∂(μ : Measure (ℤ × ℤ → ℤ)) : ℝ) : ℂ) = symbolCovariance s x y := by
  set Cx : ℂ := (((2 * Real.pi) ^ 2 : ℝ) : ℂ) with hCx
  have hb := pinned_bounded μ hpin hinc
  have hm := measurable_pinned μ
  have hz : ∀ i x, ABounded μ (fun h => centeredHeightIncrement μ x i h) := fun i x => by
    have := (hb (x + heightStep i)).sub (hb x)
    simpa [increment_eq] using this
  have hzm := measurable_increment μ
  -- real integrals
  let Cc : ℤ × ℤ → ℤ × ℤ → ℝ := fun x y => ∫ h, pinnedCenteredHeight μ x h * pinnedCenteredHeight μ y h
    ∂(μ : Measure (ℤ × ℤ → ℤ))
  let Z : Fin 2 → ℤ × ℤ → ℤ × ℤ → ℝ := fun i x y =>
    ∫ h, centeredHeightIncrement μ x i h * pinnedCenteredHeight μ y h ∂(μ : Measure (ℤ × ℤ → ℤ))
  have E1 : ∀ x y i, Cc (x + heightStep i) y - Cc x y = Z i x y := by
    intro x y i
    have i1 : Integrable (fun h => pinnedCenteredHeight μ (x + heightStep i) h *
        pinnedCenteredHeight μ y h) (μ : Measure (ℤ × ℤ → ℤ)) :=
      ((hb _).mul (hb y)).integrable ((hm _).mul (hm y))
    have i2 : Integrable (fun h => pinnedCenteredHeight μ x h * pinnedCenteredHeight μ y h)
        (μ : Measure (ℤ × ℤ → ℤ)) := ((hb x).mul (hb y)).integrable ((hm x).mul (hm y))
    simp only [Cc, Z]
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    simp only [increment_eq]; ring
  have E2 : ∀ x y i j, Z i x (y + heightStep j) - Z i x y =
      ∫ h, centeredHeightIncrement μ x i h * centeredHeightIncrement μ y j h
        ∂(μ : Measure (ℤ × ℤ → ℤ)) := by
    intro x y i j
    have i1 : Integrable (fun h => centeredHeightIncrement μ x i h *
        pinnedCenteredHeight μ (y + heightStep j) h) (μ : Measure (ℤ × ℤ → ℤ)) :=
      ((hz i x).mul (hb _)).integrable ((hzm x i).mul (hm _))
    have i2 : Integrable (fun h => centeredHeightIncrement μ x i h * pinnedCenteredHeight μ y h)
        (μ : Measure (ℤ × ℤ → ℤ)) := ((hz i x).mul (hb y)).integrable ((hzm x i).mul (hm y))
    simp only [Z]
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    simp only [increment_eq _ y j]; ring
  -- the step-difference
  let Â : Fin 2 → ℤ × ℤ → ℤ × ℤ → ℂ := fun i x y =>
    Cx * (Z i x y : ℂ) - (symbolCovariance s (x + heightStep i) y - symbolCovariance s x y)
  have hÂstep : ∀ i x y j, Â i x (y + heightStep j) = Â i x y := by
    intro i x y j
    have h1 := hcov x y i j
    rw [← E2, ← symbolCovariance_step hs x y i j] at h1
    simp only [Â]
    push_cast at h1 ⊢
    linear_combination h1
  have hÂ0 : ∀ i x, Â i x 0 = 0 := by
    intro i x
    have : Z i x 0 = 0 := by
      simp only [Z, pinned_zero, mul_zero, integral_zero]
    simp [Â, this, symbolCovariance_zero_right]
  have hÂ : ∀ i x y, Â i x y = 0 := by
    intro i x y
    rw [lattice_const (Â i x) (fun z j => hÂstep i x z j) y, hÂ0]
  -- the main difference
  let B : ℤ × ℤ → ℤ × ℤ → ℂ := fun x y => Cx * (Cc x y : ℂ) - symbolCovariance s x y
  have hBstep : ∀ y x i, B (x + heightStep i) y = B x y := by
    intro y x i
    have h1 := hÂ i x y
    simp only [Â] at h1
    have e1 := E1 x y i
    simp only [B]
    have : (Cc (x + heightStep i) y : ℂ) = Cc x y + Z i x y := by
      rw [← e1]; push_cast; ring
    rw [this]
    linear_combination h1
  have hB0 : ∀ y, B 0 y = 0 := by
    intro y
    have : Cc 0 y = 0 := by simp only [Cc, pinned_zero, zero_mul, integral_zero]
    simp [B, this, symbolCovariance_zero_left]
  have this : B x y = B 0 y := lattice_const (fun x => B x y) (fun z i => hBstep y z i) x
  have h0 := hB0 y
  have hfin : B x y = 0 := by rw [this, h0]
  simp only [B] at hfin
  exact sub_eq_zero.1 hfin

/-- The weighted symbol bound for a finite family. -/
theorem weightedSymbol_bound (A : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p, ‖∑ x ∈ A, (w x : ℂ) * heightSymbol p x‖ ≤ M * heightDiffSum p := by
  choose M hM0 hM using heightSymbol_bound
  refine ⟨∑ x ∈ A, |w x| * M x, Finset.sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (hM0 x),
    fun p => ?_⟩
  calc ‖∑ x ∈ A, (w x : ℂ) * heightSymbol p x‖ ≤ ∑ x ∈ A, ‖(w x : ℂ) * heightSymbol p x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ x ∈ A, |w x| * M x * heightDiffSum p := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hM x p) (abs_nonneg _)
    _ = (∑ x ∈ A, |w x| * M x) * heightDiffSum p := by rw [Finset.sum_mul]

/-- The scalar spectral identity for finite zero-sum weights, from the increment covariance. -/
theorem centeredHeightScalarSpectralIdentity_of_incrementCovariance
    (hpin : ∀ᵐ h ∂(μ : Measure (ℤ × ℤ → ℤ)), h 0 = 0)
    (hinc : ∀ x i, ∀ᵐ h ∂(μ : Measure (ℤ × ℤ → ℤ)),
      |((h (x + heightStep i) : ℤ) : ℝ) - (h x : ℝ)| ≤ 1)
    (hs : HeightSpectralWeight s)
    (hcov : ∀ (x y : ℤ × ℤ) (i j : Fin 2),
      (((2 * Real.pi) ^ 2 : ℝ) : ℂ) *
        ((∫ h, centeredHeightIncrement μ x i h * centeredHeightIncrement μ y j h
          ∂(μ : Measure (ℤ × ℤ → ℤ)) : ℝ) : ℂ) =
      ∫ p in heightSpectralSquare, heightTestPhase p (x - y) *
        (heightDiff p i * conj (heightDiff p j) * (s p : ℂ))) :
    CenteredHeightScalarSpectralIdentity μ s := by
  intro A w hw
  have hb := pinned_bounded μ hpin hinc
  have hm := measurable_pinned μ
  -- the weighted height equals the weighted pinned height
  have hY : ∀ h, ∑ x ∈ A, w x * coefficientRgCenteredHeight μ x h =
      ∑ x ∈ A, w x * pinnedCenteredHeight μ x h := by
    intro h
    simp only [pinnedCenteredHeight, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw,
      zero_mul, sub_zero]
  have hYb : ABounded μ (fun h => ∑ x ∈ A, w x * pinnedCenteredHeight μ x h) :=
    ABounded.finset_sum A _ fun x _ => (ABounded.const μ (w x)).mul (hb x)
  have hYm : Measurable (fun h : ℤ × ℤ → ℤ => ∑ x ∈ A, w x * pinnedCenteredHeight μ x h) :=
    Finset.measurable_sum A fun x _ => measurable_const.mul (hm x)
  have hint1 : Integrable (fun h => (∑ x ∈ A, w x * coefficientRgCenteredHeight μ x h) ^ 2)
      (μ : Measure (ℤ × ℤ → ℤ)) := by
    simp_rw [hY, sq]
    exact (hYb.mul hYb).integrable (hYm.mul hYm)
  -- the spectral side
  have hphase : ∀ p, ∑ x ∈ A, (w x : ℂ) * heightTestPhase p x =
      ∑ x ∈ A, (w x : ℂ) * heightSymbol p x := by
    intro p
    have hwC : ∑ x ∈ A, (w x : ℂ) = 0 := by exact_mod_cast hw
    simp only [heightSymbol, mul_sub, Finset.sum_sub_distrib, mul_one, hwC, sub_zero]
  obtain ⟨M, hM0, hM⟩ := weightedSymbol_bound A w
  have hsm : Measurable fun p : Plane => ‖∑ x ∈ A, (w x : ℂ) * heightTestPhase p x‖ ^ 2 * s p :=
    ((Finset.measurable_sum A fun x _ => measurable_const.mul (measurable_heightTestPhase x)).norm.pow_const 2).mul
      hs.measurable
  have hint2 : IntegrableOn (fun p => ‖∑ x ∈ A, (w x : ℂ) * heightTestPhase p x‖ ^ 2 * s p)
      heightSpectralSquare := by
    refine hs.integrableOn_of_bound hsm.aestronglyMeasurable (M ^ 2) fun p hp => ?_
    have h0 := hs.nonneg p hp
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) h0), hphase]
    calc ‖∑ x ∈ A, (w x : ℂ) * heightSymbol p x‖ ^ 2 * s p
        ≤ (M * heightDiffSum p) ^ 2 * s p :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hM p) 2) h0
      _ = M ^ 2 * heightDiffSum p ^ 2 * s p := by ring
  -- the pointwise identity of the spectral integrand
  have hspec : (((∫ p in heightSpectralSquare, ‖∑ x ∈ A, (w x : ℂ) * heightTestPhase p x‖ ^ 2 * s p : ℝ)) : ℂ) =
      ∑ x ∈ A, ∑ y ∈ A, (w x : ℂ) * (w y : ℂ) * symbolCovariance s x y := by
    rw [← integral_complex_ofReal]
    have hpt : ∀ p, (((‖∑ x ∈ A, (w x : ℂ) * heightTestPhase p x‖ ^ 2 * s p : ℝ)) : ℂ) =
        ∑ x ∈ A, ∑ y ∈ A, (w x : ℂ) * (w y : ℂ) *
          (heightSymbol p x * conj (heightSymbol p y) * (s p : ℂ)) := by
      intro p
      rw [hphase, Complex.ofReal_mul, Complex.sq_norm, ← Complex.mul_conj]
      simp only [map_sum, map_mul, Complex.conj_ofReal]
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    simp_rw [hpt]
    have hi : ∀ x y, IntegrableOn (fun p => (w x : ℂ) * (w y : ℂ) *
        (heightSymbol p x * conj (heightSymbol p y) * (s p : ℂ))) heightSpectralSquare :=
      fun x y => (hs.integrableOn_symbol_mul x y).const_mul _
    rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hi x y)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ (fun y _ => hi x y)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_const_mul]
    rfl
  -- the probabilistic side
  have hprob : (((2 * Real.pi) ^ 2 : ℝ) : ℂ) *
      ((∫ h, (∑ x ∈ A, w x * coefficientRgCenteredHeight μ x h) ^ 2
        ∂(μ : Measure (ℤ × ℤ → ℤ)) : ℝ) : ℂ) =
      ∑ x ∈ A, ∑ y ∈ A, (w x : ℂ) * (w y : ℂ) * symbolCovariance s x y := by
    have hpt : ∀ h, (∑ x ∈ A, w x * coefficientRgCenteredHeight μ x h) ^ 2 =
        ∑ x ∈ A, ∑ y ∈ A, w x * w y * (pinnedCenteredHeight μ x h * pinnedCenteredHeight μ y h) := by
      intro h
      rw [hY, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    simp_rw [hpt]
    have hi : ∀ x y, Integrable (fun h => w x * w y *
        (pinnedCenteredHeight μ x h * pinnedCenteredHeight μ y h)) (μ : Measure (ℤ × ℤ → ℤ)) :=
      fun x y => (((hb x).mul (hb y)).integrable ((hm x).mul (hm y))).const_mul _
    rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hi x y),
      Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ (fun y _ => hi x y), Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_const_mul]
    have := pinned_cov_eq μ hpin hinc hs hcov x y
    calc (((2 * Real.pi) ^ 2 : ℝ) : ℂ) * (((w x * w y * ∫ h, pinnedCenteredHeight μ x h *
          pinnedCenteredHeight μ y h ∂(μ : Measure (ℤ × ℤ → ℤ)) : ℝ)) : ℂ)
        = (w x : ℂ) * (w y : ℂ) * ((((2 * Real.pi) ^ 2 : ℝ) : ℂ) * ((∫ h, pinnedCenteredHeight μ x h *
          pinnedCenteredHeight μ y h ∂(μ : Measure (ℤ × ℤ → ℤ)) : ℝ) : ℂ)) := by
          push_cast; ring
      _ = _ := by rw [this]
  refine ⟨hint1, hint2, ?_⟩
  have hpi : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
  rw [eq_div_iff hpi.ne']
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, hspec.trans hprob.symm]
  push_cast
  ring

end Identity

end Heights

end

end TiltedIsing.Impl.Height
