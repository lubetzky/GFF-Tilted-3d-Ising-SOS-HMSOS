-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import TiltedIsing.Frozen.Defs.TestPairing
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Fourier bound for zero-integral height tests

Formalization of `eq:height-test-fourier-bound`, the proof of Corollary 5.57 [`cor:height-covariance-limit`].
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace TiltedIsing.Impl.Height

abbrev HeightTestPlane := EuclideanSpace ℝ (Fin 2)

/-- One coordinate interval in the half-open source cell, with endpoints `z/k` and `(z+1)/k`
(`eq:height-test-fourier-bound`, the proof of Corollary 5.57 [`cor:height-covariance-limit`]). -/
def heightTestCoordinateCell (k : ℕ+) (z : ℤ) : Set ℝ :=
  Set.Ico (z • (((k : ℕ) : ℝ)⁻¹)) ((z + 1) • (((k : ℕ) : ℝ)⁻¹))

/-- The half-open square cell `x/k + [0,1/k)²` used to define the height-test weights
(`eq:height-test-fourier-bound`, the proof of Corollary 5.57 [`cor:height-covariance-limit`]). -/
def heightTestCell (k : ℕ+) (x : ℤ × ℤ) : Set HeightTestPlane :=
  (WithLp.ofLp : HeightTestPlane → (Fin 2 → ℝ)) ⁻¹'
    Set.univ.pi (fun i : Fin 2 =>
      heightTestCoordinateCell k (if i.val = 0 then x.1 else x.2))

private theorem heightTestCoordinateCell_mem_iff (k : ℕ+) (z : ℤ) (u : ℝ) :
    u ∈ heightTestCoordinateCell k z ↔
      (z : ℝ) / ((k : ℕ) : ℝ) ≤ u ∧
        u < ((z : ℝ) + 1) / ((k : ℕ) : ℝ) := by
  simp [heightTestCoordinateCell, zsmul_eq_mul, div_eq_mul_inv,
    Int.cast_add, Int.cast_one]

private theorem heightTestCell_eq_source (k : ℕ+) (x : ℤ × ℤ) :
    heightTestCell k x = {u | (x.1 : ℝ) / ((k : ℕ) : ℝ) ≤ u 0 ∧
      u 0 < ((x.1 : ℝ) + 1) / ((k : ℕ) : ℝ) ∧
      (x.2 : ℝ) / ((k : ℕ) : ℝ) ≤ u 1 ∧
      u 1 < ((x.2 : ℝ) + 1) / ((k : ℕ) : ℝ)} := by
  ext u
  simp [heightTestCell, Set.mem_pi, heightTestCoordinateCell_mem_iff]
  tauto

private theorem heightTestCoordinateCell_iUnion (k : ℕ+) :
    (⋃ z : ℤ, heightTestCoordinateCell k z) = Set.univ := by
  have hk : 0 < ((k : ℕ) : ℝ) := by exact_mod_cast k.property
  have hp : 0 < (((k : ℕ) : ℝ)⁻¹) := inv_pos.mpr hk
  change (⋃ z : ℤ, Set.Ico (z • (((k : ℕ) : ℝ)⁻¹))
      ((z + 1) • (((k : ℕ) : ℝ)⁻¹))) = Set.univ
  exact iUnion_Ico_zsmul hp

private theorem heightTestCoordinateCell_pairwiseDisjoint (k : ℕ+) :
    Pairwise (Function.onFun Disjoint (heightTestCoordinateCell k)) := by
  change Pairwise (Function.onFun Disjoint (fun z : ℤ =>
    Set.Ico (z • (((k : ℕ) : ℝ)⁻¹))
      ((z + 1) • (((k : ℕ) : ℝ)⁻¹))))
  exact Set.pairwise_disjoint_Ico_zsmul (((k : ℕ) : ℝ)⁻¹)

private theorem heightTestCell_iUnion (k : ℕ+) :
    (⋃ x : ℤ × ℤ, heightTestCell k x) = Set.univ := by
  ext u
  constructor
  · intro _
    simp
  · intro _
    have h0 : u.ofLp 0 ∈ ⋃ z : ℤ, heightTestCoordinateCell k z := by
      rw [heightTestCoordinateCell_iUnion]
      simp
    have h1 : u.ofLp 1 ∈ ⋃ z : ℤ, heightTestCoordinateCell k z := by
      rw [heightTestCoordinateCell_iUnion]
      simp
    rcases Set.mem_iUnion.mp h0 with ⟨a, ha⟩
    rcases Set.mem_iUnion.mp h1 with ⟨b, hb⟩
    refine Set.mem_iUnion.mpr ⟨(a, b), ?_⟩
    rw [heightTestCell_eq_source]
    exact ⟨(heightTestCoordinateCell_mem_iff k a _).mp ha |>.1,
      (heightTestCoordinateCell_mem_iff k a _).mp ha |>.2,
      (heightTestCoordinateCell_mem_iff k b _).mp hb |>.1,
      (heightTestCoordinateCell_mem_iff k b _).mp hb |>.2⟩

private theorem heightTestCell_pairwiseDisjoint (k : ℕ+) :
    Pairwise (Function.onFun Disjoint (heightTestCell k)) := by
  intro x y hxy
  have hbox : Disjoint
      (Set.univ.pi (fun i : Fin 2 => heightTestCoordinateCell k
        (if i.val = 0 then x.1 else x.2)))
      (Set.univ.pi (fun i : Fin 2 => heightTestCoordinateCell k
        (if i.val = 0 then y.1 else y.2))) := by
    rw [Set.disjoint_univ_pi]
    by_cases h0 : x.1 = y.1
    · have h1 : x.2 ≠ y.2 := by
        intro h2
        exact hxy (Prod.ext h0 h2)
      exact ⟨1, (heightTestCoordinateCell_pairwiseDisjoint k) h1⟩
    · exact ⟨0, (heightTestCoordinateCell_pairwiseDisjoint k) h0⟩
  change Disjoint
    ((WithLp.ofLp : HeightTestPlane → (Fin 2 → ℝ)) ⁻¹'
      Set.univ.pi (fun i : Fin 2 => heightTestCoordinateCell k
        (if i.val = 0 then x.1 else x.2)))
    ((WithLp.ofLp : HeightTestPlane → (Fin 2 → ℝ)) ⁻¹'
      Set.univ.pi (fun i : Fin 2 => heightTestCoordinateCell k
        (if i.val = 0 then y.1 else y.2)))
  exact hbox.preimage WithLp.ofLp

private theorem heightTestCell_measurable (k : ℕ+) (x : ℤ × ℤ) :
    MeasurableSet (heightTestCell k x) := by
  unfold heightTestCell
  exact (MeasurableSet.univ_pi fun i => measurableSet_Ico).preimage (by fun_prop)

private theorem heightTestCoordinateCell_volume (k : ℕ+) (z : ℤ) :
    volume (heightTestCoordinateCell k z) =
      ENNReal.ofReal (((k : ℕ) : ℝ)⁻¹) := by
  rw [heightTestCoordinateCell, Real.volume_Ico]
  have hlen : (z + 1) • (((k : ℕ) : ℝ)⁻¹) -
      z • (((k : ℕ) : ℝ)⁻¹) = (((k : ℕ) : ℝ)⁻¹) := by
    simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one]
    ring
  rw [hlen]

private theorem heightTestCell_volume (k : ℕ+) (x : ℤ × ℤ) :
    volume (heightTestCell k x) =
      ENNReal.ofReal (((k : ℕ) : ℝ)⁻¹) * ENNReal.ofReal (((k : ℕ) : ℝ)⁻¹) := by
  rw [heightTestCell]
  have hmeas : MeasurableSet (Set.univ.pi fun i : Fin 2 =>
      heightTestCoordinateCell k (if i.val = 0 then x.1 else x.2)) :=
    MeasurableSet.univ_pi fun i => measurableSet_Ico
  rw [(PiLp.volume_preserving_ofLp (ι := Fin 2)).measure_preimage hmeas.nullMeasurableSet]
  rw [volume_pi_pi]
  simp_rw [heightTestCoordinateCell_volume]
  simp [pow_two]

private theorem heightTestCell_integral_tsum {f : HeightTestPlane → ℝ}
    (hf : Integrable f volume) (k : ℕ+) :
    ∑' x : ℤ × ℤ, ∫ u in heightTestCell k x, f u = ∫ u, f u := by
  have h := integral_iUnion (fun x => heightTestCell_measurable k x)
      (heightTestCell_pairwiseDisjoint k)
      (by simpa [IntegrableOn, heightTestCell_iUnion] using hf)
  simpa [heightTestCell_iUnion] using h.symm

/-- The source cell integral `w_{k,F}(x)` (`eq:height-test-fourier-bound`, the proof of Corollary 5.57 [`cor:height-covariance-limit`]). -/
noncomputable def heightTestWeight (k : ℕ+) (F : HeightTestPlane → ℝ)
    (x : ℤ × ℤ) : ℝ :=
  ∫ u in heightTestCell k x, F u

/-- The scalar product `p · x` used in the lattice phase
(`eq:height-test-fourier-bound`, the proof of Corollary 5.57 [`cor:height-covariance-limit`]). -/
def heightTestAngle (p : HeightTestPlane) (x : ℤ × ℤ) : ℝ :=
  p 0 * (x.1 : ℝ) + p 1 * (x.2 : ℝ)

/-- The phase `e^{i p·x}` on the lattice `ℤ²`. -/
noncomputable def heightTestPhase (p : HeightTestPlane) (x : ℤ × ℤ) : ℂ :=
  Complex.exp (Complex.I * (heightTestAngle p x : ℂ))

/-- The Fourier series of the cell weights (`eq:height-test-fourier-bound`, the proof of Corollary 5.57 [`cor:height-covariance-limit`]). -/
noncomputable def heightTestFourier (k : ℕ+) (F : HeightTestPlane → ℝ)
    (p : HeightTestPlane) : ℂ :=
  ∑' x : ℤ × ℤ,
    (heightTestWeight k F x : ℂ) * heightTestPhase p x

private def heightTestForwardDiffN (h : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | n + 1, f => fun x => heightTestForwardDiffN h n f (x + h) -
      heightTestForwardDiffN h n f x

private theorem heightTestForwardDiffN_contDiff (h : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    ∀ n, ContDiff ℝ ∞ (heightTestForwardDiffN h n f) := by
  intro n
  induction n with
  | zero => simpa [heightTestForwardDiffN] using hf
  | succ n ih =>
      simpa [heightTestForwardDiffN] using
        (ih.comp (contDiff_id.add contDiff_const)).sub ih

private theorem heightTestForwardDiffN_deriv (h : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    ∀ n, deriv (heightTestForwardDiffN h n f) =
      heightTestForwardDiffN h n (deriv f) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      funext x
      have hg : ContDiff ℝ ∞ (heightTestForwardDiffN h n f) :=
        heightTestForwardDiffN_contDiff h hf n
      have hshift : ContDiff ℝ ∞
          (fun y => heightTestForwardDiffN h n f (y + h)) :=
        hg.comp (contDiff_id.add contDiff_const)
      change deriv (fun y => heightTestForwardDiffN h n f (y + h) -
        heightTestForwardDiffN h n f y) x = _
      rw [deriv_fun_sub (hshift.contDiffAt.differentiableAt (by simp))
        (hg.contDiffAt.differentiableAt (by simp))]
      rw [deriv_comp_add_const, ih]
      rfl

private theorem heightTest_contDiff_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := by
  rw [contDiff_iff_iteratedDeriv]
  rw [contDiff_iff_iteratedDeriv] at hf
  constructor
  · intro n hn
    rw [← iteratedDeriv_succ']
    exact hf.1 (n + 1) (by simp)
  · intro n hn
    rw [← iteratedDeriv_succ']
    exact hf.2 (n + 1) (by simp)

private theorem heightTestForwardDiffN_bound (h : ℝ) (hh : 0 ≤ h)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (B : ℝ) (n : ℕ)
    (hB : ∀ j ≤ n, ∀ x, ‖iteratedDeriv j f x‖ ≤ B) :
    ∀ x, ‖heightTestForwardDiffN h n f x‖ ≤ B * h ^ n := by
  induction n generalizing f with
  | zero =>
      intro x
      simpa [heightTestForwardDiffN, iteratedDeriv] using hB 0 (by omega) x
  | succ n ih =>
      have hf' : ContDiff ℝ ∞ (deriv f) := heightTest_contDiff_deriv hf
      have hB' : ∀ j ≤ n, ∀ x, ‖iteratedDeriv j (deriv f) x‖ ≤ B := by
        intro j hj x
        rw [← iteratedDeriv_succ']
        exact hB (j + 1) (by omega) x
      intro x
      have hg : ContDiff ℝ ∞ (heightTestForwardDiffN h n f) :=
        heightTestForwardDiffN_contDiff h hf n
      have hderiv : ∀ y,
          ‖deriv (heightTestForwardDiffN h n f) y‖ ≤ B * h ^ n := by
        intro y
        rw [heightTestForwardDiffN_deriv h hf n]
        exact ih hf' hB' y
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun y _ => hg.contDiffAt.differentiableAt (by simp))
        (fun y _ => hderiv y) convex_univ (Set.mem_univ x)
        (Set.mem_univ (x + h))
      have hbound :
          ‖heightTestForwardDiffN h n f (x + h) -
              heightTestForwardDiffN h n f x‖ ≤ B * h ^ n * h := by
        simpa [Real.norm_eq_abs, abs_of_nonneg hh] using hmv
      calc
        ‖heightTestForwardDiffN h (n + 1) f x‖ =
            ‖heightTestForwardDiffN h n f (x + h) -
              heightTestForwardDiffN h n f x‖ := by rfl
        _ ≤ B * h ^ n * h := hbound
        _ = B * h ^ (n + 1) := by rw [pow_succ]; ring


private noncomputable def heightTestDirectionalDerivN (v : HeightTestPlane) :
    ℕ → (HeightTestPlane → ℝ) → HeightTestPlane → ℝ
  | 0, f => f
  | n + 1, f => fun x => fderiv ℝ (heightTestDirectionalDerivN v n f) x v

private theorem heightTestDirectionalDerivN_contDiff (v : HeightTestPlane)
    {f : HeightTestPlane → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ n, ContDiff ℝ ∞ (heightTestDirectionalDerivN v n f) := by
  intro n
  induction n with
  | zero => simpa [heightTestDirectionalDerivN] using hf
  | succ n ih =>
      change ContDiff ℝ ∞
        (fun x => (fderiv ℝ (heightTestDirectionalDerivN v n f) x) v)
      simpa [Function.comp_def] using
        (ih.contDiff_fderiv_apply (m := ∞) (by simp)).comp
          (contDiff_id.prodMk contDiff_const)

private theorem heightTestDirectionalDerivN_deriv (v : HeightTestPlane)
    {f : HeightTestPlane → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ n (x : HeightTestPlane) (t : ℝ),
      deriv (fun s : ℝ => heightTestDirectionalDerivN v n f (x + s • v)) t =
        heightTestDirectionalDerivN v (n + 1) f (x + t • v) := by
  intro n
  induction n with
  | zero =>
      intro x t
      have hline : HasDerivAt (fun s : ℝ => x + s • v) v t := by
        have hs : HasDerivAt (fun s : ℝ => s • v) v t := by
          simpa using (hasDerivAt_id t).smul_const v
        simpa using hs.const_add x
      have hF : HasFDerivAt f (fderiv ℝ f (x + t • v)) (x + t • v) :=
        ((hf.differentiable (by simp)).differentiableAt).hasFDerivAt
      have hc := hF.comp_hasDerivAt t hline
      simpa [heightTestDirectionalDerivN, Function.comp_def] using hc.deriv
  | succ n ih =>
      intro x t
      have hhn : ContDiff ℝ ∞ (heightTestDirectionalDerivN v (n + 1) f) :=
        heightTestDirectionalDerivN_contDiff v hf (n + 1)
      have hline : HasDerivAt (fun s : ℝ => x + s • v) v t := by
        have hs : HasDerivAt (fun s : ℝ => s • v) v t := by
          simpa using (hasDerivAt_id t).smul_const v
        simpa using hs.const_add x
      have hF : HasFDerivAt (heightTestDirectionalDerivN v (n + 1) f)
          (fderiv ℝ (heightTestDirectionalDerivN v (n + 1) f) (x + t • v))
          (x + t • v) :=
        ((hhn.differentiable (by simp)).differentiableAt).hasFDerivAt
      have hc := hF.comp_hasDerivAt t hline
      simpa [heightTestDirectionalDerivN, Function.comp_def] using hc.deriv

private theorem heightTestDirectionalDerivN_add (v : HeightTestPlane) (n m : ℕ)
    (f : HeightTestPlane → ℝ) :
    heightTestDirectionalDerivN v n (heightTestDirectionalDerivN v m f) =
      heightTestDirectionalDerivN v (m + n) f := by
  induction n with
  | zero => simp [heightTestDirectionalDerivN]
  | succ n ih =>
      funext x
      simp only [heightTestDirectionalDerivN]
      rw [ih]
      rfl

private theorem heightTestDirectionalDerivN_iteratedDeriv (v : HeightTestPlane) :
    ∀ n, ∀ {f : HeightTestPlane → ℝ}, ContDiff ℝ ∞ f → ∀ x t,
      iteratedDeriv n (fun s : ℝ => f (x + s • v)) t =
        heightTestDirectionalDerivN v n f (x + t • v) := by
  intro n
  induction n with
  | zero => intro f hf x t; simp [iteratedDeriv, heightTestDirectionalDerivN]
  | succ n ih =>
      intro f hf x t
      rw [iteratedDeriv_succ']
      have hcomp : deriv (fun s : ℝ => f (x + s • v)) =
          (fun s => heightTestDirectionalDerivN v 1 f (x + s • v)) := by
        funext s
        simpa [heightTestDirectionalDerivN] using
          heightTestDirectionalDerivN_deriv v hf 0 x s
      rw [hcomp]
      have hdf : ContDiff ℝ ∞ (heightTestDirectionalDerivN v 1 f) :=
        heightTestDirectionalDerivN_contDiff v hf 1
      rw [ih hdf]
      calc
        heightTestDirectionalDerivN v n (heightTestDirectionalDerivN v 1 f)
            (x + t • v) = heightTestDirectionalDerivN v (1 + n) f (x + t • v) := by
              rw [heightTestDirectionalDerivN_add]
        _ = heightTestDirectionalDerivN v (n + 1) f (x + t • v) := by
          rw [Nat.add_comm 1 n]

private theorem heightTestDirectionalDerivN_hasCompactSupport (v : HeightTestPlane)
    {f : HeightTestPlane → ℝ} (hf : HasCompactSupport f) :
    ∀ n, HasCompactSupport (heightTestDirectionalDerivN v n f) := by
  intro n
  induction n with
  | zero => simpa [heightTestDirectionalDerivN] using hf
  | succ n ih =>
      simpa [heightTestDirectionalDerivN] using ih.fderiv_apply (𝕜 := ℝ) v

private theorem heightTestDirectionalDerivN_bounded (v : HeightTestPlane)
    {f : HeightTestPlane → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (n : ℕ) :
    ∃ B, ∀ x, ‖heightTestDirectionalDerivN v n f x‖ ≤ B := by
  exact (heightTestDirectionalDerivN_contDiff v hf n).continuous
    |>.bounded_above_of_compact_support (heightTestDirectionalDerivN_hasCompactSupport v hc n)

private theorem heightTestDirectionalDerivN_bounded_up_to (v : HeightTestPlane)
    {f : HeightTestPlane → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∀ n, ∃ B, 0 ≤ B ∧ ∀ j ≤ n, ∀ x,
      ‖heightTestDirectionalDerivN v j f x‖ ≤ B := by
  intro n
  induction n with
  | zero =>
      obtain ⟨B, hB⟩ := heightTestDirectionalDerivN_bounded v hf hc 0
      refine ⟨max B 0, le_max_right _ _, ?_⟩
      intro j hj x
      have hj0 : j = 0 := by omega
      subst j
      exact (hB x).trans (le_max_left _ _)
  | succ n ih =>
      obtain ⟨B, hB0, hB⟩ := ih
      obtain ⟨B', hB'⟩ := heightTestDirectionalDerivN_bounded v hf hc (n + 1)
      refine ⟨max B (max B' 0), le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
      intro j hj x
      by_cases hle : j ≤ n
      · exact (hB j hle x).trans (le_max_left _ _)
      · have hjeq : j = n + 1 := by omega
        subst j
        exact (hB' x).trans <| le_trans (le_max_left _ _) (le_max_right _ _)

private theorem heightTestDirectionalForwardDiff_bound (v : HeightTestPlane)
    (h : ℝ) (hh : 0 ≤ h) {f : HeightTestPlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (B : ℝ) (hB : ∀ j ≤ n, ∀ x,
      ‖heightTestDirectionalDerivN v j f x‖ ≤ B) :
    ∀ x, ‖heightTestForwardDiffN h n (fun t : ℝ => f (x + t • v)) 0‖ ≤ B * h ^ n := by
  intro x
  apply heightTestForwardDiffN_bound h hh
    (hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))) B n
  intro j hj t
  change ‖iteratedDeriv j (fun s : ℝ => f (x + s • v)) t‖ ≤ B
  rw [heightTestDirectionalDerivN_iteratedDeriv v j hf x t]
  exact hB j hj (x + t • v)


private noncomputable def heightTestCoordinateVector (i : Fin 2) : HeightTestPlane :=
  EuclideanSpace.single i 1

private def heightTestLatticeStep (i : Fin 2) : ℤ × ℤ :=
  if i.val = 0 then (1, 0) else (0, 1)

private noncomputable def heightTestTranslate (k : ℕ+) (i : Fin 2) (u : HeightTestPlane) : HeightTestPlane :=
  u + (((k : ℕ) : ℝ)⁻¹) • heightTestCoordinateVector i

private theorem heightTestCell_translate_preimage (k : ℕ+) (i : Fin 2)
    (x : ℤ × ℤ) :
    heightTestTranslate k i ⁻¹' heightTestCell k (x + heightTestLatticeStep i) =
      heightTestCell k x := by
  ext u
  have hk : 0 < ((k : ℕ) : ℝ) := by exact_mod_cast k.property
  have hdiv : (((k : ℕ) : ℝ)⁻¹) = 1 / ((k : ℕ) : ℝ) := by rw [one_div]
  have hfst : ((x.1 : ℝ) + 1) / ((k : ℕ) : ℝ) =
      (x.1 : ℝ) / ((k : ℕ) : ℝ) + 1 / ((k : ℕ) : ℝ) := by
    field_simp [ne_of_gt hk]
  have hfst' : ((x.1 : ℝ) + 1 + 1) / ((k : ℕ) : ℝ) =
      ((x.1 : ℝ) + 1) / ((k : ℕ) : ℝ) + 1 / ((k : ℕ) : ℝ) := by
    field_simp [ne_of_gt hk]
  have hsnd : ((x.2 : ℝ) + 1) / ((k : ℕ) : ℝ) =
      (x.2 : ℝ) / ((k : ℕ) : ℝ) + 1 / ((k : ℕ) : ℝ) := by
    field_simp [ne_of_gt hk]
  have hsnd' : ((x.2 : ℝ) + 1 + 1) / ((k : ℕ) : ℝ) =
      ((x.2 : ℝ) + 1) / ((k : ℕ) : ℝ) + 1 / ((k : ℕ) : ℝ) := by
    field_simp [ne_of_gt hk]
  fin_cases i
  · rw [Set.mem_preimage, heightTestCell_eq_source, heightTestCell_eq_source]
    simp [Set.mem_ofPred_eq, heightTestTranslate, heightTestCoordinateVector,
      EuclideanSpace.single, heightTestLatticeStep]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      have h0' := h0
      rw [hfst, hdiv] at h0'
      have h1' := h1
      rw [hfst', hdiv] at h1'
      exact ⟨by linarith, by linarith, h2, h3⟩
    · rintro ⟨h0, h1, h2, h3⟩
      refine ⟨?_, ?_, h2, h3⟩
      · rw [hfst, hdiv]
        linarith
      · rw [hfst', hdiv]
        linarith
  · rw [Set.mem_preimage, heightTestCell_eq_source, heightTestCell_eq_source]
    simp [Set.mem_ofPred_eq, heightTestTranslate, heightTestCoordinateVector,
      EuclideanSpace.single, heightTestLatticeStep]
    intro h0 h1
    constructor
    · rintro ⟨h2, h3⟩
      have h2' := h2
      rw [hsnd, hdiv] at h2'
      have h3' := h3
      rw [hsnd', hdiv] at h3'
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h2, h3⟩
      refine ⟨?_, ?_⟩
      · rw [hsnd, hdiv]
        linarith
      · rw [hsnd', hdiv]
        linarith


private theorem heightTestWeight_shifted_integral (k : ℕ+) (i : Fin 2)
    (x : ℤ × ℤ) (F : HeightTestPlane → ℝ) :
    heightTestWeight k F (x + heightTestLatticeStep i) =
      ∫ u in heightTestCell k x, F (heightTestTranslate k i u) := by
  let δ : HeightTestPlane := (((k : ℕ) : ℝ)⁻¹) • heightTestCoordinateVector i
  let τ : HeightTestPlane → HeightTestPlane := fun u => u + δ
  let g : HeightTestPlane → ℝ := (heightTestCell k (x + heightTestLatticeStep i)).indicator F
  have hmp : MeasurePreserving τ volume volume := by
    dsimp [τ]
    exact measurePreserving_add_right volume δ
  have hem : MeasurableEmbedding τ := by
    dsimp [τ]
    exact (Homeomorph.addRight δ).measurableEmbedding
  have hchange := hmp.integral_comp hem g
  have hpre : τ ⁻¹' heightTestCell k (x + heightTestLatticeStep i) =
      heightTestCell k x := by
    change heightTestTranslate k i ⁻¹' _ = _
    exact heightTestCell_translate_preimage k i x
  have hleft : (∫ u, g (τ u)) = ∫ u in heightTestCell k x, F (τ u) := by
    calc
      (∫ u, g (τ u)) = ∫ u, (heightTestCell k x).indicator (fun u => F (τ u)) u := by
        congr 1
        funext u
        have hmem : τ u ∈ heightTestCell k (x + heightTestLatticeStep i) ↔
            u ∈ heightTestCell k x := by
          have h := congrArg (fun s : Set HeightTestPlane => u ∈ s) hpre
          simpa [Set.mem_preimage] using h
        by_cases hu : u ∈ heightTestCell k x <;> simp [g, Set.indicator, hmem, hu]
      _ = ∫ u in heightTestCell k x, F (τ u) :=
        integral_indicator (heightTestCell_measurable k x)
  calc
    heightTestWeight k F (x + heightTestLatticeStep i) = ∫ u, g u := by
      simp [heightTestWeight, g, integral_indicator
        (heightTestCell_measurable k (x + heightTestLatticeStep i))]
    _ = ∫ u, g (τ u) := hchange.symm
    _ = ∫ u in heightTestCell k x, F (heightTestTranslate k i u) := by
      rw [hleft]
      rfl


private def heightTestDirectionalForwardDiffN (v : HeightTestPlane) (h : ℝ) :
    ℕ → (HeightTestPlane → ℝ) → HeightTestPlane → ℝ
  | 0, f => f
  | n + 1, f => fun u => heightTestDirectionalForwardDiffN v h n f (u + h • v) -
      heightTestDirectionalForwardDiffN v h n f u

private theorem heightTestDirectionalForwardDiffN_contDiff (v : HeightTestPlane)
    (h : ℝ) {f : HeightTestPlane → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ n, ContDiff ℝ ∞ (heightTestDirectionalForwardDiffN v h n f) := by
  intro n
  induction n with
  | zero => simpa [heightTestDirectionalForwardDiffN] using hf
  | succ n ih =>
      simpa [heightTestDirectionalForwardDiffN] using
        (ih.comp (contDiff_id.add contDiff_const)).sub ih

private theorem heightTestDirectionalForwardDiffN_hasCompactSupport (v : HeightTestPlane)
    (h : ℝ) {f : HeightTestPlane → ℝ} (hf : HasCompactSupport f) :
    ∀ n, HasCompactSupport (heightTestDirectionalForwardDiffN v h n f) := by
  intro n
  induction n with
  | zero => simpa [heightTestDirectionalForwardDiffN] using hf
  | succ n ih =>
      have hshift := ih.comp_homeomorph (Homeomorph.addRight (h • v))
      change HasCompactSupport
        ((heightTestDirectionalForwardDiffN v h n f ∘ fun u => u + h • v) -
          heightTestDirectionalForwardDiffN v h n f)
      exact hshift.sub ih

private theorem heightTestForwardDiffN_shift_base (h : ℝ) (g : ℝ → ℝ) (n : ℕ)
    (a t : ℝ) :
    heightTestForwardDiffN h n g (a + t) =
      heightTestForwardDiffN h n (fun s => g (a + s)) t := by
  induction n generalizing a t with
  | zero => simp [heightTestForwardDiffN]
  | succ n ih =>
      simp only [heightTestForwardDiffN]
      rw [show (a + t) + h = a + (t + h) by ring, ih a (t + h), ih a t]

private theorem heightTestDirectionalForwardDiffN_eq_line (v : HeightTestPlane)
    (h : ℝ) {f : HeightTestPlane → ℝ} (n : ℕ) (x : HeightTestPlane) :
    heightTestDirectionalForwardDiffN v h n f x =
      heightTestForwardDiffN h n (fun t : ℝ => f (x + t • v)) 0 := by
  induction n generalizing x with
  | zero => simp [heightTestDirectionalForwardDiffN, heightTestForwardDiffN]
  | succ n ih =>
      change heightTestDirectionalForwardDiffN v h n f (x + h • v) -
          heightTestDirectionalForwardDiffN v h n f x = _
      rw [ih (x + h • v), ih x]
      let g : ℝ → ℝ := fun t => f (x + t • v)
      have hline : (fun t : ℝ => f (x + h • v + t • v)) = fun t => g (h + t) := by
        funext t
        dsimp [g]
        congr 1
        module
      rw [hline, ← heightTestForwardDiffN_shift_base h g n h 0]
      simp [g, heightTestForwardDiffN]

private theorem heightTestDirectionalForwardDiffN_bound (v : HeightTestPlane)
    (h : ℝ) (hh : 0 ≤ h) {f : HeightTestPlane → ℝ}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (B : ℝ)
    (hB : ∀ j ≤ n, ∀ x,
      ‖heightTestDirectionalDerivN v j f x‖ ≤ B) :
    ∀ x, ‖heightTestDirectionalForwardDiffN v h n f x‖ ≤ B * h ^ n := by
  intro x
  rw [heightTestDirectionalForwardDiffN_eq_line]
  exact heightTestDirectionalForwardDiff_bound v h hh hf n B hB x

private def heightTestLatticeForwardDiffN (i : Fin 2) :
    ℕ → ((ℤ × ℤ) → ℝ) → (ℤ × ℤ) → ℝ
  | 0, f => f
  | n + 1, f => fun x => heightTestLatticeForwardDiffN i n f
      (x + heightTestLatticeStep i) - heightTestLatticeForwardDiffN i n f x

private theorem heightTestDirectionalForwardDiffN_integrable (v : HeightTestPlane)
    (h : ℝ) {f : HeightTestPlane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (n : ℕ) :
    Integrable (heightTestDirectionalForwardDiffN v h n f) volume := by
  apply (heightTestDirectionalForwardDiffN_contDiff v h hf n).continuous.integrable_of_hasCompactSupport
  exact heightTestDirectionalForwardDiffN_hasCompactSupport v h hc n

private theorem heightTestLatticeForwardDiffN_weight_integral (k : ℕ+) (i : Fin 2)
    {F : HeightTestPlane → ℝ} (hFdiff : ContDiff ℝ ∞ F)
    (hFcompact : HasCompactSupport F) :
    ∀ n (x : ℤ × ℤ),
      heightTestLatticeForwardDiffN i n (heightTestWeight k F) x =
        ∫ u in heightTestCell k x,
          heightTestDirectionalForwardDiffN (heightTestCoordinateVector i)
            (((k : ℕ) : ℝ)⁻¹) n F u := by
  intro n
  induction n with
  | zero =>
      intro x
      rfl
  | succ n ih =>
      intro x
      change heightTestLatticeForwardDiffN i n (heightTestWeight k F)
            (x + heightTestLatticeStep i) -
          heightTestLatticeForwardDiffN i n (heightTestWeight k F) x = _
      rw [ih (x + heightTestLatticeStep i), ih x]
      let v : HeightTestPlane := heightTestCoordinateVector i
      let h : ℝ := (((k : ℕ) : ℝ)⁻¹)
      let D : HeightTestPlane → ℝ := heightTestDirectionalForwardDiffN v h n F
      have hshift := heightTestWeight_shifted_integral k i x D
      rw [heightTestWeight] at hshift
      have hDdiff : ContDiff ℝ ∞ D := by
        exact heightTestDirectionalForwardDiffN_contDiff v h hFdiff n
      have hDcompact : HasCompactSupport D :=
        heightTestDirectionalForwardDiffN_hasCompactSupport v h hFcompact n
      have hDint : Integrable D volume :=
        hDdiff.continuous.integrable_of_hasCompactSupport hDcompact
      have hDshiftcont : Continuous (fun u => D (heightTestTranslate k i u)) := by
        exact hDdiff.continuous.comp (continuous_id.add continuous_const)
      have hDshiftcompact : HasCompactSupport (fun u => D (heightTestTranslate k i u)) := by
        change HasCompactSupport (D ∘ heightTestTranslate k i)
        exact hDcompact.comp_homeomorph (Homeomorph.addRight (h • v))
      have hDshiftint : Integrable (fun u => D (heightTestTranslate k i u)) volume :=
        hDshiftcont.integrable_of_hasCompactSupport hDshiftcompact
      rw [hshift]
      rw [← integral_sub hDshiftint.integrableOn hDint.integrableOn]
      rfl


private theorem heightTestCell_integral_hasSum {f : HeightTestPlane → ℝ}
    (hf : Integrable f volume) (k : ℕ+) :
    HasSum (fun x : ℤ × ℤ => ∫ u in heightTestCell k x, f u) (∫ u, f u) := by
  have hfi : IntegrableOn f (⋃ x : ℤ × ℤ, heightTestCell k x) volume := by
    rw [heightTestCell_iUnion k]
    exact hf.integrableOn
  simpa [heightTestCell_iUnion k] using
    hasSum_integral_iUnion (fun x => heightTestCell_measurable k x)
      (heightTestCell_pairwiseDisjoint k) hfi

private theorem heightTestWeight_norm_summable (k : ℕ+)
    {F : HeightTestPlane → ℝ} (hF : Integrable F volume) :
    Summable (fun x : ℤ × ℤ => ‖heightTestWeight k F x‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
  · intro x
    simpa [heightTestWeight] using
      (norm_integral_le_integral_norm (μ := volume.restrict (heightTestCell k x)) F)
  · exact (heightTestCell_integral_hasSum hF.norm k).summable

private theorem heightTestWeight_norm_tsum_le (k : ℕ+)
    {F : HeightTestPlane → ℝ} (hF : Integrable F volume) :
    ∑' x : ℤ × ℤ, ‖heightTestWeight k F x‖ ≤ ∫ u, ‖F u‖ := by
  have hcell := heightTestCell_integral_hasSum hF.norm k
  have hweights := heightTestWeight_norm_summable k hF
  have hle : ∀ x : ℤ × ℤ,
      ‖heightTestWeight k F x‖ ≤ ∫ u in heightTestCell k x, ‖F u‖ := by
    intro x
    simpa [heightTestWeight] using
      (norm_integral_le_integral_norm (μ := volume.restrict (heightTestCell k x)) F)
  calc
    ∑' x : ℤ × ℤ, ‖heightTestWeight k F x‖ ≤
        ∑' x : ℤ × ℤ, ∫ u in heightTestCell k x, ‖F u‖ :=
      hweights.tsum_le_tsum hle hcell.summable
    _ = ∫ u, ‖F u‖ := hcell.tsum_eq

private theorem heightTestLatticeDiff_norm_summable (k : ℕ+) (i : Fin 2)
    {F : HeightTestPlane → ℝ} (hFdiff : ContDiff ℝ ∞ F)
    (hFcompact : HasCompactSupport F) (n : ℕ) :
    Summable (fun x : ℤ × ℤ =>
      ‖heightTestLatticeForwardDiffN i n (heightTestWeight k F) x‖) := by
  let v := heightTestCoordinateVector i
  let h := (((k : ℕ) : ℝ)⁻¹)
  let D := heightTestDirectionalForwardDiffN v h n F
  have hDdiff : ContDiff ℝ ∞ D := heightTestDirectionalForwardDiffN_contDiff v h hFdiff n
  have hDcompact : HasCompactSupport D := heightTestDirectionalForwardDiffN_hasCompactSupport v h hFcompact n
  have hDint : Integrable D volume := hDdiff.continuous.integrable_of_hasCompactSupport hDcompact
  have hcell := heightTestCell_integral_hasSum hDint.norm k
  refine Summable.of_nonneg_of_le
    (f := fun x : ℤ × ℤ => ∫ u in heightTestCell k x, ‖D u‖)
    (g := fun x : ℤ × ℤ =>
      ‖heightTestLatticeForwardDiffN i n (heightTestWeight k F) x‖)
    (fun _ => norm_nonneg _) ?_ hcell.summable
  intro x
  rw [heightTestLatticeForwardDiffN_weight_integral k i hFdiff hFcompact n x]
  exact norm_integral_le_integral_norm (μ := volume.restrict (heightTestCell k x)) D

private theorem heightTestLatticeDiff_norm_tsum_le (k : ℕ+) (i : Fin 2)
    {F : HeightTestPlane → ℝ} (hFdiff : ContDiff ℝ ∞ F)
    (hFcompact : HasCompactSupport F) (n : ℕ) :
    ∑' x : ℤ × ℤ,
      ‖heightTestLatticeForwardDiffN i n (heightTestWeight k F) x‖ ≤
        ∫ u, ‖heightTestDirectionalForwardDiffN (heightTestCoordinateVector i)
          (((k : ℕ) : ℝ)⁻¹) n F u‖ := by
  let v := heightTestCoordinateVector i
  let h := (((k : ℕ) : ℝ)⁻¹)
  let D := heightTestDirectionalForwardDiffN v h n F
  have hDdiff : ContDiff ℝ ∞ D := heightTestDirectionalForwardDiffN_contDiff v h hFdiff n
  have hDcompact : HasCompactSupport D := heightTestDirectionalForwardDiffN_hasCompactSupport v h hFcompact n
  have hDint : Integrable D volume := hDdiff.continuous.integrable_of_hasCompactSupport hDcompact
  have hcell := heightTestCell_integral_hasSum hDint.norm k
  have hweights := heightTestLatticeDiff_norm_summable k i hFdiff hFcompact n
  have hle : ∀ x : ℤ × ℤ,
      ‖heightTestLatticeForwardDiffN i n (heightTestWeight k F) x‖ ≤
        ∫ u in heightTestCell k x, ‖D u‖ := by
    intro x
    rw [heightTestLatticeForwardDiffN_weight_integral k i hFdiff hFcompact n x]
    simpa using
      (norm_integral_le_integral_norm (μ := volume.restrict (heightTestCell k x)) D)
  calc
    ∑' x : ℤ × ℤ, ‖heightTestLatticeForwardDiffN i n (heightTestWeight k F) x‖ ≤
        ∑' x : ℤ × ℤ, ∫ u in heightTestCell k x, ‖D u‖ :=
      hweights.tsum_le_tsum hle hcell.summable
    _ = ∫ u, ‖D u‖ := hcell.tsum_eq


private def heightTestLatticeAbsCoord (x : ℤ × ℤ) : ℝ :=
  |(x.1 : ℝ)| + |(x.2 : ℝ)|

private theorem heightTestCoordinate_norm_le (u : HeightTestPlane) (i : Fin 2) :
    ‖u.ofLp i‖ ≤ ‖u‖ := by
  have hsq : ‖u.ofLp i‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    fin_cases i <;> simp [Fin.sum_univ_two] <;> positivity
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem heightTestIntCoord_abs_le (k : ℕ+) (z : ℤ) (u : ℝ)
    (hlo : (z : ℝ) / ((k : ℕ) : ℝ) ≤ u)
    (hhi : u < ((z : ℝ) + 1) / ((k : ℕ) : ℝ)) :
    |(z : ℝ)| ≤ ((k : ℕ) : ℝ) * |u| + 1 := by
  have hk : 0 < ((k : ℕ) : ℝ) := by exact_mod_cast k.property
  have hlo' : (z : ℝ) ≤ u * ((k : ℕ) : ℝ) := (div_le_iff₀ hk).mp hlo
  have hhi' : u * ((k : ℕ) : ℝ) < (z : ℝ) + 1 := (lt_div_iff₀ hk).mp hhi
  apply abs_le.mpr
  constructor
  · have hu : -|u| ≤ u := neg_abs_le u
    have hmul : -(((k : ℕ) : ℝ) * |u|) ≤ u * ((k : ℕ) : ℝ) := by
      calc
        -(((k : ℕ) : ℝ) * |u|) = ((k : ℕ) : ℝ) * (-|u|) := by ring
        _ ≤ ((k : ℕ) : ℝ) * u := mul_le_mul_of_nonneg_left hu hk.le
        _ = u * ((k : ℕ) : ℝ) := by ring
    nlinarith
  · have hu : u ≤ |u| := le_abs_self u
    have hmul : u * ((k : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) * |u| := by
      calc
        u * ((k : ℕ) : ℝ) = ((k : ℕ) : ℝ) * u := by ring
        _ ≤ ((k : ℕ) : ℝ) * |u| := mul_le_mul_of_nonneg_left hu hk.le
    nlinarith

private theorem heightTestLatticeAbsCoord_le_cell (k : ℕ+) (x : ℤ × ℤ)
    {u : HeightTestPlane} (hu : u ∈ heightTestCell k x) :
    heightTestLatticeAbsCoord x ≤
      2 * ((k : ℕ) : ℝ) * (‖u‖ + 1) := by
  rw [heightTestCell_eq_source] at hu
  rcases hu with ⟨h00, h01, h10, h11⟩
  have hx0 := heightTestIntCoord_abs_le k x.1 (u.ofLp 0) h00 h01
  have hx1 := heightTestIntCoord_abs_le k x.2 (u.ofLp 1) h10 h11
  have hu0 := heightTestCoordinate_norm_le u 0
  have hu1 := heightTestCoordinate_norm_le u 1
  have hu0' : |u.ofLp 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using hu0
  have hu1' : |u.ofLp 1| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using hu1
  have hk1 : 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast k.property
  dsimp [heightTestLatticeAbsCoord]
  nlinarith [show 0 ≤ ((k : ℕ) : ℝ) by positivity, hk1]

private theorem heightTestWeight_moment_tsum_le
    {F : HeightTestPlane → ℝ} (hFdiff : ContDiff ℝ ∞ F)
    (hFcompact : HasCompactSupport F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ+,
      Summable (fun x : ℤ × ℤ =>
        heightTestLatticeAbsCoord x * ‖heightTestWeight k F x‖) ∧
      ∑' x : ℤ × ℤ, heightTestLatticeAbsCoord x * ‖heightTestWeight k F x‖ ≤
        C * ((k : ℕ) : ℝ) * ∫ u, ‖F u‖ := by
  have hFint : Integrable F volume := hFdiff.continuous.integrable_of_hasCompactSupport hFcompact
  have hK := hFcompact.isCompact
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hRbound : ∀ u ∈ tsupport F, ‖u‖ ≤ R := fun u hu =>
    (hR₀ u hu).trans (le_max_left _ _)
  let C : ℝ := 2 * (R + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro k
  let Ck : ℝ := 2 * ((k : ℕ) : ℝ) * (R + 1)
  have hcell := heightTestCell_integral_hasSum hFint.norm k
  have hterm : ∀ x : ℤ × ℤ,
      heightTestLatticeAbsCoord x * ‖heightTestWeight k F x‖ ≤
        Ck * ∫ u in heightTestCell k x, ‖F u‖ := by
    intro x
    have hW : ‖heightTestWeight k F x‖ ≤
        ∫ u in heightTestCell k x, ‖F u‖ := by
      simpa [heightTestWeight] using
        (norm_integral_le_integral_norm (μ := volume.restrict (heightTestCell k x)) F)
    have hmono :
        ∫ u in heightTestCell k x, heightTestLatticeAbsCoord x * ‖F u‖ ≤
          ∫ u in heightTestCell k x, Ck * ‖F u‖ := by
      apply setIntegral_mono_on
        (hFint.norm.const_mul (heightTestLatticeAbsCoord x)).integrableOn
        (hFint.norm.const_mul Ck).integrableOn (heightTestCell_measurable k x)
      intro u hu
      by_cases hFu : F u = 0
      · simp [hFu]
      · have huK : u ∈ tsupport F := by
          change u ∈ closure (Function.support F)
          exact subset_closure (by simpa [Function.mem_support] using hFu)
        have hnormu := hRbound u huK
        have hcoord := heightTestLatticeAbsCoord_le_cell k x hu
        dsimp [Ck]
        calc
          heightTestLatticeAbsCoord x * ‖F u‖ ≤
              (2 * ((k : ℕ) : ℝ) * (‖u‖ + 1)) * ‖F u‖ :=
            mul_le_mul_of_nonneg_right hcoord (norm_nonneg _)
          _ ≤ (2 * ((k : ℕ) : ℝ) * (R + 1)) * ‖F u‖ := by
            gcongr
    calc
      heightTestLatticeAbsCoord x * ‖heightTestWeight k F x‖ ≤
          heightTestLatticeAbsCoord x * ∫ u in heightTestCell k x, ‖F u‖ :=
        mul_le_mul_of_nonneg_left hW (by dsimp [heightTestLatticeAbsCoord]; positivity)
      _ = ∫ u in heightTestCell k x, heightTestLatticeAbsCoord x * ‖F u‖ := by
        rw [integral_const_mul]
      _ ≤ ∫ u in heightTestCell k x, Ck * ‖F u‖ := hmono
      _ = Ck * ∫ u in heightTestCell k x, ‖F u‖ := by rw [integral_const_mul]
  have hmajor : Summable (fun x : ℤ × ℤ => Ck * ∫ u in heightTestCell k x, ‖F u‖) :=
    hcell.summable.mul_left Ck
  have hsum : Summable (fun x : ℤ × ℤ =>
      heightTestLatticeAbsCoord x * ‖heightTestWeight k F x‖) :=
    Summable.of_nonneg_of_le (fun x => by dsimp [heightTestLatticeAbsCoord]; positivity) hterm hmajor
  refine ⟨hsum, ?_⟩
  calc
    ∑' x : ℤ × ℤ,
        heightTestLatticeAbsCoord x * ‖heightTestWeight k F x‖ ≤
      ∑' x : ℤ × ℤ, Ck * ∫ u in heightTestCell k x, ‖F u‖ :=
        hsum.tsum_le_tsum hterm hmajor
    _ = C * ((k : ℕ) : ℝ) * ∫ u, ‖F u‖ := by
      rw [tsum_mul_left, hcell.tsum_eq]
      dsimp [Ck, C]
      ring


private theorem heightTestForwardDiffN_zero_of_shift_values (h : ℝ) (n : ℕ)
    (f : ℝ → ℝ) :
    ∀ x, (∀ j ≤ n, f (x + (j : ℝ) * h) = 0) →
      heightTestForwardDiffN h n f x = 0 := by
  induction n with
  | zero =>
      intro x hx
      simpa [heightTestForwardDiffN] using hx 0 (by omega)
  | succ n ih =>
      intro x hx
      change heightTestForwardDiffN h n f (x + h) -
        heightTestForwardDiffN h n f x = 0
      have hleft : ∀ j ≤ n, f (x + h + (j : ℝ) * h) = 0 := by
        intro j hj
        have hval := hx (j + 1) (by omega)
        have heq : x + h + (j : ℝ) * h = x + ((j + 1 : ℕ) : ℝ) * h := by
          push_cast
          ring
        rw [heq]
        exact hval
      have hright : ∀ j ≤ n, f (x + (j : ℝ) * h) = 0 := by
        intro j hj
        exact hx j (by omega)
      rw [ih (x + h) hleft, ih x hright]
      norm_num

private theorem heightTestDirectionalForwardDiffN_zero_outside
    (v : HeightTestPlane) (hv : ‖v‖ ≤ 1) (h : ℝ) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    {F : HeightTestPlane → ℝ}
    (n : ℕ) (R : ℝ) (hR : ∀ u ∈ tsupport F, ‖u‖ ≤ R) :
    ∀ u, R + (n : ℝ) < ‖u‖ →
      heightTestDirectionalForwardDiffN v h n F u = 0 := by
  intro u hu
  rw [heightTestDirectionalForwardDiffN_eq_line]
  apply heightTestForwardDiffN_zero_of_shift_values h n
  intro j hj
  by_contra hFne
  let y := u + ((j : ℝ) * h) • v
  have hy_support : y ∈ tsupport F := by
    change y ∈ closure (Function.support F)
    exact subset_closure (by simpa [Function.mem_support, y] using hFne)
  have hy_bound := hR y hy_support
  have hj0 : 0 ≤ (j : ℝ) := by positivity
  have hjle : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
  have hstep : ‖((j : ℝ) * h) • v‖ ≤ (n : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hj0 hh0)]
    calc
      ((j : ℝ) * h) * ‖v‖ ≤ ((j : ℝ) * h) * 1 :=
        mul_le_mul_of_nonneg_left hv (mul_nonneg hj0 hh0)
      _ = (j : ℝ) * h := by ring
      _ ≤ (j : ℝ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hh1 hj0
      _ ≤ (n : ℝ) := hjle
  have htri : ‖u‖ ≤ ‖y‖ + ‖((j : ℝ) * h) • v‖ := by
    calc
      ‖u‖ = ‖(u + ((j : ℝ) * h) • v) - ((j : ℝ) * h) • v‖ := by congr 1; abel
      _ ≤ ‖u + ((j : ℝ) * h) • v‖ + ‖((j : ℝ) * h) • v‖ := norm_sub_le _ _
  dsimp [y] at hy_bound
  nlinarith

private theorem heightTestDirectionalForwardDiff_integral_le
    (v : HeightTestPlane) (hv : ‖v‖ ≤ 1) {F : HeightTestPlane → ℝ}
    (hFdiff : ContDiff ℝ ∞ F) (hFcompact : HasCompactSupport F) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ+,
      ∫ u, ‖heightTestDirectionalForwardDiffN v (((k : ℕ) : ℝ)⁻¹) n F u‖ ≤
        C * (((k : ℕ) : ℝ)⁻¹) ^ n := by
  obtain ⟨B, hB0, hB⟩ := heightTestDirectionalDerivN_bounded_up_to v hFdiff hFcompact n
  obtain ⟨R₀, hR₀⟩ := hFcompact.isCompact.isBounded.exists_norm_le
  let R : ℝ := max R₀ 0
  have hRbound : ∀ u ∈ tsupport F, ‖u‖ ≤ R := fun u hu =>
    (hR₀ u hu).trans (le_max_left _ _)
  let K : Set HeightTestPlane := Metric.closedBall 0 (R + (n : ℝ))
  have hK : IsCompact K := isCompact_closedBall 0 (R + (n : ℝ))
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hKfinite : volume K ≠ (⊤ : ENNReal) := hK.measure_lt_top.ne
  let C : ℝ := volume.real K * B
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro k
  let h : ℝ := (((k : ℕ) : ℝ)⁻¹)
  let D : HeightTestPlane → ℝ := heightTestDirectionalForwardDiffN v h n F
  have hDdiff : ContDiff ℝ ∞ D := heightTestDirectionalForwardDiffN_contDiff v h hFdiff n
  have hDcompact : HasCompactSupport D := heightTestDirectionalForwardDiffN_hasCompactSupport v h hFcompact n
  have hDint : Integrable D volume := hDdiff.continuous.integrable_of_hasCompactSupport hDcompact
  have hpoint : ∀ u, ‖D u‖ ≤ B * h ^ n := by
    intro u
    exact heightTestDirectionalForwardDiffN_bound v h (by positivity) hFdiff n B hB u
  have hh0 : 0 ≤ h := by positivity
  have hh1 : h ≤ 1 := by
    dsimp [h]
    have hk : 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast k.property
    exact (inv_le_one₀ (by positivity)).2 hk
  have hCint : IntegrableOn (fun _ : HeightTestPlane => B * h ^ n) K volume :=
    integrableOn_const hKfinite
  have hindicator : Integrable (K.indicator (fun _ : HeightTestPlane => B * h ^ n)) volume :=
    hCint.integrable_indicator hKm
  have hDzero : ∀ u, u ∉ K → D u = 0 := by
    intro u hu
    have hu' : R + (n : ℝ) < ‖u‖ := by
      simpa [K, Metric.mem_closedBall, dist_zero_right] using hu
    exact heightTestDirectionalForwardDiffN_zero_outside v hv h hh0 hh1
      n R hRbound u hu'
  have hle : ∀ u, ‖D u‖ ≤ K.indicator (fun _ : HeightTestPlane => B * h ^ n) u := by
    intro u
    by_cases hu : u ∈ K
    · simp [hu]
      exact hpoint u
    · have hDu : D u = 0 := hDzero u hu
      simp [hu, hDu]
  have hmono := integral_mono hDint.norm hindicator hle
  calc
    ∫ u, ‖D u‖ ≤ ∫ u, K.indicator (fun _ : HeightTestPlane => B * h ^ n) u := hmono
    _ = volume.real K * (B * h ^ n) := by
      rw [integral_indicator_const (B * h ^ n) hKm]
      simp [smul_eq_mul]
    _ = C * h ^ n := by dsimp [C]; ring

private noncomputable def heightTestFourierSeries
    (f : ℤ × ℤ → ℝ) (p : HeightTestPlane) : ℂ :=
  ∑' x : ℤ × ℤ, (f x : ℂ) * heightTestPhase p x

private theorem heightTestPhase_norm (p : HeightTestPlane) (x : ℤ × ℤ) :
    ‖heightTestPhase p x‖ = 1 := by
  rw [heightTestPhase, Complex.norm_exp]
  simp [heightTestAngle]

private theorem heightTestFourierSeries_summable {f : ℤ × ℤ → ℝ}
    (hf : Summable fun x => ‖f x‖) (p : HeightTestPlane) :
    Summable fun x => (f x : ℂ) * heightTestPhase p x := by
  apply Summable.of_norm
  simpa [Complex.norm_mul, heightTestPhase_norm] using hf

private theorem heightTestFourierSeries_norm_le {f : ℤ × ℤ → ℝ}
    (hf : Summable fun x => ‖f x‖) (p : HeightTestPlane) :
    ‖heightTestFourierSeries f p‖ ≤ ∑' x, ‖f x‖ := by
  calc
    ‖heightTestFourierSeries f p‖ ≤
        ∑' x, ‖(f x : ℂ) * heightTestPhase p x‖ :=
      norm_tsum_le_tsum_norm (heightTestFourierSeries_summable hf p).norm
    _ = ∑' x, ‖f x‖ := by
      congr 1
      funext x
      simp [heightTestPhase_norm]

private theorem heightTestAngle_sub_step (p : HeightTestPlane) (i : Fin 2)
    (x : ℤ × ℤ) :
    heightTestAngle p (x - heightTestLatticeStep i) =
      heightTestAngle p x - p i := by
  fin_cases i <;> simp [heightTestAngle, heightTestLatticeStep] <;> ring

private theorem heightTestPhase_sub_step (p : HeightTestPlane) (i : Fin 2)
    (x : ℤ × ℤ) :
    heightTestPhase p (x - heightTestLatticeStep i) =
      heightTestPhase p x * Complex.exp (-(Complex.I * (p i : ℂ))) := by
  change Complex.exp (Complex.I * (heightTestAngle p (x - heightTestLatticeStep i) : ℂ)) =
    Complex.exp (Complex.I * (heightTestAngle p x : ℂ)) *
      Complex.exp (-(Complex.I * (p i : ℂ)))
  rw [heightTestAngle_sub_step]
  have hcast : ((heightTestAngle p x - p i : ℝ) : ℂ) =
      (heightTestAngle p x : ℂ) - (p i : ℂ) := by norm_cast
  rw [hcast, mul_sub, Complex.exp_sub]
  simp [div_eq_mul_inv, Complex.exp_neg]

private theorem heightTestPhase_sub_one_norm_le (p : HeightTestPlane) (x : ℤ × ℤ) :
    ‖heightTestPhase p x - 1‖ ≤ ‖p‖ * heightTestLatticeAbsCoord x := by
  have hp0 : |p 0| ≤ ‖p‖ := by
    simpa [Real.norm_eq_abs] using heightTestCoordinate_norm_le p 0
  have hp1 : |p 1| ≤ ‖p‖ := by
    simpa [Real.norm_eq_abs] using heightTestCoordinate_norm_le p 1
  have hangle : |heightTestAngle p x| ≤ ‖p‖ * heightTestLatticeAbsCoord x := by
    unfold heightTestAngle heightTestLatticeAbsCoord
    calc
      |p 0 * (x.1 : ℝ) + p 1 * (x.2 : ℝ)| ≤
          |p 0 * (x.1 : ℝ)| + |p 1 * (x.2 : ℝ)| := abs_add_le _ _
      _ = |p 0| * |(x.1 : ℝ)| + |p 1| * |(x.2 : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ ‖p‖ * |(x.1 : ℝ)| + ‖p‖ * |(x.2 : ℝ)| := by
        gcongr
      _ = ‖p‖ * (|(x.1 : ℝ)| + |(x.2 : ℝ)|) := by ring
  have hexp := Complex.norm_exp_I_mul_ofReal_sub_one (heightTestAngle p x)
  have hnorm : ‖heightTestPhase p x - 1‖ =
      ‖(2 : ℝ) * Real.sin (heightTestAngle p x / 2)‖ := by
    simpa [heightTestPhase] using hexp
  calc
    ‖heightTestPhase p x - 1‖ =
        ‖(2 : ℝ) * Real.sin (heightTestAngle p x / 2)‖ := hnorm
    _ = |2 * Real.sin (heightTestAngle p x / 2)| := by rw [Real.norm_eq_abs]
    _ ≤ |heightTestAngle p x| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hs : |Real.sin (heightTestAngle p x / 2)| ≤
          |heightTestAngle p x / 2| := Real.abs_sin_le_abs
      have hhalf : |heightTestAngle p x / 2| = |heightTestAngle p x| / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hhalf] at hs
      nlinarith
    _ ≤ ‖p‖ * heightTestLatticeAbsCoord x := hangle

private theorem heightTestFourierSeries_shift (i : Fin 2) (p : HeightTestPlane)
    {f : ℤ × ℤ → ℝ} (hf : Summable fun x => ‖f x‖) :
    heightTestFourierSeries (fun x => f (x + heightTestLatticeStep i)) p =
      Complex.exp (-(Complex.I * (p i : ℂ))) * heightTestFourierSeries f p := by
  have hfshift : Summable fun x => ‖f (x + heightTestLatticeStep i)‖ := by
    exact (Equiv.addRight (heightTestLatticeStep i)).summable_iff.mpr hf
  have hseries := heightTestFourierSeries_summable hf p
  have hshiftseries := heightTestFourierSeries_summable hfshift p
  have hreindex :
      (∑' x : ℤ × ℤ, (f (x + heightTestLatticeStep i) : ℂ) * heightTestPhase p x) =
        ∑' x : ℤ × ℤ, (f x : ℂ) * heightTestPhase p (x - heightTestLatticeStep i) := by
    simpa [Equiv.coe_addRight, sub_add_cancel] using
      (Equiv.addRight (heightTestLatticeStep i)).tsum_eq
        (f := fun x : ℤ × ℤ => (f x : ℂ) * heightTestPhase p
          (x - heightTestLatticeStep i))
  calc
    heightTestFourierSeries (fun x => f (x + heightTestLatticeStep i)) p =
        ∑' x : ℤ × ℤ, (f (x + heightTestLatticeStep i) : ℂ) * heightTestPhase p x := rfl
    _ = ∑' x : ℤ × ℤ, (f x : ℂ) * heightTestPhase p (x - heightTestLatticeStep i) := hreindex
    _ = (∑' x : ℤ × ℤ, (f x : ℂ) * heightTestPhase p x) *
        Complex.exp (-(Complex.I * (p i : ℂ))) := by
      simp_rw [heightTestPhase_sub_step]
      simp_rw [← mul_assoc]
      rw [← hseries.tsum_mul_right]
    _ = Complex.exp (-(Complex.I * (p i : ℂ))) * heightTestFourierSeries f p := by
      simp [heightTestFourierSeries, mul_comm]

private theorem heightTestFourierSeries_diff_step (i : Fin 2) (p : HeightTestPlane)
    {f : ℤ × ℤ → ℝ} (hf : Summable fun x => ‖f x‖) :
    heightTestFourierSeries
      (fun x => f (x + heightTestLatticeStep i) - f x) p =
      (Complex.exp (-(Complex.I * (p i : ℂ))) - 1) * heightTestFourierSeries f p := by
  have hfshift : Summable fun x => ‖f (x + heightTestLatticeStep i)‖ := by
    exact (Equiv.addRight (heightTestLatticeStep i)).summable_iff.mpr hf
  have hshiftseries := heightTestFourierSeries_summable hfshift p
  have hseries := heightTestFourierSeries_summable hf p
  have hshiftEq :
      (∑' x : ℤ × ℤ, (f (x + heightTestLatticeStep i) : ℂ) * heightTestPhase p x) =
        Complex.exp (-(Complex.I * (p i : ℂ))) * heightTestFourierSeries f p := by
    simpa only [heightTestFourierSeries] using heightTestFourierSeries_shift i p hf
  calc
    heightTestFourierSeries
        (fun x => f (x + heightTestLatticeStep i) - f x) p =
        (∑' x : ℤ × ℤ, (f (x + heightTestLatticeStep i) : ℂ) * heightTestPhase p x) -
          (∑' x : ℤ × ℤ, (f x : ℂ) * heightTestPhase p x) := by
      unfold heightTestFourierSeries
      rw [← hshiftseries.tsum_sub hseries]
      congr 1
      funext x
      simp [sub_mul]
    _ = (Complex.exp (-(Complex.I * (p i : ℂ))) - 1) * heightTestFourierSeries f p := by
      rw [hshiftEq]
      change Complex.exp (-(Complex.I * (p i : ℂ))) * heightTestFourierSeries f p -
        heightTestFourierSeries f p = _
      ring

private theorem heightTestFourierSeries_latticeDiff (i : Fin 2) (p : HeightTestPlane)
    {f : ℤ × ℤ → ℝ} (hf : ∀ n, Summable fun x =>
      ‖heightTestLatticeForwardDiffN i n f x‖) :
    ∀ n, heightTestFourierSeries (heightTestLatticeForwardDiffN i n f) p =
      (Complex.exp (-(Complex.I * (p i : ℂ))) - 1) ^ n * heightTestFourierSeries f p := by
  intro n
  induction n with
  | zero => simp [heightTestLatticeForwardDiffN, heightTestFourierSeries]
  | succ n ih =>
      change heightTestFourierSeries
        (fun x => heightTestLatticeForwardDiffN i n f (x + heightTestLatticeStep i) -
          heightTestLatticeForwardDiffN i n f x) p = _
      rw [heightTestFourierSeries_diff_step i p (hf n), ih]
      ring

private theorem heightTestCoordinateVector_norm (i : Fin 2) :
    ‖heightTestCoordinateVector i‖ = 1 := by
  have hsq : ‖heightTestCoordinateVector i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    fin_cases i <;> simp [heightTestCoordinateVector]
  nlinarith [sq_nonneg (‖heightTestCoordinateVector i‖ - 1),
    norm_nonneg (heightTestCoordinateVector i)]

private theorem heightTestCoordinate_large (p : HeightTestPlane) :
    ∃ i : Fin 2, ‖p‖ / 2 ≤ |p i| := by
  have hsq : ‖p‖ ^ 2 = |p 0| ^ 2 + |p 1| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_two, sq_abs]
  have htri : ‖p‖ ≤ |p 0| + |p 1| := by
    nlinarith [sq_nonneg (|p 0| - |p 1|), norm_nonneg p,
      abs_nonneg (p 0), abs_nonneg (p 1)]
  by_cases hp : |p 0| ≤ |p 1|
  · refine ⟨1, ?_⟩
    nlinarith
  · refine ⟨0, ?_⟩
    have hp' : |p 1| < |p 0| := lt_of_not_ge hp
    nlinarith

private theorem heightTestExpFactor_lower (t : ℝ) (ht : |t| ≤ Real.pi) :
    (2 / Real.pi) * |t| ≤
      ‖Complex.exp (-(Complex.I * (t : ℂ))) - 1‖ := by
  have hneg : -(Complex.I * (t : ℂ)) = Complex.I * ((-t : ℝ) : ℂ) := by
    push_cast
    ring
  have hform : ‖Complex.exp (-(Complex.I * (t : ℂ))) - 1‖ =
      2 * |Real.sin (t / 2)| := by
    rw [hneg, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp [Real.sin_neg, abs_neg, neg_div]
  have habs : |Real.sin (t / 2)| = Real.sin (|t| / 2) := by
    have ht2 : |t / 2| ≤ Real.pi := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [ht, Real.pi_pos]
    have h := Real.abs_sin_eq_sin_abs_of_abs_le_pi ht2
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    exact h
  have hsin := Real.mul_le_sin (by positivity : 0 ≤ |t| / 2)
    (by nlinarith [ht, Real.pi_pos] : |t| / 2 ≤ Real.pi / 2)
  rw [hform, habs]
  nlinarith [Real.pi_pos]

/-- The zero-integral test has the Fourier decay stated in
`eq:height-test-fourier-bound`, the proof of Corollary 5.57 [`cor:height-covariance-limit`].  The square is
expressed coordinatewise in the Euclidean model of `[-π,π]²`. -/
theorem heightTest_fourier_bound
    (F : HeightTestPlane → ℝ) (hFdiff : ContDiff ℝ ∞ F)
    (hFcompact : HasCompactSupport F) (hFzero : ∫ u, F u = 0) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ+, ∀ p : HeightTestPlane,
      (∀ i : Fin 2, |p i| ≤ Real.pi) →
      ‖heightTestFourier k F p‖ ≤ C * min
        (((k : ℕ) : ℝ) * ‖p‖)
        ((1 + ((k : ℕ) : ℝ) * ‖p‖) ^ (-(M : ℝ))) := by
  let L : ℝ := ∫ u, ‖F u‖
  have hL0 : 0 ≤ L := by
    dsimp [L]
    exact integral_nonneg (fun _ => by positivity)
  have hFint : Integrable F volume :=
    hFdiff.continuous.integrable_of_hasCompactSupport hFcompact
  obtain ⟨Cmoment, hCmoment0, hMomentAll⟩ :=
    heightTestWeight_moment_tsum_le hFdiff hFcompact
  obtain ⟨Cdiff0, hCdiff00, hCdiffAll0⟩ :=
    heightTestDirectionalForwardDiff_integral_le
      (heightTestCoordinateVector 0) (by rw [heightTestCoordinateVector_norm])
      hFdiff hFcompact M
  obtain ⟨Cdiff1, hCdiff10, hCdiffAll1⟩ :=
    heightTestDirectionalForwardDiff_integral_le
      (heightTestCoordinateVector 1) (by rw [heightTestCoordinateVector_norm])
      hFdiff hFcompact M
  let Cdiff : ℝ := max Cdiff0 Cdiff1
  have hCdiff0 : 0 ≤ Cdiff := by dsimp [Cdiff]; positivity
  have hCdiffAll : ∀ k : ℕ+, ∀ i : Fin 2,
      ∫ u, ‖heightTestDirectionalForwardDiffN (heightTestCoordinateVector i)
        (((k : ℕ) : ℝ)⁻¹) M F u‖ ≤ Cdiff * (((k : ℕ) : ℝ)⁻¹) ^ M := by
    intro k i
    fin_cases i
    · simpa [Cdiff] using (hCdiffAll0 k).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · simpa [Cdiff] using (hCdiffAll1 k).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  let Csmall : ℝ := Cmoment * L
  let CtailSmall : ℝ := (2 : ℝ) ^ M * L
  let CtailLarge : ℝ := (2 : ℝ) ^ M * Cdiff * Real.pi ^ M
  let Ctail : ℝ := max CtailSmall CtailLarge
  let C : ℝ := max 1 (max Csmall Ctail)
  have hCsmall0 : 0 ≤ Csmall := by dsimp [Csmall]; positivity
  have hCtailSmall0 : 0 ≤ CtailSmall := by dsimp [CtailSmall]; positivity
  have hCtailLarge0 : 0 ≤ CtailLarge := by dsimp [CtailLarge]; positivity
  have hCtail0 : 0 ≤ Ctail := by dsimp [Ctail]; positivity
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hCsmall_le : Csmall ≤ C := by
    dsimp [C]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hCtail_le : Ctail ≤ C := by
    dsimp [C]
    exact (le_max_right Csmall Ctail).trans (le_max_right 1 (max Csmall Ctail))
  refine ⟨C, hCpos, ?_⟩
  intro k p hp
  let kR : ℝ := ((k : ℕ) : ℝ)
  let r : ℝ := kR * ‖p‖
  have hk1 : 1 ≤ kR := by dsimp [kR]; exact_mod_cast k.property
  have hkpos : 0 < kR := lt_of_lt_of_le zero_lt_one hk1
  have hL1 := heightTestWeight_norm_tsum_le k hFint
  have hL1' : ∑' x : ℤ × ℤ, ‖heightTestWeight k F x‖ ≤ L := by
    simpa [L] using hL1
  have ⟨hmomentSummable, hmomentBound⟩ := hMomentAll k
  have hweights := heightTestWeight_norm_summable k hFint
  have hweightReal : Summable fun x : ℤ × ℤ => heightTestWeight k F x :=
    Summable.of_norm hweights
  have hweightComplex : Summable fun x : ℤ × ℤ =>
      (heightTestWeight k F x : ℂ) := by
    simpa using hweightReal
  have hsumReal : ∑' x : ℤ × ℤ, heightTestWeight k F x = 0 := by
    calc
      ∑' x : ℤ × ℤ, heightTestWeight k F x = ∫ u, F u := by
        simpa [heightTestWeight] using (heightTestCell_integral_hasSum hFint k).tsum_eq
      _ = 0 := hFzero
  have hsumComplex : ∑' x : ℤ × ℤ, (heightTestWeight k F x : ℂ) = 0 := by
    rw [← Complex.ofReal_tsum, hsumReal]
    norm_num
  have hseries : Summable fun x : ℤ × ℤ =>
      (heightTestWeight k F x : ℂ) * heightTestPhase p x :=
    heightTestFourierSeries_summable hweights p
  have hWrewrite : heightTestFourier k F p =
      ∑' x : ℤ × ℤ,
        (heightTestWeight k F x : ℂ) * (heightTestPhase p x - 1) := by
    unfold heightTestFourier
    calc
      ∑' x : ℤ × ℤ, (heightTestWeight k F x : ℂ) * heightTestPhase p x =
          (∑' x : ℤ × ℤ,
            (heightTestWeight k F x : ℂ) * heightTestPhase p x) -
            ∑' x : ℤ × ℤ, (heightTestWeight k F x : ℂ) := by
        rw [hsumComplex]
        simp
      _ = ∑' x : ℤ × ℤ,
          ((heightTestWeight k F x : ℂ) * heightTestPhase p x -
            (heightTestWeight k F x : ℂ)) := (hseries.tsum_sub hweightComplex).symm
      _ = ∑' x : ℤ × ℤ,
          (heightTestWeight k F x : ℂ) * (heightTestPhase p x - 1) := by
        congr 1
        funext x
        ring
  have hmajor : Summable (fun x : ℤ × ℤ =>
      ‖p‖ * (heightTestLatticeAbsCoord x * ‖heightTestWeight k F x‖)) :=
    hmomentSummable.mul_left ‖p‖
  have hterm : ∀ x : ℤ × ℤ,
      ‖(heightTestWeight k F x : ℂ) * (heightTestPhase p x - 1)‖ ≤
        ‖p‖ * (heightTestLatticeAbsCoord x * ‖heightTestWeight k F x‖) := by
    intro x
    calc
      ‖(heightTestWeight k F x : ℂ) * (heightTestPhase p x - 1)‖ =
          ‖heightTestWeight k F x‖ * ‖heightTestPhase p x - 1‖ := by simp
      _ ≤ ‖heightTestWeight k F x‖ *
          (‖p‖ * heightTestLatticeAbsCoord x) :=
        mul_le_mul_of_nonneg_left (heightTestPhase_sub_one_norm_le p x)
          (norm_nonneg _)
      _ = ‖p‖ * (heightTestLatticeAbsCoord x * ‖heightTestWeight k F x‖) := by ring
  have htermSummable : Summable (fun x : ℤ × ℤ =>
      ‖(heightTestWeight k F x : ℂ) * (heightTestPhase p x - 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hmajor
  have hlow : ‖heightTestFourier k F p‖ ≤ Csmall * r := by
    rw [hWrewrite]
    calc
      ‖∑' x : ℤ × ℤ,
          (heightTestWeight k F x : ℂ) * (heightTestPhase p x - 1)‖ ≤
          ∑' x : ℤ × ℤ,
            ‖(heightTestWeight k F x : ℂ) * (heightTestPhase p x - 1)‖ :=
        norm_tsum_le_tsum_norm htermSummable
      _ ≤ ∑' x : ℤ × ℤ,
          ‖p‖ * (heightTestLatticeAbsCoord x * ‖heightTestWeight k F x‖) :=
        htermSummable.tsum_le_tsum hterm hmajor
      _ = ‖p‖ * ∑' x : ℤ × ℤ,
          heightTestLatticeAbsCoord x * ‖heightTestWeight k F x‖ := by rw [tsum_mul_left]
      _ ≤ ‖p‖ * (Cmoment * kR * L) := by
        apply mul_le_mul_of_nonneg_left hmomentBound (norm_nonneg _)
      _ = Csmall * r := by dsimp [Csmall, r, kR]; ring
  have htrivial : ‖heightTestFourier k F p‖ ≤ L := by
    calc
      ‖heightTestFourier k F p‖ =
          ‖heightTestFourierSeries (heightTestWeight k F) p‖ := rfl
      _ ≤ ∑' x : ℤ × ℤ, ‖heightTestWeight k F x‖ :=
        heightTestFourierSeries_norm_le hweights p
      _ ≤ L := hL1'
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hfirst : ‖heightTestFourier k F p‖ ≤ C * r :=
    hlow.trans (mul_le_mul_of_nonneg_right hCsmall_le hr0)
  have hsecondBase : ‖heightTestFourier k F p‖ ≤
      Ctail * ((1 + r) ^ (-(M : ℝ))) := by
    by_cases hr : 1 ≤ r
    · obtain ⟨i, hi⟩ := heightTestCoordinate_large p
      have hpi : |p i| ≤ Real.pi := hp i
      let q : ℝ := ‖Complex.exp (-(Complex.I * (p i : ℂ))) - 1‖
      have hqLow : ‖p‖ / Real.pi ≤ q := by
        calc
          ‖p‖ / Real.pi = (2 / Real.pi) * (‖p‖ / 2) := by
            field_simp [ne_of_gt Real.pi_pos]
          _ ≤ (2 / Real.pi) * |p i| := by
            exact mul_le_mul_of_nonneg_left hi (by positivity)
          _ ≤ q := by
            exact heightTestExpFactor_lower (p i) hpi
      have hq0 : 0 ≤ q := by dsimp [q]; positivity
      have hqk : r / Real.pi ≤ q * kR := by
        dsimp [r]
        calc
          kR * ‖p‖ / Real.pi = kR * (‖p‖ / Real.pi) := by ring
          _ ≤ kR * q := mul_le_mul_of_nonneg_left hqLow (le_of_lt hkpos)
          _ = q * kR := by ring
      let factor : ℂ := Complex.exp (-(Complex.I * (p i : ℂ))) - 1
      have hDintegral := hCdiffAll k i
      have hDsum :
          ∑' x : ℤ × ℤ,
            ‖heightTestLatticeForwardDiffN i M (heightTestWeight k F) x‖ ≤
            Cdiff * (((k : ℕ) : ℝ)⁻¹) ^ M :=
        (heightTestLatticeDiff_norm_tsum_le k i hFdiff hFcompact M).trans hDintegral
      have hDterms : Summable (fun x : ℤ × ℤ =>
          ‖heightTestLatticeForwardDiffN i M (heightTestWeight k F) x‖) :=
        heightTestLatticeDiff_norm_summable k i hFdiff hFcompact M
      have hDformula := heightTestFourierSeries_latticeDiff i p
        (fun n => heightTestLatticeDiff_norm_summable k i hFdiff hFcompact n) M
      have hDnorm : q ^ M * ‖heightTestFourier k F p‖ ≤
          Cdiff * (((k : ℕ) : ℝ)⁻¹) ^ M := by
        have heq :
            q ^ M * ‖heightTestFourier k F p‖ =
              ‖heightTestFourierSeries
                (heightTestLatticeForwardDiffN i M (heightTestWeight k F)) p‖ := by
          have hqfactor : q = ‖factor‖ := rfl
          have hWseries : heightTestFourier k F p =
              heightTestFourierSeries (heightTestWeight k F) p := rfl
          calc
            q ^ M * ‖heightTestFourier k F p‖ =
                ‖factor ^ M‖ * ‖heightTestFourierSeries (heightTestWeight k F) p‖ := by
              rw [hqfactor, hWseries, ← norm_pow]
            _ = ‖factor ^ M * heightTestFourierSeries (heightTestWeight k F) p‖ := by
              rw [← norm_mul]
            _ = _ := by rw [← hDformula]
        calc
          q ^ M * ‖heightTestFourier k F p‖ =
              ‖heightTestFourierSeries
                (heightTestLatticeForwardDiffN i M (heightTestWeight k F)) p‖ := heq
          _ ≤ ∑' x : ℤ × ℤ,
              ‖heightTestLatticeForwardDiffN i M (heightTestWeight k F) x‖ :=
            heightTestFourierSeries_norm_le hDterms p
          _ ≤ Cdiff * (((k : ℕ) : ℝ)⁻¹) ^ M := hDsum
      have hkpowInv : (((k : ℕ) : ℝ)⁻¹) ^ M * kR ^ M = 1 := by
        dsimp [kR]
        rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
      have hprod : (q * kR) ^ M * ‖heightTestFourier k F p‖ ≤ Cdiff := by
        calc
          (q * kR) ^ M * ‖heightTestFourier k F p‖ =
              (q ^ M * ‖heightTestFourier k F p‖) * kR ^ M := by
            rw [mul_pow]
            ring
          _ ≤ (Cdiff * (((k : ℕ) : ℝ)⁻¹) ^ M) * kR ^ M :=
            mul_le_mul_of_nonneg_right hDnorm (by positivity)
          _ = Cdiff := by
            rw [mul_assoc, hkpowInv, mul_one]
      have hrpi : 0 < r / Real.pi := div_pos (by linarith) Real.pi_pos
      have hpow : (r / Real.pi) ^ M * ‖heightTestFourier k F p‖ ≤ Cdiff := by
        calc
          (r / Real.pi) ^ M * ‖heightTestFourier k F p‖ ≤
              (q * kR) ^ M * ‖heightTestFourier k F p‖ := by
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (le_of_lt hrpi) hqk M) (norm_nonneg _)
          _ ≤ Cdiff := hprod
      have hdivLow : ‖heightTestFourier k F p‖ ≤
          Cdiff / ((r / Real.pi) ^ M) := by
        apply (le_div_iff₀ (pow_pos hrpi M)).2
        nlinarith [hpow]
      have hpowCompare : (1 + r) ^ M ≤
          (Real.pi ^ M * (2 : ℝ) ^ M) * (r / Real.pi) ^ M := by
        have hlin : 1 + r ≤ 2 * r := by linarith
        have hpowlin := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + r) hlin M
        have heq : (2 * r) ^ M =
            (Real.pi ^ M * (2 : ℝ) ^ M) * (r / Real.pi) ^ M := by
          rw [div_pow, ← mul_pow]
          field_simp [Real.pi_ne_zero]
          ring
        rw [← heq]
        exact hpowlin
      have hcross : Cdiff * (1 + r) ^ M ≤
          CtailLarge * (r / Real.pi) ^ M := by
        calc
          Cdiff * (1 + r) ^ M ≤
              Cdiff * ((Real.pi ^ M * (2 : ℝ) ^ M) * (r / Real.pi) ^ M) :=
            mul_le_mul_of_nonneg_left hpowCompare hCdiff0
          _ = CtailLarge * (r / Real.pi) ^ M := by dsimp [CtailLarge]; ring
      have hcompareDiv : Cdiff / ((r / Real.pi) ^ M) ≤
          CtailLarge / ((1 + r) ^ M) := by
        apply (div_le_div_iff₀ (pow_pos hrpi M) (pow_pos (by positivity) M)).2
        nlinarith [hcross]
      have hpowNeg : (1 + r) ^ (-(M : ℝ)) = ((1 + r) ^ M)⁻¹ := by
        rw [Real.rpow_neg (by positivity) (M : ℝ), Real.rpow_natCast]
      have htail : ‖heightTestFourier k F p‖ ≤
          CtailLarge * ((1 + r) ^ (-(M : ℝ))) := by
        calc
          ‖heightTestFourier k F p‖ ≤ Cdiff / ((r / Real.pi) ^ M) := hdivLow
          _ ≤ CtailLarge / ((1 + r) ^ M) := hcompareDiv
          _ = CtailLarge * ((1 + r) ^ (-(M : ℝ))) := by
            rw [hpowNeg]
            ring
      exact htail.trans (mul_le_mul_of_nonneg_right
        (le_max_right CtailSmall CtailLarge) (by positivity))
    · have hrle : r ≤ 1 := le_of_not_ge hr
      have hpowCompare : (1 + r) ^ M ≤ (2 : ℝ) ^ M :=
        pow_le_pow_left₀ (by positivity) (by linarith) M
      have hcross : L * (1 + r) ^ M ≤ CtailSmall := by
        calc
          L * (1 + r) ^ M ≤ L * (2 : ℝ) ^ M :=
            mul_le_mul_of_nonneg_left hpowCompare hL0
          _ = CtailSmall := by dsimp [CtailSmall]; ring
      have hpowNeg : (1 + r) ^ (-(M : ℝ)) = ((1 + r) ^ M)⁻¹ := by
        rw [Real.rpow_neg (by positivity) (M : ℝ), Real.rpow_natCast]
      have htail : ‖heightTestFourier k F p‖ ≤
          CtailSmall * ((1 + r) ^ (-(M : ℝ))) := by
        have htailDiv : ‖heightTestFourier k F p‖ ≤
            CtailSmall / ((1 + r) ^ M) := by
          apply (le_div_iff₀ (pow_pos (by positivity) M)).2
          calc
            ‖heightTestFourier k F p‖ * (1 + r) ^ M ≤
                L * (1 + r) ^ M := mul_le_mul_of_nonneg_right htrivial (by positivity)
            _ ≤ CtailSmall := hcross
        rw [hpowNeg, ← div_eq_mul_inv]
        exact htailDiv
      exact htail.trans (mul_le_mul_of_nonneg_right
        (le_max_left CtailSmall CtailLarge) (by positivity))
  have hsecond : ‖heightTestFourier k F p‖ ≤
      C * ((1 + r) ^ (-(M : ℝ))) :=
    hsecondBase.trans (mul_le_mul_of_nonneg_right hCtail_le
      (Real.rpow_nonneg (by positivity) _))
  change ‖heightTestFourier k F p‖ ≤
    C * min r ((1 + r) ^ (-(M : ℝ)))
  by_cases hmin : r ≤ (1 + r) ^ (-(M : ℝ))
  · rw [min_eq_left hmin]
    exact hfirst
  · have hmin' : (1 + r) ^ (-(M : ℝ)) ≤ r := le_of_not_ge hmin
    rw [min_eq_right hmin']
    exact hsecond

end TiltedIsing.Impl.Height

end
