-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowDefs
import Mathlib.Tactic

/-! # Causal normalization on a moving parameter family

§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]. The finite-prefix recursion
transports joint continuity of the unrescaled readouts to the causal
normalization and beta. The scalar bound keeps the denominator
uniformly away from zero on the parameter set.
-/

public section
namespace TiltedIsing.Impl.RG

/-- Joint continuity of the moving scalar jet in the parameter and
the previously determined coordinates gives continuity at each
finite causal prefix. -/
theorem criticalMovingNormalization_continuousOn_of_scalarJet
    {X : Type*} [TopologicalSpace X] (U : Set X)
    (J : X → ReferenceNormalizationJet) (R : ∀ x, ReferenceNormalizationRecursion (J x))
    (B : ℝ) (hB : ∀ x ∈ U, ∀ j, |(R x).z j| ≤ B)
    (hscalar : ∀ j, ContinuousOn
      (fun yz : X × (Fin (j + 1) → ℝ) =>
        (J yz.1).scalarJet j (fun i => (J yz.1).lambda i.1) yz.2)
      (U ×ˢ {z | ∀ i, |z i| ≤ B})) :
    (∀ j, ContinuousOn (fun x => (R x).z j) U) ∧
      ∀ j, ContinuousOn (fun x => (R x).Z j) U := by
  have hz (j : ℕ) : ContinuousOn (fun x => (R x).z j) U := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero =>
        simpa only [funext fun x => (R x).z_zero] using
          (continuousOn_const : ContinuousOn (fun _ : X => (0 : ℝ)) U)
      | succ j =>
        have hp : ContinuousOn (fun x (i : Fin (j + 1)) => (R x).z i.1) U :=
          continuousOn_pi.mpr (fun i => ih i.val i.isLt)
        have hcomp := (hscalar j).comp (continuousOn_id.prodMk hp)
          (fun x hx => show x ∈ U ∧ ∀ i : Fin (j + 1), |(R x).z i.val| ≤ B from
            ⟨hx, fun i => hB x hx i.val⟩)
        exact hcomp.congr fun x _ => ((R x).step j).1
  refine ⟨hz, fun j => ?_⟩
  induction j with
  | zero =>
    simpa only [funext fun x => (R x).Z_zero] using
      (continuousOn_const : ContinuousOn (fun _ : X => (1 : ℝ)) U)
  | succ j ih =>
    exact (ih.mul (continuousOn_const.add (hz (j + 1)))).congr
      (fun x _ => ((R x).step j).2)

/-- At a parameter point, the normalized quartic increment has the
displayed uniform bound in terms of the unrescaled increment and
the causal scalar bound. -/
theorem criticalMovingNormalizedBeta_abs_le
    (J : ReferenceNormalizationJet) (R : ReferenceNormalizationRecursion J)
    (b₄ : ∀ j : ℕ, (Fin (j + 1) → ℝ) → (Fin (j + 1) → ℝ) → ℝ)
    (j : ℕ) (B : ℝ) (hB : 0 ≤ B) (hB₁ : B < 1)
    (hz : |R.z (j + 1)| ≤ B)
    (hden : 1 + J.scalarJet j (fun i => J.lambda i.1) (fun i => R.z i.1) ≠ 0) :
    |normalizedReferenceBeta J R b₄ j hden| ≤
      (|b₄ j (fun i => J.lambda i.1) (fun i => R.z i.1)| +
        |J.lambda j| * (2 * B + B ^ 2)) / (1 - B) ^ 2 := by
  unfold normalizedReferenceBeta referenceBetaAtHistories
  rw [← (R.step j).1]
  let z := R.z (j + 1)
  let l := J.lambda j
  let b := b₄ j (fun i => J.lambda i.1) (fun i => R.z i.1)
  change |(l + b) / (1 + z)^2 - l| ≤ (|b| + |l| * (2*B + B^2)) / (1-B)^2
  have hpos : 0 < 1 + z := by
    have hz' : -B ≤ z := (abs_le.mp hz).1
    linarith
  have heq : (l + b) / (1 + z)^2 - l = (b + l * (-2*z - z^2)) / (1 + z)^2 := by
    field_simp [hpos.ne']
    <;> ring
  have hzn : |z| ≤ B := hz
  have hpoly : |(-2 * z - z ^ 2)| ≤ 2*B + B^2 := by
    calc
      _ ≤ |(-2 : ℝ) * z| + |z ^ 2| := abs_sub _ _
      _ = 2 * |z| + |z|^2 := by rw [abs_mul, abs_pow]; norm_num
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hzn (by norm_num))
        (pow_le_pow_left₀ (abs_nonneg _) hzn 2)
  rw [heq, abs_div, abs_of_nonneg (sq_nonneg (1 + z))]
  have hnum : |b + l * (-2*z-z^2)| ≤ |b| + |l| * (2*B+B^2) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hpoly (abs_nonneg l)) _
  have hbz : 1 - B ≤ 1 + z := by linarith [(abs_le.mp hzn).1]
  exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < (1 - B)^2)
      (pow_le_pow_left₀ (by linarith) hbz 2))

/-- Joint continuity of the unrescaled quartic readout passes to
the normalized reference beta on the common scalar box. -/
theorem criticalMovingNormalizedBeta_continuousOn_of_readouts
    {X : Type*} [TopologicalSpace X] (U : Set X)
    (J : X → ReferenceNormalizationJet) (R : ∀ x, ReferenceNormalizationRecursion (J x))
    (b₄ : X → ∀ j : ℕ, (Fin (j + 1) → ℝ) → (Fin (j + 1) → ℝ) → ℝ)
    (B : ℝ) (hB₁ : B < 1) (hB : ∀ x ∈ U, ∀ j, |(R x).z j| ≤ B)
    (hlambda : ∀ j, ContinuousOn (fun x => (J x).lambda j) U)
    (hscalar : ∀ j, ContinuousOn
      (fun yz : X × (Fin (j + 1) → ℝ) =>
        (J yz.1).scalarJet j (fun i => (J yz.1).lambda i.1) yz.2)
      (U ×ˢ {z | ∀ i, |z i| ≤ B}))
    (hquartic : ∀ j, ContinuousOn
      (fun yz : X × (Fin (j + 1) → ℝ) => b₄ yz.1 j (fun i => (J yz.1).lambda i.1) yz.2)
      (U ×ˢ {z | ∀ i, |z i| ≤ B})) (j : ℕ) :
    ContinuousOn (fun x =>
      ((J x).lambda j + b₄ x j (fun i => (J x).lambda i.1) (fun i => (R x).z i.1)) /
        (1 + (R x).z (j + 1)) ^ 2 - (J x).lambda j) U := by
  have hz := (criticalMovingNormalization_continuousOn_of_scalarJet U J R B hB hscalar).1
  have hp : ContinuousOn (fun x (i : Fin (j + 1)) => (R x).z i.1) U :=
    continuousOn_pi.mpr (fun i => hz i.val)
  have hb := (hquartic j).comp (continuousOn_id.prodMk hp)
    (fun x hx => show x ∈ U ∧ ∀ i : Fin (j + 1), |(R x).z i.val| ≤ B from
      ⟨hx, fun i => hB x hx i.val⟩)
  have hden (x : X) (hx : x ∈ U) : (1 + (R x).z (j + 1)) ^ 2 ≠ 0 := by
    have hpos : 0 < 1 + (R x).z (j + 1) := by linarith [(abs_le.mp (hB x hx (j+1))).1]
    exact pow_ne_zero _ hpos.ne'
  exact (((hlambda j).add hb).div ((continuousOn_const.add (hz (j+1))).pow 2) hden).sub (hlambda j)

/-- The determinant scaling of the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`] transfers a quadratic
constant-history estimate to all moving charts with a common positive
lower bound on their determinants. -/
theorem criticalMovingReferenceBeta_uniform_of_determinant_scaling
    {Y : Type*} (U : Set Y) (Δ : Y → ℝ) (Δmin ε C : ℝ)
    (hmin : 0 < Δmin) (hC : 0 ≤ C)
    (hΔ : ∀ y ∈ U, Δmin ≤ Δ y)
    (B : Y → ℝ → ℕ → ℝ) (B₀ : ℝ → ℕ → ℝ) (decay : ℕ → ℝ)
    (hdecay : ∀ j, 0 ≤ decay j)
    (hscale : ∀ y ∈ U, ∀ t j, B y t j = Δ y * B₀ (t / Δ y) j)
    (hbase : ∀ t, |t| ≤ ε → ∀ j, |B₀ t j| ≤ C * |t|^2 * decay j) :
    ∀ y ∈ U, ∀ t, |t| ≤ ε * Δmin → ∀ j,
      |B y t j| ≤ (C / Δmin) * |t|^2 * decay j := by
  intro y hy t ht j
  have hpos : 0 < Δ y := hmin.trans_le (hΔ y hy)
  have hε : 0 ≤ ε := nonneg_of_mul_nonneg_left ((abs_nonneg t).trans ht) hmin
  have ht' : |t / Δ y| ≤ ε := by
    rw [abs_div, abs_of_pos hpos]
    exact (div_le_iff₀ hpos).2 (ht.trans (mul_le_mul_of_nonneg_left (hΔ y hy) hε))
  rw [hscale y hy, abs_mul, abs_of_pos hpos]
  calc
    _ ≤ Δ y * (C * |t / Δ y|^2 * decay j) :=
      mul_le_mul_of_nonneg_left (hbase _ ht' j) hpos.le
    _ = (C / Δ y) * |t|^2 * decay j := by
      rw [abs_div, abs_of_pos hpos]
      field_simp [hpos.ne']
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC hmin (hΔ y hy))
        (sq_nonneg _)) (hdecay j)

end TiltedIsing.Impl.RG
