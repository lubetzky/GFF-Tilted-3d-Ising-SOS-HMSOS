-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMomentReserve
import Mathlib.Tactic

/-! # The marked first moment at an arbitrary rooted pivot -/

public section

namespace TiltedIsing.Impl.RG

/-- The moment reserve is independent of the relative position of the
source in a pivot slice. The position weight includes the source, so
translation to the source origin preserves the full spatial weight
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem jetPositionWeight_mul_markedRootMoment_le
    {n : ℕ} (y : Fin n → ℤ × ℤ) (i : Fin n) (x : ℤ × ℤ)
    (κ : ℝ) {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    jetPositionWeight κ s (Fin.cons x y) *
      (s * ‖jetShellSite (y i) - jetShellSite x‖) ≤
      (2 / a ^ 2) * jetPositionWeight (κ + a * Real.sqrt (Real.sqrt 2)) s (Fin.cons x y) := by
  let z (j : Fin n) := y j - x
  have htranslate : Fin.cons (0 : ℤ × ℤ) z =
      fun j => (Fin.cons x y : Fin (n + 1) → ℤ × ℤ) j + (-x) := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · simp [z, sub_eq_add_neg]
  have hweight (b : ℝ) :
      jetPositionWeight b s (Fin.cons (0 : ℤ × ℤ) z) =
        jetPositionWeight b s (Fin.cons x y) := by
    rw [htranslate, jetPositionWeight, jetPositionDiameter_translate]
    rfl
  have hsite : jetShellSite (z i) = jetShellSite (y i) - jetShellSite x := by
    apply Complex.ext <;> simp [z, jetShellSite, Complex.sub_re, Complex.sub_im]
  have hm := sourceAnchoredAreaWeight_mul_displacement_le z i κ hs.le ha
  unfold sourceAnchoredAreaWeight at hm
  simp only [hweight, hsite] at hm
  apply (mul_le_mul_iff_left₀ (show 0 < (s ^ 2)⁻¹ by positivity)).mp
  calc
    _ = ((s ^ 2)⁻¹ * jetPositionWeight κ s (Fin.cons x y)) *
        (s * ‖jetShellSite (y i) - jetShellSite x‖) := by ring
    _ ≤ (2 / a ^ 2) * ((s ^ 2)⁻¹ *
        jetPositionWeight (κ + a * Real.sqrt (Real.sqrt 2)) s (Fin.cons x y)) := hm
    _ = _ := by ring

/-- A scaled displacement bound from the shell or the external momentum
cutoff can be paid out of the same enlarged marked mass. The ordinary
child weights retain their original exponent
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem jetPositionWeight_markedRootMoment_tsum_le
    {Y : Type*} {n : ℕ} (y : Y → Fin n → ℤ × ℤ) (i : Fin n)
    (x : ℤ × ℤ) (κ : ℝ) {s a B L M : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hBL : B ≤ L * s)
    (K : Y → ℝ) (hK : ∀ t, 0 ≤ K t)
    (hMass : Summable (fun t => K t *
      jetPositionWeight (κ + a * Real.sqrt (Real.sqrt 2)) s (Fin.cons x (y t))))
    (hSum : (∑' t, K t * jetPositionWeight (κ + a * Real.sqrt (Real.sqrt 2))
      s (Fin.cons x (y t))) ≤ M) :
    let F t := (K t * jetPositionWeight κ s (Fin.cons x (y t))) *
      (B * ‖jetShellSite (y t i) - jetShellSite x‖)
    Summable F ∧ (∑' t, F t) ≤ (L * (2 / a ^ 2)) * M := by
  intro F
  let J t := K t * jetPositionWeight (κ + a * Real.sqrt (Real.sqrt 2)) s (Fin.cons x (y t))
  let C := L * (2 / a ^ 2)
  have hC : 0 ≤ C := by unfold C; positivity
  have hF (t : Y) : 0 ≤ F t :=
    mul_nonneg (mul_nonneg (hK t) (Real.exp_nonneg _)) (mul_nonneg hB (norm_nonneg _))
  have hle (t : Y) : F t ≤ C * J t := by
    let W := jetPositionWeight κ s (Fin.cons x (y t))
    let d := ‖jetShellSite (y t i) - jetShellSite x‖
    change (K t * W) * (B * d) ≤ _
    calc
      _ ≤ (K t * W) * ((L * s) * d) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBL (norm_nonneg _))
          (mul_nonneg (hK t) (Real.exp_nonneg _))
      _ = (K t * L) * (W * (s * d)) := by ring
      _ ≤ (K t * L) * ((2 / a ^ 2) *
          jetPositionWeight (κ + a * Real.sqrt (Real.sqrt 2)) s (Fin.cons x (y t))) :=
        mul_le_mul_of_nonneg_left (jetPositionWeight_mul_markedRootMoment_le (y t) i x κ hs ha)
          (mul_nonneg (hK t) hL)
      _ = C * J t := by unfold C J; ring
  have hdom : Summable (fun t => C * J t) := hMass.mul_left C
  have hSF := Summable.of_nonneg_of_le hF hle hdom
  refine ⟨hSF, (hSF.tsum_le_tsum hle hdom).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hSum hC

/-- The two retained marked legs share one enlarged root mass. The
second displacement term uses the same endpoint kernel and spatial reserve
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem jetPositionWeight_markedRootTwoMoments_tsum_le
    {Y : Type*} {n : ℕ} (y : Y → Fin n → ℤ × ℤ) (i l : Fin n)
    (x : ℤ × ℤ) (κ : ℝ) {s a B L M : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hBL : B ≤ L * s)
    (K : Y → ℝ) (hK : ∀ t, 0 ≤ K t)
    (hMass : Summable (fun t => K t *
      jetPositionWeight (κ + a * Real.sqrt (Real.sqrt 2)) s (Fin.cons x (y t))))
    (hSum : (∑' t, K t * jetPositionWeight (κ + a * Real.sqrt (Real.sqrt 2))
      s (Fin.cons x (y t))) ≤ M) :
    let F t := (K t * jetPositionWeight κ s (Fin.cons x (y t))) *
      (B * ‖jetShellSite (y t i) - jetShellSite x‖ +
        B * ‖jetShellSite (y t l) - jetShellSite x‖)
    Summable F ∧ (∑' t, F t) ≤ (2 * L * (2 / a ^ 2)) * M := by
  intro F
  obtain ⟨hi, hsi⟩ :=
    jetPositionWeight_markedRootMoment_tsum_le y i x κ hs ha hB hL hBL K hK hMass hSum
  obtain ⟨hl, hsl⟩ :=
    jetPositionWeight_markedRootMoment_tsum_le y l x κ hs ha hB hL hBL K hK hMass hSum
  refine ⟨by simpa only [F, mul_add] using hi.add hl, ?_⟩
  simp only [F, mul_add]
  rw [hi.tsum_add hl]
  linarith only [hsi, hsl]

end TiltedIsing.Impl.RG
