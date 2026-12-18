-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceWeightedDisc
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialCenteredMass
import Mathlib.Tactic

/-! # Summable degree and position envelope at the initial marked shell -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal

/-- Complete-degree weight used for absolute value propagation. The
anchored area is evaluated at the physical marked origin. -/
@[expose] noncomputable def hmsosSampledSourceDiscWeight
    (κ ρ s : ℝ) (origin : ℤ × ℤ) (i : HmsosSampledSourceCoefficient) : ℝ :=
  ((ρ * Real.sqrt s) ^ i.1 / i.1.factorial) * s ^ jetWordOrder i.2.1 *
    sourceAnchoredAreaWeight κ s origin i.2.2

/-- The initial centered one-edge field obeys a single absolutely
summable weighted value envelope across all complete degrees.
The radius and degree margin come from the marked first-step norm,
and include the ordered-presentation factor from the physical lift
(Theorem 5.13 [`thm:bulk-first-step`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceCenteredInitialEnvelope_of_markedNorm
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a b c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    {η κ ρSource s : ℝ} (hη : 0 < η) (hmargin : b.val + η ≤ a.val)
    (hκ : 0 ≤ κ) (hs : 0 < s) (hs₁ : s ≤ 1) (hb : κ * Real.sqrt s ≤ b.val)
    (hSource : 0 ≤ ρSource) (hDegree : 2 * ρSource * Real.sqrt s < c.val)
    (p : Fin 2 → ℝ × ℝ) (e : CoefficientRgEdge) :
    HmsosSampledSourceValueEnvelope (coefficientRgFirstStepCenteredSourceField w p e)
      ((ρ : ℝ) / 2) (hmsosSampledSourceDiscWeight κ ρSource s 0) := by
  classical
  choose P hP₀ hP hvalue hmass using fun n =>
    coefficientRgFirstStepCenteredSourceField_discMass_of_markedNorm w a b c ρ hρ h
      hη hmargin hκ hs hb p e n
  let X (n : ℕ) := (Fin n → JetLeg) × (Fin n → ℤ × ℤ)
  let eX (n : ℕ) := Equiv.arrowProdEquivProdArrow (Fin n)
    (fun _ => JetLeg) (fun _ => ℤ × ℤ)
  let P' (n : ℕ) (x : X n) := P n (fun j => (x.1 j, x.2 j))
  let d (n : ℕ) := (ρSource * Real.sqrt s) ^ n / (n.factorial : ℝ)
  let m := (2 / (ρ : ℝ)) * (firstBulkSourceMarkedNorm w a c ρ).toReal
  let B := (s ^ 2)⁻¹ * m
  let q := 2 * ρSource * Real.sqrt s / c.val
  have hρ' : 0 < (ρ : ℝ) := hρ
  have hq₀ : 0 ≤ q := by unfold q; positivity [c.property]
  have hq₁ : q < 1 := (div_lt_one c.property).mpr hDegree
  have hd n : 0 ≤ d n := by unfold d; positivity
  have hP' n : Summable (P' n) :=
    (eX n).symm.summable_iff.mpr (hP n)
  have hBound n : d n * (∑' x, P' n x) ≤ B * q ^ n := by
    have h' := ENNReal.toReal_mono (ne_of_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num : (2 : ℝ≥0∞) < ⊤))
        (ENNReal.natCast_lt_top _)) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)))) (hmass n)
    rw [ENNReal.toReal_ofReal (tsum_nonneg (hP₀ n)), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity [c.property]), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 / (ρ : ℝ))] at h'
    have he : (∑' x, P' n x) = ∑' z, P n z :=
      (eX n).symm.tsum_eq (P n)
    rw [he]
    refine (mul_le_mul_of_nonneg_left h' (hd n)).trans_eq ?_
    dsimp only [d, B, m, q]
    simp only [div_pow, mul_pow]
    have hFac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hFac, c.property.ne', hρ'.ne', hs.ne']
  let W (i : HmsosSampledSourceCoefficient) := sourceAnchoredAreaWeight κ s 0 i.2.2
  let A (i : HmsosSampledSourceCoefficient) := P' i.1 i.2 / W i
  have hW (i : HmsosSampledSourceCoefficient) : 0 < W i := by
    unfold W sourceAnchoredAreaWeight jetPositionWeight
    positivity
  have hA (i : HmsosSampledSourceCoefficient) : 0 ≤ A i :=
    div_nonneg (hP₀ _ _) (hW i).le
  refine ⟨A, hA, ?_, ?_⟩
  · let T (i : HmsosSampledSourceCoefficient) := d i.1 * P' i.1 i.2
    have hT (i : HmsosSampledSourceCoefficient) : 0 ≤ T i := mul_nonneg (hd _) (hP₀ _ _)
    have hS : Summable T := by
      apply (summable_sigma_of_nonneg hT).mpr
      refine ⟨fun n => (hP' n).mul_left (d n), ?_⟩
      refine ((summable_geometric_of_lt_one hq₀ hq₁).mul_left B).of_nonneg_of_le
        (fun n => tsum_nonneg (fun x => hT ⟨n, x⟩)) (fun n => ?_)
      change (∑' x, d n * P' n x) ≤ B * q ^ n
      simpa only [tsum_mul_left] using hBound n
    refine hS.of_nonneg_of_le (fun i => ?_) (fun i => ?_)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (hd _) (pow_nonneg hs.le _)) (hW i).le) (hA i)
    · change (d i.1 * s ^ jetWordOrder i.2.1 * W i) * (P' i.1 i.2 / W i) ≤ T i
      rw [mul_assoc (d i.1 * s ^ jetWordOrder i.2.1), ← mul_div_assoc,
        mul_div_cancel_left₀ _ (hW i).ne']
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (hd _) (pow_le_one₀ hs.le hs₁)) (hP₀ _ _)
  · intro i t ht
    have h' := (hvalue i.1 (fun j => (i.2.1 j, i.2.2 j)) t ht).2
    rw [show A i * ‖t‖ = P' i.1 i.2 * ‖t‖ / W i from div_mul_eq_mul_div _ _ _]
    exact (le_div_iff₀ (hW i)).mpr (by rw [mul_comm]; exact h')

/-- The same envelope on the original physical positions. Translating
both the input coordinates and the mark preserves the complete weight,
while the physical kernel keeps its original Fermi phases
(Theorem 5.13 [`thm:bulk-first-step`]; the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem hmsosSampledSourcePhysicalInitialEnvelope_of_markedNorm
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a b c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    {η κ ρSource s : ℝ} (hη : 0 < η) (hmargin : b.val + η ≤ a.val)
    (hκ : 0 ≤ κ) (hs : 0 < s) (hs₁ : s ≤ 1) (hb : κ * Real.sqrt s ≤ b.val)
    (hSource : 0 ≤ ρSource) (hDegree : 2 * ρSource * Real.sqrt s < c.val)
    (p : Fin 2 → ℝ × ℝ) (f : CoefficientRgEdge) :
    let u := -(firstTreePlanarOccurrence (blackVertex f.1)).2
    HmsosSampledSourceValueEnvelope
      (fun t => coefficientRgFirstStepSourceField (F := {f}) w p (fun _ => t))
      ((ρ : ℝ) / 2) (hmsosSampledSourceDiscWeight κ ρSource s u) := by
  intro u
  obtain ⟨A, hA, hS, hV⟩ := hmsosSampledSourceCenteredInitialEnvelope_of_markedNorm
    w a b c ρ hρ h hη hmargin hκ hs hs₁ hb hSource hDegree p f
  let e : HmsosSampledSourceCoefficient ≃ HmsosSampledSourceCoefficient :=
    Equiv.sigmaCongrRight (fun n => (Equiv.refl (Fin n → JetLeg)).prodCongr
      (Equiv.subRight (fun _ : Fin n => u)))
  have hweight (i : HmsosSampledSourceCoefficient) :
      hmsosSampledSourceDiscWeight κ ρSource s u i =
        hmsosSampledSourceDiscWeight κ ρSource s 0 (e i) := by
    let x := i.2.2
    have he : Fin.cons u x = fun l =>
        (Fin.cons (0 : ℤ × ℤ) (fun j => x j - u) : Fin (i.1 + 1) → ℤ × ℤ) l + u := by
      funext l
      exact Fin.cases (by simp) (fun j => by simp) l
    change ((ρSource * Real.sqrt s) ^ i.1 / i.1.factorial) * s ^ jetWordOrder i.2.1 *
        sourceAnchoredAreaWeight κ s u x = _ * sourceAnchoredAreaWeight κ s 0 (fun j => x j - u)
    simp only [sourceAnchoredAreaWeight, jetPositionWeight, he, jetPositionDiameter_translate]
    rfl
  refine ⟨A ∘ e, fun i => hA (e i), ?_, ?_⟩
  · exact (e.summable_iff.mpr hS).congr fun i => by rw [hweight]; rfl
  · intro i t ht
    have hv := hV (e i) t ht
    change ‖coefficientRgFirstStepSourceField (F := {f}) w p (fun _ => t) i.1 i.2.1
      (fun l => (i.2.2 l - u) + u)‖ ≤ A (e i) * ‖t‖ at hv
    simp only [sub_add_cancel] at hv
    exact hv

end TiltedIsing.Impl.RG
