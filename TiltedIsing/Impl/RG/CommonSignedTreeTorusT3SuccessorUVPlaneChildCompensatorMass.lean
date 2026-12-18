-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
import TiltedIsing.Impl.RG.JetKernelLocalBound
import Mathlib.Tactic

/-! # The local compensator at the same literal correction pivot -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge
open scoped ENNReal

/-- A local child at any raw pivot has exactly its degree norm times
the raw factorial. This includes the derivative labels of the
single compensating quadratic insertion. -/
theorem uvPlaneChild_onsitePinnedMass_eq_degreeNorm
    {p : Fin 2 → ℝ × ℝ} (J : JetKernel p) (hJ : J.IsOnsite) (k : ℕ)
    (pivot : Fin (k+2)) (pin : ℤ × ℤ) (κ s : ℝ) :
    (∑' v : {v : Fin (k+2) → JetLeg × (ℤ × ℤ) // (v pivot).2 = pin},
      ENNReal.ofReal (‖J.value (k+2) (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)‖ *
        s ^ jetWordOrder (Prod.fst ∘ v.val) * jetPositionWeight κ s (Prod.snd ∘ v.val))) =
      ((k+2).factorial : ℝ≥0∞) * J.degreeNorm κ s k := by
  let X := {x : Fin (k+2) → ℤ × ℤ // x pivot = pin}
  let V := {v : Fin (k+2) → JetLeg × (ℤ × ℤ) // (v pivot).2 = pin}
  let f (v : V) :=
    ENNReal.ofReal (‖J.value (k+2) (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)‖ *
      s ^ jetWordOrder (Prod.fst ∘ v.val) * jetPositionWeight κ s (Prod.snd ∘ v.val))
  let e : V ≃ (Fin (k+2) → JetLeg) × X :=
    { toFun := fun v => (Prod.fst ∘ v.val, ⟨Prod.snd ∘ v.val, v.property⟩)
      invFun := fun ax => ⟨fun i => (ax.1 i, ax.2.val i), ax.2.property⟩
      left_inv := fun v => Subtype.ext (funext fun i => Prod.eta (v.val i))
      right_inv := fun _ => rfl }
  change (∑' v, f v) = _
  rw [← e.symm.tsum_eq f, ENNReal.tsum_prod']
  have hlocal (a : Fin (k+2) → JetLeg) :
      (∑' x : X, f (e.symm (a,x))) =
        ENNReal.ofReal (‖J.value (k+2) a (fun _ => 0)‖ * s ^ jetWordOrder a) := by
    let x₀ : X := ⟨fun _ => pin, rfl⟩
    rw [tsum_eq_single x₀]
    · have he : ‖J.value (k+2) a (fun _ => pin)‖ = ‖J.value (k+2) a (fun _ => 0)‖ := by
        simpa only [zero_add, norm_mul, renormalizedLatticeCharacter_norm, mul_one]
          using congrArg norm (J.translate (k+2) a (fun _ => 0) pin)
      change ENNReal.ofReal (‖J.value (k+2) a (fun _ => pin)‖ * s ^ jetWordOrder a *
        jetPositionWeight κ s (fun _ => pin)) = _
      have hw : jetPositionWeight κ s (fun _ : Fin (k+2) => pin) = 1 := by
        simp [jetPositionWeight, jetPositionDiameter, rgIntegerDisplacement]
      rw [he, hw, mul_one]
    · intro x hx
      have hn : ¬ ∀ i j, x.val i = x.val j := by
        intro h
        apply hx
        exact Subtype.ext (funext fun i => (h i pivot).trans x.property)
      change ENNReal.ofReal (‖J.value (k+2) a x.val‖ * s ^ jetWordOrder a *
        jetPositionWeight κ s x.val) = 0
      rw [hJ _ _ _ hn]
      simp
  simp_rw [hlocal]
  unfold JetKernel.degreeNorm
  simp_rw [hJ.sectorNorm_eq κ s, ← mul_assoc,
    ENNReal.mul_inv_cancel (by positivity : ((k+2).factorial : ℝ≥0∞) ≠ 0) (by simp), one_mul]

/-- The actual local compensating insertion has a scale-weighted
absolute mass at every pivot, including its two linear jets. -/
theorem physicalT3_uvPlaneCompensator_pinnedMass_le
    (p : Fin 2 → ℝ × ℝ) (y : PhysicalChartParameter)
    (pivot : Fin 2) (pin : ℤ × ℤ) (κ : ℝ) {s : ℝ} (hs : 0 < s) :
    let l := coefficientRgCompensatingJet y
    let J := JetKernel.localize p s l
    (∑' v : {v : Fin 2 → JetLeg × (ℤ × ℤ) // (v pivot).2 = pin},
      ENNReal.ofReal (‖J.value 2 (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)‖ *
        s ^ jetWordOrder (Prod.fst ∘ v.val) * jetPositionWeight κ s (Prod.snd ∘ v.val))) ≤
      ENNReal.ofReal (14 * s * (l.magnitude : ℝ)) := by
  intro l J
  rw [uvPlaneChild_onsitePinnedMass_eq_degreeNorm J (JetKernel.localize_isOnsite p s l) 0 pivot pin κ s]
  have hnorm : J.normAt κ 1 s ≤ ENNReal.ofReal (7 * (l.magnitude : ℝ)) := by
    have he : 6 * (1 : ℝ)^2 + (1 : ℝ)^4 = 7 := by norm_num
    rw [← he]
    exact JetKernel.localize_normAt_le p κ 1 s hs l
  have hterm : ENNReal.ofReal s⁻¹ * J.degreeNorm κ s 0 ≤ J.normAt κ 1 s := by
    unfold JetKernel.normAt
    have h := ENNReal.le_tsum (f := fun n : ℕ =>
      ENNReal.ofReal ((1 : ℝ) ^ (n+2) * s ^ ((n+2 : ℝ)/2-2)) * J.degreeNorm κ s n) 0
    norm_num [Real.rpow_neg_one] at h
    simpa only [one_pow, one_mul] using h
  have hcancel : ENNReal.ofReal s * ENNReal.ofReal s⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hs.le, mul_inv_cancel₀ hs.ne', ENNReal.ofReal_one]
  have hdegree : J.degreeNorm κ s 0 ≤ ENNReal.ofReal s * ENNReal.ofReal (7 * (l.magnitude : ℝ)) := by
    have ht : ENNReal.ofReal s * (ENNReal.ofReal s⁻¹ * J.degreeNorm κ s 0) ≤
        ENNReal.ofReal s * ENNReal.ofReal (7 * (l.magnitude : ℝ)) :=
      mul_le_mul' le_rfl (hterm.trans hnorm)
    rwa [← mul_assoc, hcancel, one_mul] at ht
  have hfac : ((0+2 : ℕ).factorial : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [hfac]
  refine (mul_le_mul' le_rfl hdegree).trans_eq ?_
  rw [← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

end TiltedIsing.Impl.RG.Packet3
