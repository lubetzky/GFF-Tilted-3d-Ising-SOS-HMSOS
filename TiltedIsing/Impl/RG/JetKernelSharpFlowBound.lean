-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSharpCanonical
public import TiltedIsing.Impl.RG.JetKernelLocalBound
import Mathlib.Tactic

/-!
# Solving the actual kernel recurrence by a scalar supersolution

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The induction below bounds the
actual `irrelevantFlow`, including finiteness at every scale. It does
not assume that the real-valued sequence of its norms is finite.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The sharp step inequality on actual norms implies the displayed
flow bound. `hstep` is a proof ingredient to be discharged by
`jetCanonicalIrrelevant_step`, never a premise of a source node.
All binders are universal; `A` is the initial norm, `l` the local bound,
and the denominator is positive by `hq1`.
-/
theorem jetCanonicalIrrelevant_bound_of_sharp_step
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p)
    (D : InfraredShellData) (H : JetKernelPrescribedHistory) (V₀ : JetKernel p)
    (κ ρ q₀ cR Cs tau lam l A q : ℝ)
    (hcR : 0 ≤ cR) (hlam : 0 ≤ lam) (hl : 0 ≤ l) (hA : 0 ≤ A)
    (hq : 0 ≤ q) (hq1 : q < 1)
    (hsmall : q₀ + 4 * cR * Cs * tau ^ 2 +
      4 * cR * lam * (A + 4 * cR * lam * l ^ 2 / (1 - q)) ≤ q)
    (hbranch : lam * (l + A + 4 * cR * lam * l ^ 2 / (1 - q)) ≤ 1)
    (hinit : ((jetKernelCanonicalIntegration g).irrelevantFlow D H V₀ 0).normAt κ ρ
      (infraredScale D 0) ≤ ENNReal.ofReal A)
    (hlocal : ∀ h, (JetKernel.localize p (infraredScale D h)
      (H.localCoefficients h)).normAt κ ρ (infraredScale D h) ≤ ENNReal.ofReal l)
    (hstep : ∀ (h : ℕ) (i x : ℝ), 0 ≤ i → 0 ≤ x →
      ((jetKernelCanonicalIntegration g).irrelevantFlow D H V₀ h).normAt κ ρ
        (infraredScale D h) ≤ ENNReal.ofReal i →
      ((jetKernelCanonicalIntegration g).flowInput D H V₀ h).normAt κ ρ
        (infraredScale D h) ≤ ENNReal.ofReal x → lam * x ≤ 1 →
      ((jetKernelCanonicalIntegration g).irrelevantFlow D H V₀ (h + 1)).normAt κ ρ
        (infraredScale D (h + 1)) ≤
        ENNReal.ofReal ((q₀ + 4 * cR * Cs * tau ^ 2) * i + 2 * cR * lam * x ^ 2)) :
    ∀ h, ((jetKernelCanonicalIntegration g).irrelevantFlow D H V₀ h).normAt κ ρ
      (infraredScale D h) ≤ ENNReal.ofReal
        (q ^ h * A + 4 * cR * lam * l ^ 2 / (1 - q)) := by
  let F := 4 * cR * lam * l ^ 2 / (1 - q)
  have hden : 0 < 1 - q := by linarith
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hforce : q * F + 4 * cR * lam * l ^ 2 = F := by
    dsimp [F]
    field_simp
    ring
  intro h
  induction h with
  | zero =>
    exact hinit.trans (ENNReal.ofReal_le_ofReal (by simpa using hF))
  | succ h ih =>
    let i := q ^ h * A + F
    have hi : 0 ≤ i := by dsimp [i]; positivity
    have hiM : i ≤ A + F := by
      dsimp [i]
      exact add_le_add (by simpa using
        mul_le_mul_of_nonneg_right (pow_le_one₀ hq hq1.le (n := h)) hA) le_rfl
    have hx : 0 ≤ l + i := add_nonneg hl hi
    have hb : lam * (l + i) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith : l + i ≤ l + A + F) hlam).trans hbranch
    have hV : ((jetKernelCanonicalIntegration g).flowInput D H V₀ h).normAt κ ρ
        (infraredScale D h) ≤ ENNReal.ofReal (l + i) := by
      have hs : 0 ≤ infraredScale D h := (div_pos D.dStar.property (by positivity)).le
      apply le_trans (JetKernel.add_normAt_le _ _ κ ρ _ hs)
      apply le_trans (add_le_add (hlocal h) ih)
      rw [ENNReal.ofReal_add hl hi]
    have hnum : (q₀ + 4 * cR * Cs * tau ^ 2) * i +
        2 * cR * lam * (l + i) ^ 2 ≤ q ^ (h + 1) * A + F := by
      have hm := jetSharpScalar_step i
        ((q₀ + 4 * cR * Cs * tau ^ 2) * i + 2 * cR * lam * (l + i) ^ 2)
        q₀ cR Cs tau lam l hcR hlam le_rfl
      have hc : q₀ + 4 * cR * Cs * tau ^ 2 + 4 * cR * lam * i ≤ q := by
        have hh := mul_le_mul_of_nonneg_left hiM (by positivity : 0 ≤ 4 * cR * lam)
        dsimp [F] at hh
        linarith
      calc
        _ ≤ (q₀ + 4 * cR * Cs * tau ^ 2 + 4 * cR * lam * i) * i +
            4 * cR * lam * l ^ 2 := hm
        _ ≤ q * i + 4 * cR * lam * l ^ 2 := by gcongr
        _ = q ^ (h + 1) * A + F := by
          dsimp [i]
          rw [mul_add, add_assoc, hforce, pow_succ]
          ring
    exact (hstep h i (l + i) hi hx ih hV hb).trans (ENNReal.ofReal_le_ofReal hnum)

/-- Finite prescribed-history version: no bounds on later shells or coefficients
are required. The conclusion includes the output of the last controlled shell. -/
theorem jetCanonicalIrrelevant_bound_through_of_sharp_step
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p)
    (D : InfraredShellData) (H : JetKernelPrescribedHistory) (V₀ : JetKernel p)
    (j : ℕ) (κ ρ q₀ cR Cs tau lam l A q : ℝ)
    (hcR : 0 ≤ cR) (hlam : 0 ≤ lam) (hl : 0 ≤ l) (hA : 0 ≤ A)
    (hq : 0 ≤ q) (hq1 : q < 1)
    (hsmall : q₀ + 4 * cR * Cs * tau ^ 2 +
      4 * cR * lam * (A + 4 * cR * lam * l ^ 2 / (1 - q)) ≤ q)
    (hbranch : lam * (l + A + 4 * cR * lam * l ^ 2 / (1 - q)) ≤ 1)
    (hinit : ((jetKernelCanonicalIntegration g).irrelevantFlow D H V₀ 0).normAt κ ρ
      (infraredScale D 0) ≤ ENNReal.ofReal A)
    (hlocal : ∀ h, h ≤ j → (JetKernel.localize p (infraredScale D h)
      (H.localCoefficients h)).normAt κ ρ (infraredScale D h) ≤ ENNReal.ofReal l)
    (hstep : ∀ (h : ℕ), h ≤ j → ∀ (i x : ℝ), 0 ≤ i → 0 ≤ x →
      ((jetKernelCanonicalIntegration g).irrelevantFlow D H V₀ h).normAt κ ρ
        (infraredScale D h) ≤ ENNReal.ofReal i →
      ((jetKernelCanonicalIntegration g).flowInput D H V₀ h).normAt κ ρ
        (infraredScale D h) ≤ ENNReal.ofReal x → lam * x ≤ 1 →
      ((jetKernelCanonicalIntegration g).irrelevantFlow D H V₀ (h + 1)).normAt κ ρ
        (infraredScale D (h + 1)) ≤
        ENNReal.ofReal ((q₀ + 4 * cR * Cs * tau ^ 2) * i + 2 * cR * lam * x ^ 2)) :
    ∀ h, h ≤ j + 1 → ((jetKernelCanonicalIntegration g).irrelevantFlow D H V₀ h).normAt κ ρ
      (infraredScale D h) ≤ ENNReal.ofReal
        (q ^ h * A + 4 * cR * lam * l ^ 2 / (1 - q)) := by
  let F := 4 * cR * lam * l ^ 2 / (1 - q)
  have hden : 0 < 1 - q := by linarith
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hforce : q * F + 4 * cR * lam * l ^ 2 = F := by
    dsimp [F]
    field_simp
    ring
  intro h
  induction h with
  | zero =>
    intro _
    exact hinit.trans (ENNReal.ofReal_le_ofReal (by simpa using hF))
  | succ h ih =>
    intro hh
    have hj : h ≤ j := by omega
    have ih := ih (by omega)
    let i := q ^ h * A + F
    have hi : 0 ≤ i := by dsimp [i]; positivity
    have hiM : i ≤ A + F := by
      dsimp [i]
      exact add_le_add (by simpa using
        mul_le_mul_of_nonneg_right (pow_le_one₀ hq hq1.le (n := h)) hA) le_rfl
    have hx : 0 ≤ l + i := add_nonneg hl hi
    have hb : lam * (l + i) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith : l + i ≤ l + A + F) hlam).trans hbranch
    have hV : ((jetKernelCanonicalIntegration g).flowInput D H V₀ h).normAt κ ρ
        (infraredScale D h) ≤ ENNReal.ofReal (l + i) := by
      have hs : 0 ≤ infraredScale D h := (div_pos D.dStar.property (by positivity)).le
      apply le_trans (JetKernel.add_normAt_le _ _ κ ρ _ hs)
      apply le_trans (add_le_add (hlocal h hj) ih)
      rw [ENNReal.ofReal_add hl hi]
    have hnum : (q₀ + 4 * cR * Cs * tau ^ 2) * i +
        2 * cR * lam * (l + i) ^ 2 ≤ q ^ (h + 1) * A + F := by
      have hm := jetSharpScalar_step i
        ((q₀ + 4 * cR * Cs * tau ^ 2) * i + 2 * cR * lam * (l + i) ^ 2)
        q₀ cR Cs tau lam l hcR hlam le_rfl
      have hc : q₀ + 4 * cR * Cs * tau ^ 2 + 4 * cR * lam * i ≤ q := by
        have hh := mul_le_mul_of_nonneg_left hiM (by positivity : 0 ≤ 4 * cR * lam)
        dsimp [F] at hh
        linarith
      calc
        _ ≤ (q₀ + 4 * cR * Cs * tau ^ 2 + 4 * cR * lam * i) * i +
            4 * cR * lam * l ^ 2 := hm
        _ ≤ q * i + 4 * cR * lam * l ^ 2 := by gcongr
        _ = q ^ (h + 1) * A + F := by
          dsimp [i]
          rw [mul_add, add_assoc, hforce, pow_succ]
          ring
    exact (hstep h hj i (l + i) hi hx ih hV hb).trans (ENNReal.ofReal_le_ofReal hnum)

end TiltedIsing.Impl.RG
