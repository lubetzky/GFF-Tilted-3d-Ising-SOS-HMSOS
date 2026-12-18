-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedCausalPhysicalReadouts
public import TiltedIsing.Impl.Reference.GMT17PrintedCausalComparisonRevised
import TiltedIsing.Impl.Reference.GMT17PrintedCausalRatioInduction
import Mathlib.Tactic

/-! # The causal comparison on a common canonical schedule -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Weak51

/-- Uniform positive-shell fixed-ratio estimates imply the causal
comparison on every supplied printed prefix, with the radius and constants
chosen before the physical member, resize, and depth (Lemma 5.23 [`lem:reference-localization-comparison`]).
The top shell and Taylor feedback are supplied by the preceding bounds.
The conclusion applies to flat and measured prescribed quartics. -/
theorem printedCausalPhysicalComparisonV2_of_fixedRatioError
    (support : ℝ) (hsupport : 0 < support) {S₀ r₀ g₀ A₀ Q₀ : ℝ}
    (hS₀ : 0 < S₀) (hr₀ : 0 < r₀) (hg₀ : 0 < g₀) (hA₀ : 0 ≤ A₀) (hQ₀ : 0 ≤ Q₀)
    (hFixed : ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S₀ →
      ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
        let E := physicalNativeShellChart (movingNativeChart (P.O i y))
        ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ E.shell.dStar.val) (e : ℝ),
        0 < e → e ≤ r₀ → ∀ (j : ℕ), 1 ≤ j → ∀ (u z : ℕ → ℝ) (a : ℝ),
          GMT17Native.bareCoordinate a = 4 * u 0 → (∀ k ≤ j, |u k| ≤ e) →
          z 0 = 0 → (∀ k ≤ j, |z k| < g₀) →
          ∀ (V : Action (j + 1)) (ell out : ℝ),
            Functional.Step a j (fun k => (4 * u k.val, z k.val)) V → Jets (j + 1) V ell out →
            let D := criticalResizeCutoff E cut hcut
            let Δ := |D.A.toLinearEquiv.toLinearMap.det|
            let t : ℕ → ℝ := fun k => Δ * u k
            let q (k : Fin (j + 1)) := (t k.val : ℂ)
            let zN (k : Fin (j + 1)) := (z k.val : ℂ)
            ‖criticalComplexPrefixScalar D j (q, zN) - (out : ℂ)‖ ≤ A₀ * e * memory (1 / 2) j 0 ∧
            ‖canonicalReferenceRawQuartic D t z j / (Δ : ℂ) - (ell : ℂ) / 4‖ ≤ Q₀ * e^2 * memory (1 / 2) j 0) :
    ∃ S r g C : ℝ, 0 < S ∧ 0 < r ∧ 0 < g ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let E := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ E.shell.dStar.val) (e : ℝ),
          0 < e → e ≤ r → ∀ (J : ℕ) (u : ℕ → ℝ) (a : ℝ),
            GMT17Native.bareCoordinate a = 4 * u 0 → (∀ k ≤ J, |u k| ≤ e) →
            ∀ (V : (k : ℕ) → Action k) (ell z : ℕ → ℝ),
              PrintedPrescribedPrefix a u J V ell z →
              let D := criticalResizeCutoff E cut hcut
              let Δ := |D.A.toLinearEquiv.toLinearMap.det|
              let t : ℕ → ℝ := fun k => Δ * u k
              let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D t)).z
              (∀ k ≤ J + 1, |z k| < g ∧ 1 + ρ k ≠ 0) ∧
              ∀ j ≤ J, |ρ (j + 1) - z (j + 1)| ≤ C * e * (2 : ℝ) ^ (-(j : ℝ) / 2) ∧
                |normalizedPureReferenceBeta D t j / Δ -
                  (ell (j + 1) / (1 + z (j + 1))^2 - 4 * u j) / 4| ≤
                  C * e^2 * (2 : ℝ) ^ (-(j : ℝ) / 2) := by
  obtain ⟨S₂, r₂, g, B, K, L, hS₂, hr₂, hg, hgc, hg192, hB, hK, hL, HTaylor⟩ :=
    printedCausalTaylorReadoutsV2_on_resizes support hsupport hg₀
  obtain ⟨ST, rT, AT, QT, hST, hrT, hAT, hQT, HTop⟩ :=
    printedFixedRatioTopPrefixV2_on_resizes support hsupport
  let A := max A₀ AT
  let Q := max Q₀ QT
  have hA : 0 ≤ A := hA₀.trans (le_max_left _ _)
  have hQ : 0 ≤ Q := hQ₀.trans (le_max_left _ _)
  obtain ⟨r₃, hr₃, Hsmall⟩ := printedPrepared_causalRatio_smallness hg hA hL.le
  let S := min ST (min S₀ S₂)
  let r := min rT (min 1 (min r₀ (min r₂ r₃)))
  let M := B + Q + 1
  let H := 4 * (Q + 2 * K * A * (1 - (2 : ℝ)^(-(1 / 4 : ℝ)))⁻¹) + 32 * M * A
  let C := 1 + max (2 * A) H
  have hC : 0 < C := by unfold C; linarith [le_max_left (2 * A) H]
  refine ⟨S, r, g, C, lt_min hST (lt_min hS₀ hS₂),
    lt_min hrT (lt_min one_pos (lt_min hr₀ (lt_min hr₂ hr₃))), hg, hC, ?_⟩
  intro W s b P hs i y E cut hcut e he her J u a hau hu V ell z hPrinted D Δ t ρ
  have hsTop := hs.trans (min_le_left _ _)
  have hs' := hs.trans (min_le_right _ _)
  have hs₀ := hs'.trans (min_le_left _ _)
  have hs₂ := hs'.trans (min_le_right _ _)
  have heTop := her.trans (min_le_left _ _)
  have her' := her.trans (min_le_right _ _)
  have he₁ : e ≤ 1 := her'.trans (min_le_left _ _)
  have he' := her'.trans (min_le_right _ _)
  have he₀ := he'.trans (min_le_left _ _)
  have he₂ := he'.trans (min_le_right _ _)
  have heT := he₂.trans (min_le_left _ _)
  obtain ⟨hsmall, hcontract⟩ := Hsmall e he.le (he₂.trans (min_le_right _ _))
  obtain ⟨_, hz, _, hSteps⟩ := hPrinted
  have hρ : ∀ k ≤ J + 1, |ρ k| ≤ g / 2 := (HTaylor W s b P hs₂ i y cut hcut e he heT J u hu).1
  have hgHalf : g ≤ 1 / 2 := hg192.trans (by norm_num)
  have hMem (j : ℕ) : memory (1 / 2) j 0 ≤ 1 := by
    unfold memory
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have h := printedCausalComparisonV2_of_readoutBounds D u J ell z (M := M) he.le he₁ hg hgHalf
    hA hL.le hQ hK.le (by dsimp [M]; positivity) hsmall hcontract hz ⟨hρ, ?_⟩
  swap
  · intro j hj hguard
    obtain ⟨hstep, hjet⟩ := hSteps j hj
    have hu' (k : ℕ) (hk : k ≤ j) := hu k (hk.trans hj)
    have hFixed' : ‖criticalComplexPrefixScalar D j
        ((fun k => (t k.val : ℂ)), (fun k => (z k.val : ℂ))) - (z (j + 1) : ℂ)‖ ≤
          A * e * memory (1 / 2) j 0 ∧
        ‖canonicalReferenceRawQuartic D t z j / (Δ : ℂ) - (ell (j + 1) : ℂ) / 4‖ ≤ Q * e^2 * memory (1 / 2) j 0 := by
      cases j with
      | zero =>
        have ha : GMT17Native.plaquetteParameter (4 * u 0) = a := by
          rw [← hau]
          unfold GMT17Native.plaquetteParameter GMT17Native.bareCoordinate
          rw [show 1 - -32 * (Real.exp a - 1) / 32 = Real.exp a by ring, Real.log_exp]
        obtain ⟨hSc, hQu⟩ := HTop W s b P hsTop i y cut hcut e he.le heTop u z (hu' 0 le_rfl) hz
          _ _ _ (ha.symm ▸ hstep) hjet
        have hm : memory (1 / 2) 0 0 = 1 := by simp [memory]
        rw [hm, mul_one, mul_one]
        exact ⟨hSc.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he.le),
          hQu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩
      | succ j =>
        obtain ⟨hSc, hQu⟩ := hFixed W s b P hs₀ i y cut hcut e he he₀ (j + 1) (Nat.succ_pos _) u z a hau hu' hz
          (fun k hk => (hguard k hk).trans_le hgc) _ _ _ hstep hjet
        have hm : 0 ≤ memory (1 / 2) (j + 1) 0 := by unfold memory; positivity
        exact ⟨hSc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le) hm),
          hQu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hm)⟩
    obtain ⟨hf, hq⟩ := hFixed'
    obtain ⟨hSize, hVar, hS⟩ := (HTaylor W s b P hs₂ i y cut hcut e he heT j u hu').2 z hz hguard
    refine ⟨hS.trans (add_le_add hf le_rfl), hq, hVar, ?_⟩
    have hq' := mul_le_of_le_one_right (by positivity : 0 ≤ Q * e^2) (hMem j)
    have heSq : e^2 ≤ e := by nlinarith only [mul_nonneg he.le (sub_nonneg.mpr he₁)]
    have huN : ‖(u j : ℂ)‖ ≤ e := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hu j hj
    calc
      _ ≤ ‖(ell (j + 1) : ℂ) / 4 - canonicalReferenceRawQuartic D t z j / (Δ : ℂ)‖ +
          ‖canonicalReferenceRawQuartic D t z j / (Δ : ℂ) - (u j : ℂ)‖ + ‖(u j : ℂ)‖ := by
        conv_lhs => rw [← sub_add_cancel ((ell (j + 1) : ℂ) / 4) (u j : ℂ)]
        exact (norm_add_le _ _).trans
          (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ (canonicalReferenceRawQuartic D t z j / (Δ : ℂ)) _) le_rfl)
      _ ≤ Q * e^2 + B * e^2 + e := by
        rw [norm_sub_rev]
        exact add_le_add (add_le_add (hq.trans hq') hSize) huN
      _ ≤ M * e := by dsimp [M]; nlinarith only [mul_le_mul_of_nonneg_left heSq (add_nonneg hQ hB.le)]
  refine ⟨fun k hk => ⟨h.1 k hk, ?_⟩, ?_⟩
  · intro hz'
    have hbad : ρ k = -1 := by linarith
    have hgood := hρ k hk
    rw [hbad, abs_neg, abs_one] at hgood
    linarith
  · intro j hj
    obtain ⟨hd, hq⟩ := h.2 j hj
    have hm : memory (1 / 2) j 0 = (2 : ℝ) ^ (-(j : ℝ) / 2) := by
      unfold memory
      rw [Nat.sub_zero]
      congr 1
      ring
    have hdC : 2 * A ≤ C := by unfold C; linarith [le_max_left (2 * A) H]
    have hqC : H ≤ C := by unfold C; linarith [le_max_right (2 * A) H]
    refine ⟨?_, ?_⟩
    · rw [← hm]
      exact hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdC he.le) (by unfold memory; positivity))
    · rw [← hm]
      exact hq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqC (sq_nonneg _)) (by unfold memory; positivity))

end TiltedIsing.Impl.Reference.GMT17Printed
