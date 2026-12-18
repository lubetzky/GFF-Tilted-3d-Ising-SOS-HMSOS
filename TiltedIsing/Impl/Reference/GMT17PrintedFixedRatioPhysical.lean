-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTop
public import TiltedIsing.Impl.Reference.GMT17PrintedTaylorRatioFamily
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalCausalComparison
import TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalRealChart
import Mathlib.Tactic

/-! # Row-5 fixed-ratio and causal scalar bounds on the physical family -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Weak51

/-- The fixed-ratio estimate at the actual product top, uniformly over
the physical family. The permitted scale, coupling radii and constants
are chosen before the member and the tested action. -/
theorem printedFixedRatioTop_on_member (support : ℝ) (hsupport : 0 < support) :
    ∃ S r R A Q : ℝ, 0 < S ∧ 0 < r ∧ 0 < R ∧ 0 < A ∧ 0 < Q ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let D := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (a : ℝ), |a| < r → ∀ (u : ℕ → ℝ) (e : ℝ), 0 ≤ e → e ≤ R →
            bareCoordinate a = 4 * u 0 → |u 0| ≤ e →
            ∀ (V : Action 1) (ell z : ℝ),
              Functional.Step a 0 (fun _ => (bareCoordinate a, 0)) V → Jets 1 V ell z →
              ‖criticalComplexPrescribedScalar D (fun k => (u k : ℂ)) (fun _ => 0) 0 - (z : ℂ)‖ ≤
                A * e ∧
              ‖canonicalReferenceRawQuartic D u (fun _ => 0) 0 - (ell : ℂ) / 4‖ ≤ Q * e^2 := by
  obtain ⟨S, m, C, hS, hm, hCalc, hShell⟩ := physicalItem4_referenceShellBudget_before_member support hsupport
  obtain ⟨r, R, A, Q, hr, hR, hA, hQ, H⟩ := printedFixedRatioTop_of_shellControl C hCalc hm
  refine ⟨S, r, R, A, Q, hS, hr, hR, hA, hQ, ?_⟩
  intro W s b P hs i y D
  obtain ⟨hlin, h⟩ := hShell W s b P hs i y
  have hpair := criticalCanonicalReferencePairing_eq_complex D (fun _ => 0) rfl 0
  simp only [Complex.ofReal_zero] at hpair
  exact H D hlin (hpair.symm ▸ h 0 (by norm_num) 0)

/-- The feedback estimate, in the coordinates of the real canonical
normalization and the printed scalar. The native prefix is read first,
and only the ratios vary in the Taylor comparison. -/
theorem printedCausalScalar_on_member_of_fixedRatioError (support : ℝ) (hsupport : 0 < support) :
    ∃ S e₀ g C : ℝ, 0 < S ∧ 0 < e₀ ∧ 0 < g ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b) (e : ℝ),
          0 < e → e ≤ e₀ → ∀ (j : ℕ) (u z : ℕ → ℝ) (E : ℝ),
            let D := physicalNativeShellChart (movingNativeChart (P.O i y))
            let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D u)).z
            let q (k : Fin (j + 1)) := (u k.val : ℂ)
            let zN (k : Fin (j + 1)) := (z k.val : ℂ)
            (∀ k ≤ j, |u k| ≤ e) → (∀ k ≤ j, |ρ k| < g) → (∀ k ≤ j, |z k| < g) →
            z 0 = 0 → ‖criticalComplexPrefixScalar D j (q, zN) - (z (j + 1) : ℂ)‖ ≤ e * E →
            |ρ (j + 1) - z (j + 1)| ≤ e * E +
              C * e^2 * ∑ k ∈ Finset.range j, memory (3 / 4) j k * |ρ (k + 1) - z (k + 1)| := by
  obtain ⟨S, e₀, g, C, hS, he₀, hg, hC, H⟩ :=
    physicalItem4_referenceCausalComparison_of_fixedRatioError support hsupport
  refine ⟨S, e₀, g, C, hS, he₀, hg, hC, ?_⟩
  intro W s b P hs i y e he hes j u z E D ρ q zN hu hT hN hz hFixed
  let A := movingNativeChart (P.O i y)
  let qR (k : Fin (j + 1)) := u k.val
  let zR (k : Fin (j + 1)) := ρ k.val
  let zT (k : Fin (j + 1)) := (zR k : ℂ)
  let out := physicalT2ReferenceScalar A j q zT
  have hq : ‖q‖ < 4 * e := (pi_norm_lt_iff (by positivity)).mpr fun k => by
    simpa only [q, Complex.norm_real, Real.norm_eq_abs] using
      (hu k.val (Nat.le_of_lt_succ k.isLt)).trans_lt (by linarith)
  have hT' : ‖zT‖ < g := (pi_norm_lt_iff hg).mpr fun k => by
    simpa only [zT, zR, Complex.norm_real, Real.norm_eq_abs] using hT k.val (Nat.le_of_lt_succ k.isLt)
  have hN' : ‖zN‖ < g := (pi_norm_lt_iff hg).mpr fun k => by
    simpa only [zN, Complex.norm_real, Real.norm_eq_abs] using hN k.val (Nat.le_of_lt_succ k.isLt)
  have hρ₀ : ρ 0 = 0 := (criticalCausalNormalization (criticalCanonicalNormalizationJet D u)).z_zero
  have h₀ : zT 0 = zN 0 := by simp only [zT, zR, zN, Fin.val_zero, hρ₀, hz]
  have hFix : ‖physicalT2ReferenceScalar A j q zN - (z (j + 1) : ℂ)‖ ≤ e * E := by
    rw [physicalItem4_referenceScalar_eq_prefix]
    exact hFixed
  have hd := H W s b P hs i y e he hes j q zT zN out (z (j + 1) : ℂ) E hq hT' hN' h₀ rfl hFix
  have hread : out.re = ρ (j + 1) := by
    unfold out
    rw [physicalItem4_referenceScalar_eq_prefix]
    have h := (printedTaylorReadouts_eq_complex_prefix D j qR zR hρ₀).1
    rw [← h]
    exact ((criticalCausalNormalization (criticalCanonicalNormalizationJet D u)).step j).1.symm
  have hnorm (k : Fin j) : ‖zT k.succ - zN k.succ‖ = |ρ (k.val + 1) - z (k.val + 1)| := by
    change ‖(ρ (k.val + 1) : ℂ) - (z (k.val + 1) : ℂ)‖ = _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simp only [hnorm, Fin.sum_univ_eq_sum_range fun k => memory (3 / 4) j k * |ρ (k + 1) - z (k + 1)|] at hd
  have h := (Complex.abs_re_le_norm (out - (z (j + 1) : ℂ))).trans hd
  rwa [Complex.sub_re, Complex.ofReal_re, hread] at h

end TiltedIsing.Impl.Reference.GMT17Printed
