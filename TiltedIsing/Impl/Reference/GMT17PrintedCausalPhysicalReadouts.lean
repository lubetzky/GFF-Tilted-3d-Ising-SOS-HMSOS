-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTopRevised
import all TiltedIsing.Impl.Reference.GMT17PrintedTaylorRatioFamily
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalCausalComparison
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceReadoutBound
import TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalRealChart
import Mathlib.Tactic

/-! # Taylor feedback on all eligible physical resizes -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Weak51

private theorem scalarFeedback_of_complex {T N : ℂ} {x y b : ℝ}
    (hT : T.re = x) (h : ‖T - N‖ ≤ b) :
    |x - y| ≤ ‖N - (y : ℂ)‖ + b := by
  have hRe := Complex.abs_re_le_norm (T - (y : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re, hT] at hRe
  calc
    _ ≤ ‖T - N‖ + ‖N - (y : ℂ)‖ :=
      hRe.trans (norm_sub_le_norm_sub_add_norm_sub T N _)
    _ ≤ b + ‖N - (y : ℂ)‖ := add_le_add h le_rfl
    _ = _ := add_comm _ _

/-- The scalar feedback and converted raw-quartic size and variation bounds on the
physical Taylor schedule. Uniform upper and lower bounds on the determinant
allow one canonical radius for all eligible resizes (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem printedCausalTaylorReadoutsV2_on_resizes
    (support : ℝ) (hsupport : 0 < support) {g₀ : ℝ} (hg₀ : 0 < g₀) :
    ∃ S r g B K L : ℝ, 0 < S ∧ 0 < r ∧ 0 < g ∧ g ≤ g₀ ∧ g ≤ 1 / 192 ∧ 0 < B ∧ 0 < K ∧ 0 < L ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let E := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ E.shell.dStar.val) (e : ℝ),
          0 < e → e ≤ r → ∀ (j : ℕ) (u : ℕ → ℝ), (∀ k ≤ j, |u k| ≤ e) →
            let D := criticalResizeCutoff E cut hcut
            let Δ := |D.A.toLinearEquiv.toLinearMap.det|
            let t : ℕ → ℝ := fun k => Δ * u k
            let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D t)).z
            let raw w := canonicalReferenceRawQuartic D t w j / (Δ : ℂ)
            (∀ k ≤ j + 1, |ρ k| ≤ g / 2) ∧
              ∀ z : ℕ → ℝ, z 0 = 0 → (∀ k ≤ j, |z k| < g) →
                ‖raw z - (u j : ℂ)‖ ≤ B * e^2 ∧
                ‖raw ρ - raw z‖ ≤
                  K * e^2 * ∑ k ∈ Finset.range j, memory (3 / 4) j k * |ρ (k + 1) - z (k + 1)| ∧
                |ρ (j + 1) - z (j + 1)| ≤
                  ‖criticalComplexPrefixScalar D j ((fun k => (t k.val : ℂ)), (fun k => (z k.val : ℂ))) -
                    (z (j + 1) : ℂ)‖ +
                  L * e^2 * ∑ k ∈ Finset.range j, memory (3 / 4) j k * |ρ (k + 1) - z (k + 1)| := by
  obtain ⟨S₁, m, F, hS₁, hm, hF, Hshell⟩ := printedFixedRatioTaylorShellBudget_on_resizes support hsupport
  obtain ⟨S₂, d, M, hS₂, hd, hM, Hdet⟩ := printedPhysicalQuartic_detBounds_on_resizes support hsupport
  let g := min g₀ F.ε₀
  have hg : 0 < g := lt_min hg₀ F.epsilon_pos
  have hgε : g ≤ F.ε₀ := min_le_right _ _
  have hg192 : g ≤ 1 / 192 := hgε.trans (@JetFlowCalculusBounds.radius_le coefficientRgReferenceSampler F hF)
  have hg96 : g ≤ 1 / 96 := hg192.trans (by norm_num)
  obtain ⟨r, A, hr, _, HG⟩ := canonicalTaylorRatio_guard_of_shellControl
    F.κ_pos F.c₁_pos F.cΓ_pos hm hg hg96
  obtain ⟨rV, K, hrV, hK, HV⟩ := printedTaylorRatioVariation_of_shellControl F hF hm
  obtain ⟨B, hB, HB⟩ := coefficientRgPrescribedReferenceReadouts_le_of_shellControl F hF
  let R := min r (min rV F.ε₀)
  have hR : 0 < R := lt_min hr (lt_min hrV F.epsilon_pos)
  refine ⟨min S₁ S₂, R / M, g, B * M^2 / d, 2 * K * M^2 / d, 2 * K * M^2,
    lt_min hS₁ hS₂, div_pos hR hM, hg, min_le_left _ _, hg192, by positivity, by positivity,
    by positivity, ?_⟩
  intro W s b P hs i y E cut hcut e he hes j u hu D Δ t ρ raw
  obtain ⟨hlin, hShell⟩ := Hshell W s b P (hs.trans (min_le_left _ _)) i y cut hcut
  obtain ⟨hΔd, hΔM⟩ := Hdet W s b P (hs.trans (min_le_right _ _)) i y cut hcut
  have hΔ : 0 < Δ := hd.trans_le hΔd
  have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  let eP := M * e
  have heP : 0 < eP := mul_pos hM he
  have hesP : eP ≤ R := by
    rw [show eP = e * M by dsimp only [eP]; ring]
    exact (le_div_iff₀ hM).mp hes
  have ht (k : ℕ) (hk : k ≤ j) : |t k| ≤ eP := by
    rw [show t k = Δ * u k by rfl, abs_mul, abs_of_pos hΔ]
    exact mul_le_mul hΔM (hu k hk) (abs_nonneg _) hM.le
  have hguard (k : ℕ) (hk : k ≤ j + 1) : |ρ k| ≤ g / 2 :=
    ((HG D hlin hShell j t eP heP.le (hesP.trans (min_le_left _ _)) ht k hk).1).trans
      (HG D hlin hShell j t eP heP.le (hesP.trans (min_le_left _ _)) ht k hk).2
  refine ⟨hguard, ?_⟩
  intro z hz₀ hz
  let q (k : Fin (j + 1)) := t k.val
  let zN (k : Fin (j + 1)) := z k.val
  let zT (k : Fin (j + 1)) := ρ k.val
  let qc (k : Fin (j + 1)) := (q k : ℂ)
  let Nc (k : Fin (j + 1)) := (zN k : ℂ)
  let Tc (k : Fin (j + 1)) := (zT k : ℂ)
  have hp (w : ℕ → ℝ) (k : ℕ) (hk : k ≤ j) :
      criticalExtendPrefix (fun i : Fin (j + 1) => w i.val) k = w k := by
    simp only [criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
  have hzT : zT 0 = 0 := (criticalCausalNormalization (criticalCanonicalNormalizationJet D t)).z_zero
  have hGet (w : ℕ → ℝ) (hw : w 0 = 0) :
      canonicalReferenceRawQuartic D t w j = criticalComplexPrescribedQuartic D
        (criticalExtendComplexPrefix qc) (criticalExtendComplexPrefix (fun i : Fin (j + 1) => (w i.val : ℂ))) j := by
    have h := (printedTaylorReadouts_eq_complex_prefix D j q (fun i => w i.val) hw).2
    rw [← h]
    exact congrArg (fun U : JetKernel D.shell.p => (U.localReadout (infraredScale D.shell (j + 1))).quartic)
      (criticalCanonicalReferenceUnrescaled_congr_prefix D j (fun k hk => (hp t k hk).symm)
        (fun k hk => (hp w k hk).symm))
  have hqc : ‖qc‖ < 4 * eP := (pi_norm_lt_iff (by positivity)).mpr fun k => by
    simpa only [qc, q, Complex.norm_real, Real.norm_eq_abs] using
      (ht k.val (Nat.le_of_lt_succ k.isLt)).trans_lt (by linarith)
  have hNc : ‖Nc‖ < F.ε₀ := (pi_norm_lt_iff F.epsilon_pos).mpr fun k => by
    simpa only [Nc, zN, Complex.norm_real, Real.norm_eq_abs] using
      (hz k.val (Nat.le_of_lt_succ k.isLt)).trans_le hgε
  have hTc : ‖Tc‖ < F.ε₀ := (pi_norm_lt_iff F.epsilon_pos).mpr fun k => by
    simpa only [Tc, zT, Complex.norm_real, Real.norm_eq_abs] using
      (hguard k.val ((Nat.le_of_lt_succ k.isLt).trans (Nat.le_succ _))).trans_lt
        ((show g / 2 < g by linarith).trans_le hgε)
  obtain ⟨hScalar, hVar⟩ := HV D eP heP (hesP.trans ((min_le_right _ _).trans (min_le_left _ _)))
    hlin hShell j qc Nc Tc hqc hNc hTc
  let T := criticalComplexPrefixScalar D j (qc, Tc)
  let N := criticalComplexPrefixScalar D j (qc, Nc)
  change ‖T - N‖ ≤ _ at hScalar
  have hT : T.re = ρ (j + 1) := by
    dsimp only [T]
    rw [← (printedTaylorReadouts_eq_complex_prefix D j q zT hzT).1]
    exact ((criticalCausalNormalization (criticalCanonicalNormalizationJet D t)).step j).1.symm
  have hv : ‖canonicalReferenceRawQuartic D t ρ j - canonicalReferenceRawQuartic D t z j‖ ≤
      K * eP^2 * ∑ k : Fin (j + 1), memory (3 / 4) j k.val * ‖Tc k - Nc k‖ := by
    rw [hGet ρ hzT, hGet z hz₀]
    exact hVar
  have hSame : Tc 0 = Nc 0 := by simp only [Tc, Nc, zN, Fin.val_zero, hz₀, hzT]
  rw [Fin.sum_univ_succ] at hv hScalar
  simp only [hSame, sub_self, norm_zero, mul_zero, zero_add] at hv hScalar
  have hnorm (k : Fin j) : ‖Tc k.succ - Nc k.succ‖ = |ρ (k.val + 1) - z (k.val + 1)| := by
    change ‖(ρ (k.val + 1) : ℂ) - (z (k.val + 1) : ℂ)‖ = _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hsum : (∑ k : Fin j, memory (3 / 4) j k.succ.val * ‖Tc k.succ - Nc k.succ‖) ≤
      2 * ∑ k ∈ Finset.range j, memory (3 / 4) j k * |ρ (k + 1) - z (k + 1)| := by
    rw [← Fin.sum_univ_eq_sum_range fun k => memory (3 / 4) j k * |ρ (k + 1) - z (k + 1)|, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hnorm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (item4Physical_memory_succ_le j k) (abs_nonneg _)
  let feedback := ∑ k ∈ Finset.range j, memory (3 / 4) j k * |ρ (k + 1) - z (k + 1)|
  have hcoeff : 0 ≤ K * eP^2 := by positivity
  have hbound := mul_le_mul_of_nonneg_left hsum hcoeff
  have hQ : ‖raw ρ - raw z‖ ≤ (2 * K * M^2 / d) * e^2 * feedback := by
    dsimp only [raw]
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ]
    calc
      _ ≤ (K * eP^2 * (2 * feedback)) / Δ :=
        div_le_div_of_nonneg_right (hv.trans hbound) hΔ.le
      _ ≤ (K * eP^2 * (2 * feedback)) / d := div_le_div_of_nonneg_left (by
        have : 0 ≤ feedback := Finset.sum_nonneg fun k _ => by unfold memory; positivity
        positivity) hd hΔd
      _ = _ := by dsimp only [eP]; ring
  have hScalar' : ‖T - N‖ ≤ K * eP^2 * (2 * feedback) := hScalar.trans hbound
  have hbudget : K * eP^2 * (2 * feedback) = (2 * K * M^2) * e^2 * feedback := by
    dsimp only [eP]
    ring
  have hS := scalarFeedback_of_complex (y := z (j + 1)) hT (hScalar'.trans_eq hbudget)
  refine ⟨?_, hQ, hS⟩
  have hzc (k : ℕ) (hk : k ≤ j) : ‖(z k : ℂ)‖ ≤ 1 / 96 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using (hz k hk).le.trans hg96
  have hsh (k : ℕ) (hk : k ≤ j) : Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D (fun k => (z k : ℂ)) true k))
      F.κ (infraredScale D.shell k) F.c₁ F.cΓ) := by
    have hEq : criticalComplexShells D (fun n => (z n : ℂ)) true k =
        criticalComplexShells D (fun _ => (z k : ℂ)) true k := by
      funext w p
      rw [criticalComplexShells_reference_eq, criticalComplexShells_reference_eq]
    rw [hEq]
    exact hShell _ (hzc k hk) k
  have hb := (HB D (fun k => (t k : ℂ)) (fun k => (z k : ℂ)) j eP heP.le
    (hesP.trans ((min_le_right _ _).trans (min_le_right _ _)))
    (fun k hk => by simpa only [Complex.norm_real, Real.norm_eq_abs] using ht k hk) hzc hsh).2
  have hb' : ‖canonicalReferenceRawQuartic D t z j - (t j : ℂ)‖ ≤ B * eP^2 := by
    simpa only [canonicalReferenceRawQuartic, criticalComplexPrescribedQuartic, sourceRGAction_localPart_mk,
      criticalCanonicalReferenceUnrescaled_eq_complex D t z hz₀ j] using hb
  dsimp only [raw]
  rw [show (u j : ℂ) = (t j : ℂ) / (Δ : ℂ) by
    dsimp only [t]
    rw [Complex.ofReal_mul, mul_comm, mul_div_cancel_right₀ _ hΔc],
    ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ]
  calc
    _ ≤ B * eP^2 / Δ := div_le_div_of_nonneg_right hb' hΔ.le
    _ ≤ B * eP^2 / d := div_le_div_of_nonneg_left (by positivity) hd hΔd
    _ = _ := by dsimp only [eP]; ring

end TiltedIsing.Impl.Reference.GMT17Printed
