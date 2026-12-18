-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedRecursiveTransport
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTaylorResizeBudget
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTaylorDirac
import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTopRevised
import TiltedIsing.Impl.RG.CoefficientRgCurvaturePathInput
import TiltedIsing.Impl.RG.CoefficientRgReferenceHistorySupport
import TiltedIsing.Impl.RG.JetKernelOneStepWickRunningIntegration
import TiltedIsing.Impl.RG.ReferencePlanarActualSourceShell
import all TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingPretrim
import Mathlib.Tactic

/-! # The exact zero-upper-endpoint comparison on eligible resizes -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Weak51
open scoped ENNReal

/-- The zero-bare folded schedule and the zero-seed physical Taylor
schedule have the same transported raw output at every positive shell.
The radius is chosen before the member, its resize, its prescribed
history and the depth, in the units of Lemma 5.23 [`lem:reference-localization-comparison`]. -/
theorem printedFixedRatioFoldedZeroSeed_childTransportV2_on_resizes
    (E : InfraredShellData) (support : ℝ) (hsupport : 0 < support) :
    ∃ S r : ℝ, 0 < S ∧ 0 < r ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let A := movingNativeChart (P.O i y)
          let B := physicalNativeShellChart A
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ B.shell.dStar.val),
            let D := criticalResizeCutoff B cut hcut
            ∀ (u z : ℕ → ℝ) (η : ℝ), 0 ≤ η → η ≤ r → z 0 = 0 →
              (∀ k, |u k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) → ∀ j : ℕ,
                let T := printedFixedRatioFoldedProjectionCut E 0 (fun k => 4 * u k) z false 1 (j + 2) (j + 2)
                let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
                FoldedTaylorChildTransport D E (j + 1)
                  (JetKernel.tsum ((T.input ζ j).contract (T.pair (j + 1))).term)
                  (printedFixedRatioTaylorZeroSeedV2 D u z j) := by
  obtain ⟨rF, hrF, HF⟩ := printedFixedRatioFoldedRecursive_childTransport_of_physicalControl E
  obtain ⟨S₀, _, C, hS₀, _, _, HC⟩ := printedFixedRatioTaylorShellBudget_on_resizes support hsupport
  obtain ⟨S₁, _, Δmax, hS₁, _, hΔmax, HD⟩ := printedPhysicalQuartic_detBounds_on_resizes support hsupport
  obtain ⟨κ, b, r₀, K, hκ, hκle, hb, hr₀, hK, hreserve, HB⟩ :=
    coefficientRgSampledQuarticInput_normAt_le_of_shellControl C.κ_pos C.c₁_pos C.cΓ_pos
  obtain ⟨r₁, hr₁, Hsupp⟩ :=
    coefficientRgComplexReferenceMomentumSupport_uniform_of_shellBounds C.κ_pos C.c₁_pos C.cΓ_pos
  let δ := min r₀ (min r₁ (C.cΓ / (C.c₁ * K)))
  have hc₁ := C.c₁_pos
  have hcΓ := C.cΓ_pos
  have hδ : 0 < δ := lt_min hr₀ (lt_min hr₁ (div_pos C.cΓ_pos (mul_pos C.c₁_pos hK)))
  have hx : 0 ≤ K * δ := mul_nonneg hK.le hδ.le
  have hsmall : C.c₁ / C.cΓ * (K * δ) ≤ 1 := by
    have he : δ ≤ C.cΓ / (C.c₁ * K) := (min_le_right _ _).trans (min_le_right _ _)
    calc
      _ ≤ C.c₁ / C.cΓ * (K * (C.cΓ / (C.c₁ * K))) := by gcongr <;> positivity
      _ = 1 := by field_simp [hc₁.ne', hcΓ.ne', hK.ne']
  have hres (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) :
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt C.cΓ / b) ≤ 1 := by
    refine le_trans ?_ (hreserve ζ hζ)
    gcongr
    linarith only [hcΓ]
  refine ⟨min S₀ S₁, min (rF / 4) (δ / Δmax), lt_min hS₀ hS₁,
    lt_min (by positivity) (div_pos hδ hΔmax), ?_⟩
  intro W s b₀ P hs i y A B cut hcut D u z η hη hηr hz hu hguard j T ζ
  let Δ := |D.A.toLinearEquiv.toLinearMap.det|
  let v (k : ℕ) := Δ * Function.update u 0 0 k
  let zc (k : ℕ) := (z k : ℂ)
  let g (k : ℕ) := sourceRGShellPairing D (criticalComplexShells D zc true k)
  let V (k : ℕ) := x110CanonicalInput D v z k
  have hΔ : Δ ≤ Δmax := (HD W s b₀ P (hs.trans (min_le_right _ _)) i y cut hcut).2
  have hηδ : η ≤ δ / Δmax := hηr.trans (min_le_right _ _)
  have hv (k : ℕ) : |v k| ≤ δ := by
    have hk : |Function.update u 0 0 k| ≤ η := by
      by_cases h : k = 0
      · subst k; simpa using hη
      · simpa only [Function.update_of_ne h] using hu k
    rw [show v k = Δ * Function.update u 0 0 k from rfl, abs_mul, abs_of_nonneg (abs_nonneg _)]
    exact (mul_le_mul hΔ hk (abs_nonneg _) hΔmax.le).trans (by
      rw [mul_comm]; exact (le_div_iff₀ hΔmax).mp hηδ)
  have hzC (k : ℕ) : ‖zc k‖ ≤ 1 / 96 := by simpa only [zc, Complex.norm_real, Real.norm_eq_abs] using hguard k
  have hG (k : ℕ) : Nonempty (JetKernelTreeShellControl (g k) C.κ
      (infraredScale D.shell k) C.c₁ C.cΓ) := by
    have he : criticalComplexShells D zc true k = criticalComplexShells D (fun _ => zc k) true k := by
      funext w q
      simp [criticalComplexShells, jetWickAdaptedRunningMultiplier]
    unfold g
    rw [he]
    exact (HC W s b₀ P (hs.trans (min_le_left _ _)) i y cut hcut).2 _ (hzC k) k
  have hC (k : ℕ) : SourceRGShellBounds D k C.κ C.c₁ C.cΓ (criticalComplexShells D zc true k) :=
    referenceShellBounds_of_control D zc k (hzC k) (hG k)
  have hG' (k : ℕ) : Nonempty (JetKernelTreeShellControl (g k) κ
      (infraredScale D.shell k) C.c₁ C.cΓ) :=
    referencePlanar_shellControl_mono (hG k).some hκ.le hκle
  have hM (k : ℕ) : (V k).normAt κ b (infraredScale D.shell k) ≤ ENNReal.ofReal (K * δ) := by
    rw [show V k = _ from criticalCanonicalReferenceInput_eq_complex_ofReal D v z hz k]
    exact HB D (fun k => (v k : ℂ)) zc k g δ hδ.le (min_le_left _ _)
      (fun i _ => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hv i)
      (fun i _ => hzC i) (fun i _ => hG i)
  have hE (k : ℕ) : (V k).ExactMomentumSupport (jetEnlargedSamplingRadius D k) := by
    rw [show V k = _ from criticalCanonicalReferenceInput_eq_complex_ofReal D v z hz k]
    exact (Hsupp D (fun k => (v k : ℂ)) zc k δ hδ.le ((min_le_right _ _).trans (min_le_left _ _))
      (fun i _ => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hv i)
      (fun i _ => hzC i) (fun i _ => hC i)).1 k le_rfl
  have hηF : 4 * η ≤ rF := by linarith only [hηr.trans (min_le_left _ _)]
  have hw (k : ℕ) : |4 * u k| ≤ 4 * η := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact mul_le_mul_of_nonneg_left (hu k) (by norm_num)
  exact HF A cut hcut hκ (zero_lt_one.trans_le hb) hx hsmall hres u z (4 * η) (by positivity)
    hηF hz hw hguard hG' hM hE j (j + 2) (j + 2) (by omega) (by omega)

end TiltedIsing.Impl.Reference.GMT17Printed
