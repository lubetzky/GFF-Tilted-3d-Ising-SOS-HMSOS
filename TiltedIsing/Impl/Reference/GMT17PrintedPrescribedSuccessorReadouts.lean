-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioScheduleQuartic
public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedJetExistence
import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedPositiveStep
import Mathlib.Tactic

/-! # Actual unabsorbed readouts of every guarded printed successor -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped Topology

/-- Uniformly in depth, a small guarded prescribed history has a
positive-shell successor with the raw receiving chart as its packet
representative. Its two complex conserving readouts are real in the
printed units exactly when it has real printed jets. The auxiliary
datum fixes the radius before the chart, as needed for the comparison
of Lemma 5.23 [`lem:reference-localization-comparison`]. -/
theorem printedPositiveStep_exists_with_readouts_uniform (E : InfraredShellData) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (η : ℝ) (j : ℕ),
        0 ≤ η → η ≤ ε → |a| ≤ η → w 0 = bareCoordinate a → z 0 = 0 →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
        let S := printedFixedRatioSchedule D a w z
        let K := JetKernel.tsum ((S.input (fun k => 1 + (z k : ℂ)) j).contract (S.pair (j + 1))).term
        let t := infraredScale E (j + 2)
        ∃ V : Action (j + 2),
          Functional.Step a (j + 1) (fun i => (w i, z i)) V ∧
          ((∃ ell Z : ℝ, Jets (j + 2) V ell Z) ↔
            (K.localReadout t).quartic.im = 0 ∧
              ((K.localReadout t).slope 0 0 + (K.localReadout t).slope 0 1).re = 0) := by
  obtain ⟨r, hr, Hstep⟩ := printedPositiveStep_exists_of_guard_uniform E
  obtain ⟨r', κ, b, hr', hκ, hb, Hraw⟩ := printedFixedRatioSchedule_rawOutput_of_step_uniform E
  refine ⟨min r r', lt_min hr hr', ?_⟩
  intro D a w z η j hη hηr ha hw₀ hz₀ hw hz S K t
  obtain ⟨V, hV⟩ := Hstep a w z η j hη (hηr.trans (min_le_left _ _)) ha hw₀
    hz₀ (fun i _ => hw i) (fun i _ => hz i)
  obtain ⟨hK, hform⟩ := Hraw D a w z η j hη (hηr.trans (min_le_right _ _)) ha hw₀ hz₀ hw hz V hV
  exact ⟨V, hV, printedJets_exists_iff_rawReadouts_real D hV K hκ
    (zero_lt_one.trans_le hb) (div_pos E.dStar.property (by positivity)) hK hform⟩

/-- Horizontal reflection fixes the ordered quartic at zero and
reverses the horizontal coordinate of the diagonal germ. These
identities make the conserving jets real in the printed convention. -/
theorem printedJets_of_conservingGerm_horizontalReflection {j : ℕ} {V : Action j}
    {F : FreeMomenta 3 → ℂ} {G : FreeMomenta 1 → ℂ} {slope : ℂ}
    (hF : HasConservingGerm (V 1) id F)
    (hG : HasConservingGerm (V 0) (fun _ => 0) G)
    (hFstar : star (F 0) = F 0)
    (hGstar : (fun x : ℝ => G (horizontal (-x))) =ᶠ[𝓝 0]
      fun x => star (G (horizontal x)))
    (hderiv : HasDerivAt (fun x : ℝ => (2 : ℂ)⁻¹ * G (horizontal x)) slope 0) :
    Jets j V (F 0).re slope.im := by
  let f (x : ℝ) := (2 : ℂ)⁻¹ * G (horizontal x)
  have hd : HasDerivAt f slope 0 := hderiv
  have hre : HasDerivAt (fun x => (f x).re) slope.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have hre₀ : HasDerivAt (fun x => (f x).re) slope.re (-(0 : ℝ)) := by
    simpa only [neg_zero] using hre
  have hneg : HasDerivAt (fun x => (f (-x)).re) (-slope.re) 0 := by
    simpa only [Function.comp_def, mul_neg, mul_one] using hre₀.comp 0 (hasDerivAt_neg 0)
  have he : (fun x : ℝ => (f (-x)).re) =ᶠ[𝓝 0] fun x => (f x).re := by
    filter_upwards [hGstar] with x hx
    change G (horizontal (-x)) = star (G (horizontal x)) at hx
    have hc : star ((2 : ℂ)⁻¹) = ((2 : ℂ)⁻¹) := by simp [star_inv₀]
    have hf : f (-x) = star (f x) := by simp only [f, hx, star_mul, hc, mul_comm]
    exact (congrArg Complex.re hf).trans (Complex.conj_re (f x))
  have hs := (hneg.congr_of_eventuallyEq he.symm).unique hre
  have hs' : slope.re = 0 := by linarith
  have hFr : (F 0).im = 0 := Complex.conj_eq_iff_im.mp hFstar
  refine ⟨F, G, hF, hG, ?_, ?_⟩
  · apply Complex.ext <;> simp [hFr]
  · convert hd using 1
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hs']

end TiltedIsing.Impl.Reference.GMT17Printed
