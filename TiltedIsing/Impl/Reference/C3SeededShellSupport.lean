-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler
public import TiltedIsing.Impl.RG.JetKernelFlowSamplingStatements
public import TiltedIsing.Impl.RG.CoefficientRgReferenceShellSupport
import TiltedIsing.Impl.RG.CoefficientRgReferenceHistorySupport
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryFinite
import Mathlib.Tactic

/-! # Exact momentum support on the sampled C.3 restart -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- Propagate exact momentum support of the incoming seed through the
sampled recursion at the supplied bounds. The initial remainder is the
one used by the beta, and the outgoing trim uses the actual prescribed
field ratio and the smaller carrier (§5.7.1 [`sec:sharp-source-flow`]). -/
theorem packet7C3Seeded_exactMomentumSupport_of_shellBounds
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (I : JetKernel D.shell.p)
    (J : ℕ) {κ ρ c₁ cΓ x : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hx : 0 ≤ x) (hsmall : c₁ / cΓ * x ≤ 1)
    (hI : I.ExactMomentumSupport (jetEnlargedSamplingRadius D 0))
    (hz : ∀ k ≤ J, ‖z k‖ < 1)
    (hζ : ∀ k < J, ‖(1 + z (k+1)) - 1‖ ≤ 1 / 96)
    (hreserve : ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hS : ∀ k ≤ J, Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D z true k))
      κ (infraredScale D.shell k) c₁ cΓ)) :
    let _ : JetSamplingKernel := coefficientRgReferenceSampler
    let g := criticalComplexShells D z true
    let G := sourceRGIntegration D g
    let H : JetKernelPrescribedHistory := ⟨fun k => ⟨0, 0, l k⟩, fun k => 1 + z (k+1)⟩
    let V k := (JetKernel.localize D.shell.p (infraredScale D.shell k) (H.localCoefficients k)).add
      (jetFlowFromWithSampling G D.shell H I k)
    (∀ k ≤ J, (V k).normAt κ ρ (infraredScale D.shell k) ≤ ENNReal.ofReal x) →
    ∀ k ≤ J, (V k).ExactMomentumSupport (jetEnlargedSamplingRadius D k) ∧
      (sourceRGGaussianStep D g k (V k)).ExactMomentumSupport (jetEnlargedSamplingRadius D k) := by
  let sampling : JetSamplingKernel := coefficientRgReferenceSampler
  intro _ g G H V hV
  let s := infraredScale D.shell
  let R := jetEnlargedSamplingRadius D
  let L k := JetKernel.localize D.shell.p (s k) (H.localCoefficients k)
  have hs (k : ℕ) : 0 < s k := div_pos D.shell.dStar.property (by positivity)
  have hL (k : ℕ) : (L k).ExactMomentumSupport (R k) :=
    JetKernel.localize_exactMomentumSupport D k (s k) (H.localCoefficients k)
  have hLF (k : ℕ) : (L k).FiniteAt κ ρ (s k) :=
    JetKernel.localize_finiteAt D.shell.p κ ρ (s k) (H.localCoefficients k)
  have hF (k : ℕ) (hk : k ≤ J) : (V k).FiniteAt κ ρ (s k) :=
    (hV k hk).trans_lt ENNReal.ofReal_lt_top
  have hstep (k : ℕ) (hk : k ≤ J) (h : (V k).ExactMomentumSupport (R k)) :
      (sourceRGGaussianStep D g k (V k)).ExactMomentumSupport (R k) := by
    obtain ⟨S⟩ := hS k hk
    exact sourceRGGaussianStep_reference_exactMomentumSupport_of_shellControl D z k (hz k hk)
      hκ hρ S (hreserve 1 (by simp)) (V k) hx hsmall (hV k hk) h
  have hRemainder (k : ℕ) (hk : k ≤ J) :
      (jetFlowFromWithSampling G D.shell H I k).FiniteAt κ ρ (s k) := by
    have hEq : jetFlowFromWithSampling G D.shell H I k =
        (V k).add ((L k).smul (-1)) := by
      apply JetKernel.ext_value
      funext n a y
      change _ = (L k).value n a y + (jetFlowFromWithSampling G D.shell H I k).value n a y +
        -1 * (L k).value n a y
      ring
    rw [hEq]
    exact (hF k hk).add ((hLF k).smul (-1)) (hs k).le
  have hInput (k : ℕ) (hk : k ≤ J) : (V k).ExactMomentumSupport (R k) := by
    induction k with
    | zero =>
      exact (hL 0).add hI (hLF 0) (hRemainder 0 hk) hκ.le hρ (hs 0)
    | succ k ih =>
      have hk' : k ≤ J := (Nat.le_succ k).trans hk
      have hkJ : k < J := Nat.lt_of_succ_le hk
      let U := (sourceRGGaussianStep D g k (V k)).normalize (H.normalization k)
      have hU : U.FiniteAt κ ρ (s (k+1)) := by
        obtain ⟨S⟩ := hS k hk'
        exact sourceRGGaussianStep_normalize_finiteAt_of_shellControl D g k hρ S _
          (hζ k hkJ) (hreserve _ (hζ k hkJ)) _ hx hsmall (hV k hk')
      have hUS : U.ExactMomentumSupport (R (k+1)) :=
        ((hstep k hk' (ih hk')).normalize _).mono
          (coefficientRgReferenceEnlargedSamplingRadius_succ_lt D k).le
      have hTrim : jetFlowFromWithSampling G D.shell H I (k+1) =
          @JetKernel.trim (jetF54SamplingKernel D) _ U D.shell (k+1) := by
        change (@JetKernel.trim coefficientRgReferenceSampler _ U D.shell (k+1)) = _
        rw [coefficientRgReferenceSampler_trim]
      have hT := hRemainder (k+1) hk
      rw [hTrim] at hT
      have hTS := hUS.sampledTrim_of_finiteAt D (k+1) hκ hρ hU hT
      rw [show V (k+1) = (L (k+1)).add (jetFlowFromWithSampling G D.shell H I (k+1)) from rfl,
        hTrim]
      exact (hL (k+1)).add hTS (hLF (k+1)) hT hκ.le hρ (hs (k+1))
  exact fun k hk => ⟨hInput k hk, hstep k hk (hInput k hk)⟩

end TiltedIsing.Impl.Reference
