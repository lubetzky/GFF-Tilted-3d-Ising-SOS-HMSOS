-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceConstantHistoryCancellationBridge
import Mathlib.Tactic

/-! # Transport of the linear reference flow between equivalent reference charts -/

public section

namespace TiltedIsing.Impl.RG

private theorem referenceTrim_eq_of_scale [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) {D E : InfraredShellData} (k : ℕ)
    (hSample : JetSamplingKernel.kernel D k = JetSamplingKernel.kernel E k) :
    K.trim D k = K.trim E k := by
  unfold JetKernel.trim
  congr 2
  funext n a x
  rcases n with _ | _ | _ | _ | n <;>
    simp only [JetKernel.trimRelativeCoefficients, JetKernel.quadraticTrimCoefficient,
      JetKernel.quarticTrimCoefficient, jetTaylorSampling, hSample]

private theorem referenceFlowInput_eq_of_scale [JetSamplingKernel]
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D E : InfraredShellData)
    (H : JetKernelPrescribedHistory) (U : JetKernel p)
    (hScale : ∀ k, infraredScale D k = infraredScale E k)
    (hSample : ∀ k, JetSamplingKernel.kernel D k = JetSamplingKernel.kernel E k)
    (j : ℕ) :
    G.flowInput D H U j = G.flowInput E H U j := by
  have hr (k : ℕ) : G.irrelevantFlow D H U k = G.irrelevantFlow E H U k := by
    induction k with
    | zero => exact referenceTrim_eq_of_scale U 0 (hSample 0)
    | succ k ih =>
      simp only [JetKernelIntegration.irrelevantFlow, hScale k, ih]
      exact referenceTrim_eq_of_scale _ _ (hSample (k + 1))
  simp only [JetKernelIntegration.flowInput, hScale j, hr j]

/-- The linear reference beta depends only on the Fermi points, linear
dispersion, adaptation, profile, and cutoff scale. Nonlinear dispersion
terms enter the physical shell but do not enter this recursion. -/
theorem normalizedPureReferenceBeta_eq_of_chartGeometry
    (D E : AdaptedInfraredCutoffData)
    (hp : D.shell.p = E.shell.p) (hL : D.shell.differential = E.shell.differential)
    (hA : D.A = E.A) (hs : D.shell.dStar = E.shell.dStar) (hχ : D.shell.chi = E.shell.chi)
    (l : CriticalQuarticHistory) (j : ℕ) :
    normalizedPureReferenceBeta D l j = normalizedPureReferenceBeta E l j := by
  rcases D with ⟨⟨⟨d, p, L, dper, dgev, pne, dzero, dderiv, Lbij⟩, s, χ, drad,
    dsmall, dsep, χgev, χeven, χrad, χmono, χone, χzero⟩, drefl, popp, Lrefl, A,
    dmargin, dmargin', Lcoords, Lnorm⟩
  rcases E with ⟨⟨⟨e, p', L', eper, egev, pne', ezero, ederiv, Lbij'⟩, s', χ', erad,
    esmall, esep, χgev', χeven', χrad', χmono', χone', χzero'⟩, erefl, popp', Lrefl', A',
    emargin, emargin', Lcoords', Lnorm'⟩
  change p = p' at hp
  change L = L' at hL
  change A = A' at hA
  change s = s' at hs
  change χ = χ' at hχ
  subst p'
  subst L'
  subst A'
  subst s'
  subst χ'
  let D : AdaptedInfraredCutoffData := ⟨⟨⟨d, p, L, dper, dgev, pne, dzero, dderiv, Lbij⟩,
    s, χ, drad, dsmall, dsep, χgev, χeven, χrad, χmono, χone, χzero⟩, drefl, popp, Lrefl, A,
    dmargin, dmargin', Lcoords, Lnorm⟩
  let E : AdaptedInfraredCutoffData := ⟨⟨⟨e, p, L, eper, egev, pne', ezero, ederiv, Lbij'⟩,
    s, χ, erad, esmall, esep, χgev', χeven', χrad', χmono', χone', χzero'⟩, erefl, popp', Lrefl', A,
    emargin, emargin', Lcoords', Lnorm'⟩
  change normalizedPureReferenceBeta D l j = normalizedPureReferenceBeta E l j
  have hScale (k : ℕ) : infraredScale D.shell k = infraredScale E.shell k := rfl
  have hSample : jetF54SamplingKernel D = jetF54SamplingKernel E := rfl
  have hPair (z : ℕ → ℝ) (k : ℕ) :
      criticalCanonicalReferencePairing D z k = criticalCanonicalReferencePairing E z k := by
    cases k <;> rfl
  have hRaw (u z : ℕ → ℝ) (k : ℕ) :
      criticalCanonicalReferenceUnrescaled D u z k = criticalCanonicalReferenceUnrescaled E u z k := by
    let G := jetKernelCanonicalIntegration (criticalCanonicalReferencePairing D z)
    let G' := jetKernelCanonicalIntegration (criticalCanonicalReferencePairing E z)
    let H := criticalCanonicalReadoutHistory u z k
    unfold criticalCanonicalReferenceUnrescaled
    rw [← hSample]
    letI : JetSamplingKernel := jetF54SamplingKernel D
    change G.integration k (G.flowInput D.shell H (JetKernel.zero p) k) =
      G'.integration k (G'.flowInput E.shell H (JetKernel.zero p) k)
    have hPairing : criticalCanonicalReferencePairing D z = criticalCanonicalReferencePairing E z :=
      funext (hPair z)
    have hG : G = G' := congrArg jetKernelCanonicalIntegration hPairing
    rw [← hG]
    exact congrArg (G.integration k) (referenceFlowInput_eq_of_scale G D.shell E.shell H
      (JetKernel.zero p) hScale (fun _ => rfl) k)
  have hJet : criticalCanonicalNormalizationJet D l = criticalCanonicalNormalizationJet E l := by
    unfold criticalCanonicalNormalizationJet
    congr 1
    funext k q z
    rw [hRaw]
    rfl
  simp only [normalizedPureReferenceBeta, sourceRGAction_localPart_mk]
  rw [hJet, hRaw, hScale]

end TiltedIsing.Impl.RG
