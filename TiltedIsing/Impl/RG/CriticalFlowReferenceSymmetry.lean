-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowMatchingShell
import Mathlib.Tactic

/-! # Symmetries of the pure linear reference readouts

See the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]. The algebraic reduction uses the
two adapted reflections of GMT20 Appendix A, in the coordinates
where the plus-flavor linear dispersion is x + i y.
-/

public section
open scoped ComplexConjugate
namespace TiltedIsing.Impl.RG

/-- Reflection in the first axis and exchange of the two axes determine
the plus-flavor linear jet from a single real coefficient. -/
theorem referenceLinearJet_eq_dirac_of_reflections
    (F : (ℝ × ℝ) →ₗ[ℝ] ℂ)
    (hflip : ∀ p : ℝ × ℝ, F (p.1, -p.2) = conj (F p))
    (hswap : ∀ p : ℝ × ℝ, F (p.2, p.1) = Complex.I * conj (F p)) :
    ∃ c : ℝ, ∀ p : ℝ × ℝ, F p = (c : ℂ) * ((p.1 : ℂ) + Complex.I * p.2) := by
  let a := F (1, 0)
  have ha : a = conj a := by simpa only [neg_zero] using hflip (1, 0)
  have hai : a.im = 0 := by
    have h := congrArg Complex.im ha
    rw [Complex.conj_im] at h
    linarith
  have har : (a.re : ℂ) = a := Complex.ext rfl (by simpa only [Complex.ofReal_im] using hai.symm)
  have hb : F (0, 1) = Complex.I * a := (hswap (1, 0)).trans (congrArg (Complex.I * ·) ha.symm)
  refine ⟨a.re, fun p => ?_⟩
  have hp : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  calc
    F p = F (p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ)) := congrArg F hp
    _ = _ := by
      rw [map_add, map_smul, map_smul, hb, har]
      change (p.1 : ℂ) * a + (p.2 : ℂ) * (Complex.I * a) = _
      ring

/-- The flavor-exchange identity makes the scalar common to the two
relativistic linear jets. The existential witness here parameterizes
the common slope as `−z` times the Dirac symbol. -/
theorem referenceLinearJets_eq_common_scalar_of_reflections
    (F : Fin 2 → (ℝ × ℝ) →ₗ[ℝ] ℂ)
    (hflip : ∀ p : ℝ × ℝ, F 0 (p.1, -p.2) = conj (F 0 p))
    (hswap : ∀ p : ℝ × ℝ, F 0 (p.2, p.1) = Complex.I * conj (F 0 p))
    (hexchange : ∀ p, F 1 p = -conj (F 0 p)) :
    ∃ z : ℝ, ∀ (w : Fin 2) (p : ℝ × ℝ),
      F w p = -((z : ℂ) * ((if w = 0 then (p.1 : ℂ) else -(p.1 : ℂ)) + Complex.I * p.2)) := by
  obtain ⟨c, hc⟩ := referenceLinearJet_eq_dirac_of_reflections (F 0) hflip hswap
  refine ⟨-c, fun w p => ?_⟩
  fin_cases w
  · simpa using hc p
  · change F 1 p = -(((-c : ℝ) : ℂ) *
        ((if (1 : Fin 2) = 0 then (p.1 : ℂ) else -(p.1 : ℂ)) + Complex.I * p.2))
    rw [hexchange, hc]
    simp [map_mul, Complex.conj_I] <;> ring

/-- The radial cutoff is unchanged by the adapted reflection in the
first axis and by exchange of the two axes. -/
theorem adaptedInfraredCutoff_axisReflections
    (D : AdaptedInfraredCutoffData) (k : ℕ) (p : ℝ × ℝ) :
    adaptedInfraredCutoff D k (D.A.symm (p.1, -p.2)) =
      adaptedInfraredCutoff D k (D.A.symm p) ∧
    adaptedInfraredCutoff D k (D.A.symm (p.2, p.1)) =
      adaptedInfraredCutoff D k (D.A.symm p) := by
  constructor <;> simp only [adaptedInfraredCutoff, map_smul, D.A.apply_symm_apply] <;>
    apply D.shell.chi_radial <;>
    unfold momentumNorm <;>
    congr 1 <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- The absorbed reference shell satisfies the adapted reflections in
the plus flavor. The reflection exchanging axes inverts the Dirac
phase, as a covariance is the inverse of the quadratic symbol. -/
theorem criticalAbsorbedReferenceShell_axisReflections
    (D : AdaptedInfraredCutoffData) (k : ℕ) (Z z : ℝ) (p : ℝ × ℝ) :
    let g := fun q => criticalAbsorbedShell D k Z z true 0 (D.A.symm q)
    g (p.1, -p.2) = conj (g p) ∧
    g (p.2, p.1) = (-Complex.I) * conj (g p) := by
  intro g
  have hχ := adaptedInfraredCutoff_axisReflections D k p
  have hχ' := adaptedInfraredCutoff_axisReflections D (k + 1) p
  have h (q : ℝ × ℝ) :
      g q = (1 + (z : ℂ)) * ((adaptedInfraredShellCutoff D k (D.A.symm q) : ℂ) /
        ((1 + (z : ℂ) * (adaptedInfraredCutoff D k (D.A.symm q) : ℂ)) *
          ((q.1 : ℂ) + Complex.I * q.2))) := by
    simp only [g, criticalAbsorbedShell, jetWickAdaptedRunningMultiplier, ite_true,
      D.linear_plus_coordinates, D.A.apply_symm_apply]
  constructor
  · simp only [h, adaptedInfraredShellCutoff, hχ.1, hχ'.1, map_add, map_mul, map_div₀,
      map_one, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
      neg_mul, mul_neg]
  · simp only [h, adaptedInfraredShellCutoff, hχ.2, hχ'.2, map_add, map_mul, map_div₀,
      map_one, Complex.conj_ofReal, Complex.conj_I]
    have hden : (p.2 : ℂ) + Complex.I * (p.1 : ℂ) =
        Complex.I * ((p.1 : ℂ) + -Complex.I * (p.2 : ℂ)) := by
      calc
        _ = Complex.I * (p.1 : ℂ) - (Complex.I * Complex.I) * (p.2 : ℂ) := by
          rw [Complex.I_mul_I]
          ring
        _ = _ := by ring
    rw [hden]
    simp only [div_eq_mul_inv, mul_inv_rev, Complex.inv_I]
    ring

/-- The exact unrescaled pure reference output satisfies the real
history identities, including reality of its ordered quartic coefficient. -/
theorem criticalReferenceOutputAction_localPart_real
    (D : AdaptedInfraredCutoffData) (initial : Fin 2 → (ℝ × ℝ) → ℂ)
    (hi : ∀ w q, initial (criticalFermiExchange w) (-q) = conj (initial w q))
    (l z : ℕ → ℝ) (j : ℕ) :
    CriticalLocalCoefficientsReal (criticalReferenceOutputAction D initial l z j).localPart := by
  let H := criticalPureReferenceHistory l z
  let g := criticalCausalShells D initial z (criticalCumulativeNormalization z) true
  let s := infraredScale D.shell j
  let T := JetKernel.localize D.shell.p s (H.localCoefficients j)
  let R := sourceRGRemainder s (sourceRGIntegratedKernel D g H (JetKernel.zero D.shell.p) j)
  have hloc (k : ℕ) : CriticalLocalCoefficientsReal (H.localCoefficients k) :=
    ⟨fun _ => by simp [H, criticalPureReferenceHistory],
      fun _ _ => by simp [H, criticalPureReferenceHistory], Complex.conj_ofReal _⟩
  have hζ (k : ℕ) : ∃ r : ℝ, H.normalization k = (r : ℂ) :=
    ⟨1 + z (k + 1), by simp [H, criticalPureReferenceHistory]⟩
  have hzero : (JetKernel.zero D.shell.p).PhysicalReal := by
    intro n a x
    simp [JetKernel.zero]
  have hg := criticalCausalShells_reflect D initial hi z (criticalCumulativeNormalization z) true
  have hT := JetKernel.localize_physicalReal D.shell.p s (H.localCoefficients j) (hloc j)
  have hR : R.PhysicalReal := sourceRGRemainder_physicalReal s
    (sourceRGIntegratedKernel_physicalReal D g H _ hzero hloc hζ hg j)
  have hV : (T.add R).PhysicalReal := by
    intro n a x
    change T.value n (criticalJetLegExchange ∘ a) x + R.value n (criticalJetLegExchange ∘ a) x =
      conj (T.value n a x + R.value n a x)
    rw [hT n a x, hR n a x, map_add]
  exact (sourceRGGaussianStep_physicalReal_of_reflect D j g (hg j) _ hV).localReadout _

/-- The adapted linear form of the class's quadratic slope. It evaluates
the slope in the original lattice coordinates after undoing the chart. -/
@[expose] noncomputable def criticalReferenceAdaptedSlope
    (D : AdaptedInfraredCutoffData) (j : ℕ) (U : SourceRGAction D (j + 1))
    (w : Fin 2) : (ℝ × ℝ) →ₗ[ℝ] ℂ :=
  (((LinearMap.fst ℝ ℝ ℝ).smulRight (U.localPart.slope w 0)) +
    ((LinearMap.snd ℝ ℝ ℝ).smulRight (U.localPart.slope w 1))).comp D.A.symm.toLinearMap

/-- The two adapted reflections together with flavor conjugation
identify the scalar in every coordinate of the local slope. -/
theorem criticalReferenceAction_slope_eq_of_reflections
    (D : AdaptedInfraredCutoffData) (j : ℕ) (U : SourceRGAction D (j + 1))
    (hreal : CriticalLocalCoefficientsReal U.localPart)
    (hflip : ∀ p : ℝ × ℝ, criticalReferenceAdaptedSlope D j U 0 (p.1, -p.2) =
      conj (criticalReferenceAdaptedSlope D j U 0 p))
    (hswap : ∀ p : ℝ × ℝ, criticalReferenceAdaptedSlope D j U 0 (p.2, p.1) =
      Complex.I * conj (criticalReferenceAdaptedSlope D j U 0 p)) :
    ∀ w a, U.localPart.slope w a =
      (criticalReferenceActionScalar D j U : ℂ) * linearDispersion D.shell w (jetMomentumBasis a) := by
  let F := criticalReferenceAdaptedSlope D j U
  have hex (p : ℝ × ℝ) : F 1 p = -conj (F 0 p) := by
    have h (a : Fin 2) : U.localPart.slope 1 a = -conj (U.localPart.slope 0 a) :=
      hreal.2.1 0 a
    simp only [F, criticalReferenceAdaptedSlope, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.smulRight_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      h, map_add, RCLike.conj_smul, smul_neg]
    abel
  obtain ⟨z, hz⟩ := referenceLinearJets_eq_common_scalar_of_reflections F hflip hswap hex
  let c : ℝ := -z
  have he (w a : Fin 2) : F w (D.A (jetMomentumBasis a)) = U.localPart.slope w a := by
    fin_cases a <;> simp [F, criticalReferenceAdaptedSlope, jetMomentumBasis]
  have hL (w : Fin 2) (q : ℝ × ℝ) : linearDispersion D.shell w q =
      (if w = 0 then ((D.A q).1 : ℂ) else -((D.A q).1 : ℂ)) + Complex.I * (D.A q).2 := by
    fin_cases w
    · simpa using D.linear_plus_coordinates q
    · change linearDispersion D.shell 1 q =
        (if (1 : Fin 2) = 0 then ((D.A q).1 : ℂ) else -((D.A q).1 : ℂ)) + Complex.I * (D.A q).2
      rw [D.linear_minus_reflection, D.linear_plus_coordinates]
      change -conj (((D.A q).1 : ℂ) + Complex.I * (D.A q).2) = _
      simp [Complex.conj_I] <;> ring
  have hs (w a : Fin 2) : U.localPart.slope w a =
      (c : ℂ) * linearDispersion D.shell w (jetMomentumBasis a) := by
    rw [← he, hz, hL, show (c : ℂ) = -(z : ℂ) from Complex.ofReal_neg z, neg_mul]
  have hr : criticalReferenceActionScalar D j U = c := by
    obtain ⟨K, rfl⟩ := Quotient.exists_rep U
    exact criticalReferenceScalarReadout_eq_of_scalarJet D j K c (hs 0 0)
  rw [hr]
  exact hs

end TiltedIsing.Impl.RG
