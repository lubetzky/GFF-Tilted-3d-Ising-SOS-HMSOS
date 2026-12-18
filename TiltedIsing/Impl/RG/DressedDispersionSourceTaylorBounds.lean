-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionShellDerivation
public import TiltedIsing.Impl.RG.InfraredCovarianceTaylorRemainder

import Mathlib.Tactic

/-!
# Uniform local bounds for the source-defined dressed dispersion

The local dressed formula and the bare Gevrey-two bound give one common quadratic error for all
parameters in the source ball. Combined with the chart's uniformly invertible linearization,
this yields a common simple-zero neighborhood (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Filter
open scoped Topology ContDiff

private theorem momentumNorm_le_two_productNorm_sourceTaylor (q : ℝ × ℝ) :
    momentumNorm q ≤ 2 * ‖q‖ := by
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
  calc
    momentumNorm q ≤ Real.sqrt 2 * ‖q‖ := momentumNorm_le_sqrt_two_mul_productNorm q
    _ ≤ 2 * ‖q‖ := mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _)

private theorem momentumNorm_neg_sourceTaylor (q : ℝ × ℝ) :
    momentumNorm (-q) = momentumNorm q := by
  simp [momentumNorm]

/-- A common quadratic Taylor error for the physical plus branch, derived from the bare Gevrey
bound and the exact local formula (§5.4.3 [`sec:physical-matching`]). -/
theorem DressedDispersionSourceFamilySmall.plus_uniformQuadraticRemainder
    (F : DressedDispersionSourceFamilySmall) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ q : ℝ × ℝ,
        momentumNorm q < r →
          ‖physicalDressedDispersion
              (dressedDispersionSourceFamilySetup F.toSourceFamily y)
              (physicalDispersionPlusCenter
                (dressedDispersionSourceFamilySetup F.toSourceFamily y) + q) -
            physicalDispersionLinearPlusCLM
              (dressedDispersionSourceFamilySetup F.toSourceFamily y) q‖ ≤
            C * momentumNorm q ^ 2 := by
  rcases F.source.bareMomentumGevreyTwo with ⟨hμsmooth, ⟨A, R, hA, hR, hμbound⟩⟩
  let C : ℝ := A * R ^ 2 * (Nat.factorial 2 : ℝ) ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hCderiv : ∀ k,
      ‖iteratedFDeriv ℝ 2
        (fun k : ℝ × ℝ => F.source.chart.D.μ (physicalPlaneToComplex k)) k‖ ≤ C := by
    intro k
    simpa [C] using hμbound 2 k
  let r : ℝ := min 1
    (F.s₀.1 / (4 * (dressedSourceChartControl F.source).matrixBound))
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min (by norm_num) (div_pos F.s₀.property
      (mul_pos (by norm_num) (dressedSourceChartControl F.source).matrixBound_pos))
  refine ⟨C, r, hC, hr, ?_⟩
  intro y q hq
  let P := dressedDispersionSourceFamilySetup F.toSourceFamily y
  let c := physicalDispersionPlusCenter P
  let J := physicalDispersionJetPlusLinearCLM P
  let L := physicalDispersionLinearPlusCLM P
  let G : ℝ × ℝ → ℂ := fun z => P.mu (c + z) - physicalDispersionJetPlus P z
  have hPmu : IsGevreyTwo P.mu := by
    simpa [P, dressedDispersionSourceFamilySetup, dressedSourceSetupAt,
      DressedDispersionSourceFamilySmall.toSourceFamily] using
      F.source.bareMomentumGevreyTwo
  have hbase : P.mu c = (P.s0.1 : ℂ) * P.y.1 := by
    let I := physicalParameterLocalInverseData P.D P.p0 P.hp0
    have hV : (P.s0.1 : ℂ) * P.y.1 ∈ I.V := P.yInChart
    have hcoord : physicalPlaneToComplex c = physicalDispersionPlusPoint P := by
      simp [c, P, physicalDispersionPlusCenter, physicalDispersionPoint,
        physicalDispersionPlusPoint, physicalPlaneToComplex, Complex.equivRealProd]
    rw [P.mu_eq, hcoord]
    exact I.rightInverse _ hV
  have hlocal : (fun k : ℝ × ℝ => physicalDressedDispersion P k) =ᶠ[nhds c]
      fun k => G (k - c) := by
    have hrhalf : 0 < r / 2 := by positivity
    filter_upwards [Metric.ball_mem_nhds c hrhalf] with k hk
    let z := k - c
    have hnorm : ‖z‖ < r / 2 := by
      simpa [z, Metric.mem_ball, dist_eq_norm] using hk
    have hz : momentumNorm z < r := by
      have hle := momentumNorm_le_two_productNorm_sourceTaylor z
      dsimp [r] at *
      nlinarith
    have hformula := F.plus_localFormula y z hz
    have hkc : c + z = k := by simp [z]
    simpa [P, c, G, z, hkc] using hformula
  have hphys : HasFDerivAt (fun k : ℝ × ℝ => physicalDressedDispersion P k) L c := by
    simpa [P, c, L] using F.plus_hasFDerivAt y
  have htranslated : HasFDerivAt (fun k : ℝ × ℝ => G (k - c)) L c :=
    hphys.congr_of_eventuallyEq hlocal.symm
  have hadd : HasFDerivAt (fun z : ℝ × ℝ => c + z)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
    simpa using (hasFDerivAt_id (0 : ℝ × ℝ)).const_add c
  have hGphys : HasFDerivAt G L 0 := by
    have htranslated0 : HasFDerivAt (fun k : ℝ × ℝ => G (k - c)) L (c + 0) := by
      simpa using htranslated
    have h := htranslated0.comp 0 hadd
    simpa [G, Function.comp_def] using h
  have hmu0 : HasFDerivAt (fun z : ℝ × ℝ => P.mu (c + z))
      (fderiv ℝ P.mu c) 0 := by
    have hmuAt : HasFDerivAt P.mu (fderiv ℝ P.mu c) c :=
      (hPmu.1.differentiable (by simp) c).hasFDerivAt
    have hmuAt0 : HasFDerivAt P.mu (fderiv ℝ P.mu c) (c + (0 : ℝ × ℝ)) := by
      simpa using hmuAt
    exact (hasFDerivAt_comp_add_left c).2 hmuAt0
  have hjetfun : physicalDispersionJetPlus P = fun z =>
      (P.s0.1 : ℂ) * P.y.1 + J z := by
    funext z
    simp [J, physicalDispersionJetPlusLinearCLM_apply, physicalDispersionJetPlus]
    ring
  have hjet : HasFDerivAt (physicalDispersionJetPlus P) J 0 := by
    have hJ0 : HasFDerivAt (fun z : ℝ × ℝ => J z) J (0 : ℝ × ℝ) := J.hasFDerivAt
    simpa only [hjetfun] using hJ0.const_add ((P.s0.1 : ℂ) * P.y.1)
  have hGbare : HasFDerivAt G ((fderiv ℝ P.mu c) - J) 0 := by
    convert hmu0.sub hjet using 1
  have hlinear : (fderiv ℝ P.mu c) - J = L := hGbare.unique hGphys
  have hlinAt := congrArg (fun M : (ℝ × ℝ) →L[ℝ] ℂ => M q) hlinear
  rw [ContinuousLinearMap.sub_apply] at hlinAt
  have hTaylor : ‖P.mu (c + q) - P.mu c - (fderiv ℝ P.mu c) q‖ ≤
      C * ‖q‖ ^ 2 := by
    exact infrared_quadratic_taylor_bound hPmu.1 C (le_of_lt hC) hCderiv c q
  have herrorEq : G q - L q =
      P.mu (c + q) - P.mu c - (fderiv ℝ P.mu c) q := by
    have hjetAt : physicalDispersionJetPlus P q =
        (P.s0.1 : ℂ) * P.y.1 + J q := congrFun hjetfun q
    dsimp [G]
    rw [hjetAt, hbase]
    linear_combination hlinAt
  have hformula := F.plus_localFormula y q hq
  have hlocalError : physicalDressedDispersion P (c + q) - L q =
      G q - L q := by
    simpa [P, c, L, G] using congrArg (fun z : ℂ => z - L q) hformula
  rw [hlocalError, herrorEq]
  calc
    ‖P.mu (c + q) - P.mu c - (fderiv ℝ P.mu c) q‖ ≤ C * ‖q‖ ^ 2 := hTaylor
    _ ≤ C * momentumNorm q ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hC)
      exact pow_le_pow_left₀ (norm_nonneg q)
        (momentumProductNorm_le q) 2

/-- One radius and one positive constant give the simple-zero lower bound for the physical
plus branch, uniformly on the source parameter ball (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem DressedDispersionSourceFamilySmall.plus_uniformSimpleZeroLowerBound
    (F : DressedDispersionSourceFamilySmall) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ q : ℝ × ℝ,
        q ∈ Metric.ball (0 : ℝ × ℝ) r →
          c * momentumNorm q ≤
              ‖physicalDressedDispersion
                (dressedDispersionSourceFamilySetup F.toSourceFamily y)
                (physicalDispersionPlusCenter
                  (dressedDispersionSourceFamilySetup F.toSourceFamily y) + q)‖ ∧
            c * momentumNorm q ≤
              ‖physicalDispersionLinearPlus
                (dressedDispersionSourceFamilySetup F.toSourceFamily y) q‖ := by
  obtain ⟨M, r₀, hM, hr₀, hrem⟩ := F.plus_uniformQuadraticRemainder
  obtain ⟨c₀, hc₀, hlinear⟩ := F.plusLinear_uniformLowerBound
  let δ := min r₀ (c₀ / (2 * M))
  let r := δ / 4
  let c := c₀ / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min hr₀ (div_pos hc₀ (mul_pos (by norm_num) hM))
  have hr : 0 < r := by dsimp [r]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨r, c, hr, hc, ?_⟩
  intro y q hq
  have hnorm : ‖q‖ < r := by
    simpa [Metric.mem_ball, dist_zero_right] using hq
  have hmom : momentumNorm q < δ := by
    have hprod := momentumNorm_le_two_productNorm_sourceTaylor q
    dsimp [r] at hnorm
    dsimp [δ, r]
    nlinarith
  have hremq := hrem y q (by exact hmom.trans_le (min_le_left _ _))
  have hL : c₀ * momentumNorm q ≤
      ‖physicalDispersionLinearPlus
        (dressedDispersionSourceFamilySetup F.toSourceFamily y) q‖ := hlinear y q
  have htriangle :
      ‖physicalDispersionLinearPlus
          (dressedDispersionSourceFamilySetup F.toSourceFamily y) q‖ ≤
        ‖physicalDressedDispersion
          (dressedDispersionSourceFamilySetup F.toSourceFamily y)
          (physicalDispersionPlusCenter
            (dressedDispersionSourceFamilySetup F.toSourceFamily y) + q)‖ +
        ‖physicalDressedDispersion
          (dressedDispersionSourceFamilySetup F.toSourceFamily y)
          (physicalDispersionPlusCenter
            (dressedDispersionSourceFamilySetup F.toSourceFamily y) + q) -
          physicalDispersionLinearPlusCLM
            (dressedDispersionSourceFamilySetup F.toSourceFamily y) q‖ := by
    have h := norm_sub_le
      (physicalDressedDispersion
        (dressedDispersionSourceFamilySetup F.toSourceFamily y)
        (physicalDispersionPlusCenter
          (dressedDispersionSourceFamilySetup F.toSourceFamily y) + q))
      (physicalDressedDispersion
        (dressedDispersionSourceFamilySetup F.toSourceFamily y)
        (physicalDispersionPlusCenter
          (dressedDispersionSourceFamilySetup F.toSourceFamily y) + q) -
        physicalDispersionLinearPlusCLM
          (dressedDispersionSourceFamilySetup F.toSourceFamily y) q)
    simpa [sub_sub_cancel, physicalDispersionLinearPlusCLM_apply] using h
  have hcurvature : M * momentumNorm q ^ 2 ≤ c₀ / 2 * momentumNorm q := by
    have hsmall : momentumNorm q ≤ c₀ / (2 * M) := hmom.le.trans (min_le_right _ _)
    calc
      M * momentumNorm q ^ 2 =
          (M * momentumNorm q) * momentumNorm q := by ring
      _ ≤ (M * momentumNorm q) * (c₀ / (2 * M)) :=
        mul_le_mul_of_nonneg_left hsmall
          (mul_nonneg (le_of_lt hM) (momentumNorm_nonneg q))
      _ = c₀ / 2 * momentumNorm q := by field_simp
  refine ⟨?_, ?_⟩
  · have hsum := hL.trans htriangle
    dsimp [c] at ⊢
    nlinarith [momentumNorm_nonneg q, hcurvature, hsum, hremq]
  · dsimp [c]
    nlinarith [hL, momentumNorm_nonneg q, hc₀]

/-- The conjugate minus branch has the same uniform simple-zero bound as the plus branch
(§5.4.3 [`sec:physical-matching`]). -/
theorem DressedDispersionSourceFamilySmall.minus_uniformSimpleZeroLowerBound
    (F : DressedDispersionSourceFamilySmall) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ q : ℝ × ℝ,
        q ∈ Metric.ball (0 : ℝ × ℝ) r →
          c * momentumNorm q ≤
              ‖physicalDressedDispersion
                (dressedDispersionSourceFamilySetup F.toSourceFamily y)
                (physicalDispersionMinusCenter
                  (dressedDispersionSourceFamilySetup F.toSourceFamily y) + q)‖ ∧
            c * momentumNorm q ≤
              ‖physicalDispersionLinearMinus
                (dressedDispersionSourceFamilySetup F.toSourceFamily y) q‖ := by
  obtain ⟨r, c, hr, hc, hplus⟩ := F.plus_uniformSimpleZeroLowerBound
  refine ⟨r, c, hr, hc, ?_⟩
  intro y q hq
  let P := dressedDispersionSourceFamilySetup F.toSourceFamily y
  let cplus := physicalDispersionPlusCenter P
  let cminus := physicalDispersionMinusCenter P
  have hnegBall : -q ∈ Metric.ball (0 : ℝ × ℝ) r := by
    simpa [Metric.mem_ball, dist_zero_right, norm_neg] using hq
  obtain ⟨hDplus, hLplus⟩ := hplus y (-q) hnegBall
  have hcenters : cminus = -cplus := by
    simp [cminus, cplus, P, physicalDispersionPlusCenter, physicalDispersionMinusCenter,
      physicalDispersionPoint, physicalDispersionPlusPoint, Complex.equivRealProd]
  have hpoint : -(cminus + q) = cplus + -q := by
    rw [hcenters]
    calc
      -(-cplus + q) = -q + cplus := by simp [neg_add]
      _ = cplus + -q := add_comm _ _
  have hconj := dressedDispersionSourceFamily_dressedConjugation F.toSourceFamily y
    (cminus + q)
  have hphysical :
      physicalDressedDispersion P (cplus + -q) =
        star (physicalDressedDispersion P (cminus + q)) := by
    simpa [P, hpoint] using hconj
  have hnormPhysical :
      ‖physicalDressedDispersion P (cminus + q)‖ =
        ‖physicalDressedDispersion P (cplus + -q)‖ := by
    have hnorm := congrArg (fun z : ℂ => ‖z‖) hphysical
    simpa [norm_star] using hnorm.symm
  have hlinear : physicalDispersionLinearMinus P q =
      star (physicalDispersionLinearPlus P (-q)) := by
    simp [physicalDispersionLinearMinus, physicalDispersionLinearPlus]
    ring
  refine ⟨?_, ?_⟩
  · calc
      c * momentumNorm q ≤
          ‖physicalDressedDispersion P (cplus + -q)‖ := by
            simpa [P, cplus, momentumNorm_neg_sourceTaylor] using hDplus
      _ = ‖physicalDressedDispersion P (cminus + q)‖ := hnormPhysical.symm
  · rw [hlinear, norm_star]
    simpa [P, momentumNorm_neg_sourceTaylor] using hLplus

end TiltedIsing.Impl.RG

/-!
## Statements

### Uniform quadratic remainder

Verbatim Lean statement:

```lean
theorem DressedDispersionSourceFamilySmall.plus_uniformQuadraticRemainder
    (F : DressedDispersionSourceFamilySmall) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ q : ℝ × ℝ,
        momentumNorm q < r →
          ‖physicalDressedDispersion
              (dressedDispersionSourceFamilySetup F.toSourceFamily y)
              (physicalDispersionPlusCenter
                (dressedDispersionSourceFamilySetup F.toSourceFamily y) + q) -
            physicalDispersionLinearPlusCLM
              (dressedDispersionSourceFamilySetup F.toSourceFamily y) q‖ ≤
            C * momentumNorm q ^ 2
```

* Bare uniform Gevrey bound and Taylor control: `F.source.bareMomentumGevreyTwo`, unfolded as
  `hμsmooth`, `hμbound`, and the common constant `C`.
* Moving source parameter: `y : DressedSourceParameter F.s₀.1 F.bStar`.
* Local displacement: `q : ℝ × ℝ`, restricted by `momentumNorm q < r`.
* Exact local dressed formula: `F.plus_localFormula y q`.
* Physical linearization: `physicalDispersionLinearPlusCLM`.
* Uniform quadratic error conclusion: the displayed norm inequality.

### Uniform plus simple-zero bound

Verbatim Lean statement:

```lean
theorem DressedDispersionSourceFamilySmall.plus_uniformSimpleZeroLowerBound
    (F : DressedDispersionSourceFamilySmall) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ q : ℝ × ℝ,
        q ∈ Metric.ball (0 : ℝ × ℝ) r →
          c * momentumNorm q ≤
              ‖physicalDressedDispersion
                (dressedDispersionSourceFamilySetup F.toSourceFamily y)
                (physicalDispersionPlusCenter
                  (dressedDispersionSourceFamilySetup F.toSourceFamily y) + q)‖ ∧
            c * momentumNorm q ≤
              ‖physicalDispersionLinearPlus
                (dressedDispersionSourceFamilySetup F.toSourceFamily y) q‖
```

* Common nonlinear Taylor radius and constant: the witnesses returned by
  `plus_uniformQuadraticRemainder`.
* Uniform differential lower bound: `F.plusLinear_uniformLowerBound`.
* Moving parameter and local displacement: the two universal quantifiers.
* Source physical plus zero: the evaluation at its center in the first bound.
* Physical differential: `physicalDispersionLinearPlus` in the second bound.
* Common local lower bounds: the final conjunction.

### Uniform minus simple-zero bound

Verbatim Lean statement:

```lean
theorem DressedDispersionSourceFamilySmall.minus_uniformSimpleZeroLowerBound
    (F : DressedDispersionSourceFamilySmall) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ q : ℝ × ℝ,
        q ∈ Metric.ball (0 : ℝ × ℝ) r →
          c * momentumNorm q ≤
              ‖physicalDressedDispersion
                (dressedDispersionSourceFamilySetup F.toSourceFamily y)
                (physicalDispersionMinusCenter
                  (dressedDispersionSourceFamilySetup F.toSourceFamily y) + q)‖ ∧
            c * momentumNorm q ≤
              ‖physicalDispersionLinearMinus
                (dressedDispersionSourceFamilySetup F.toSourceFamily y) q‖
```

* Paired moving centers: `physicalDispersionMinusCenter` and the derived identity
  `c⁻(y)=-c⁺(y)`.
* Bare reality symmetry: `dressedDispersionSourceFamily_dressedConjugation`.
* Moving parameter, displacement, and common local ball: `y`, `q`, and the shared radius `r`.
* Physical minus dispersion and linearization: the two conclusion clauses.
-/

