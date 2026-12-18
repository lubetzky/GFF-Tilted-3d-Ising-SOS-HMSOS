-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceTaylor
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Cofinal exhaustion of the moving first-step marked coefficients -/

public section

namespace TiltedIsing.Impl.RG

open Filter Grassmann Lozenge Topology
open scoped BigOperators Classical

variable [LinearOrder FieldOccurrence]
variable {ι : Type*} {C : FirstStepFamilyConstants}
variable {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
variable {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}

/-- The signed marked Taylor coefficient on a finite input window.
Every complete transformed input vertex is restricted to the window.
The output support retains the sign and the site convention of
`movingFirstStepBulkKernel` (Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; Theorem 5.13 [`thm:bulk-first-step`]). -/
@[expose] noncomputable def movingFirstStepMarkedWindowCoefficient
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) (S : Finset FieldOccurrence)
    (m : CoefficientRgFirstStepPlanarMultiIndex) (window : Finset HexVertex) : ℂ :=
  if m = 0 ∨ ¬ FirstTreePhysicalSupport S then 0 else
    initialEndpoint_supportSign sites S *
      ∑' i : FirstTreeInputTupleIndex FirstSourceCombinedInput,
        if ∀ v, firstTreePatchSupport (firstSourceCombinedData L T (i.2 v)).2.2 ⊆ window then
          movingSourceTupleTaylor Q K.weights m i *
            (monomialBasis (firstTreeSupportWindowSize sites S)).coord
              (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S)
              (movingFirstSourceUnitTerm L T K y
                (firstTreeWindowSite sites (firstTreeSupportWindowSize sites S)) i)
        else 0

/-- At a nonzero multi-index, the physical window coefficients converge
to the tied moving bulk coefficient. A constant source on the finite
support of the multi-index makes its monomial nonzero, so the
moving double series gives absolute summability of this exact tuple
row. Each fixed tuple is eventually present under exhaustion
(Theorem 5.13 [`thm:bulk-first-step`]; Theorem 5.15 [`thm:torus-first-step`]; Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem movingFirstStepMarkedWindowCoefficient_tendsto_of_doubleSummable
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) {R : ℝ} (hR : 0 < R)
    (S : Finset FieldOccurrence) (m : CoefficientRgFirstStepPlanarMultiIndex)
    (hm : m ≠ 0) (hsum : MovingFirstStepSourceDoubleSummable Q K L T sites y R m.support) :
    Tendsto (movingFirstStepMarkedWindowCoefficient Q K L T sites y S m) atTop
      (𝓝 (movingFirstStepBulkKernel Q K L T sites y S m)) := by
  classical
  by_cases hS : FirstTreePhysicalSupport S
  · let d := firstTreeSupportWindowSize sites S
    let X (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) : ℂ :=
      (monomialBasis d).coord (firstTreeWindowLabels sites d S)
        (movingFirstSourceUnitTerm L T K y (firstTreeWindowSite sites d) i)
    let row (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) : ℂ :=
      movingSourceTupleTaylor Q K.weights m i * X i
    let A : m.support → ℂ := fun _ => ((R / 2 : ℝ) : ℂ)
    let u := mvMonomialValue (movingSourceExtend m.support A) m
    have hA (e : m.support) : ‖A e‖ < R := by
      rw [show A e = ((R / 2 : ℝ) : ℂ) from rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (half_pos hR)]
      exact half_lt_self hR
    have hu : u ≠ 0 := by
      unfold u mvMonomialValue Finsupp.prod
      apply Finset.prod_ne_zero_iff.mpr
      intro e he
      change movingSourceExtend m.support A e ^ m e ≠ 0
      rw [show movingSourceExtend m.support A e = A ⟨e, he⟩ by
        simp only [movingSourceExtend, dite_eq_left he]]
      apply pow_ne_zero
      change ((R / 2 : ℝ) : ℂ) ≠ 0
      exact_mod_cast (half_pos hR).ne'
    have hmonomial :=
      ((hsum A hA S hS).prod_symm.prod_factor m).mul_right u⁻¹
    have hrow : Summable row := by
      apply hmonomial.congr
      intro i
      change movingSourceDoubleTerm Q K L T sites y m.support A S (i, m) * u⁻¹ = row i
      simp only [movingSourceDoubleTerm, hm, ↓reduceIte]
      change movingSourceTupleTaylor Q K.weights m i * u * X i * u⁻¹ =
        movingSourceTupleTaylor Q K.weights m i * X i
      calc
        movingSourceTupleTaylor Q K.weights m i * u * X i * u⁻¹ =
            (movingSourceTupleTaylor Q K.weights m i * X i) * (u * u⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hu, mul_one]
    let fits (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) (window : Finset HexVertex) :=
      ∀ v, firstTreePatchSupport (firstSourceCombinedData L T (i.2 v)).2.2 ⊆ window
    let restricted (window : Finset HexVertex) (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :
        ℂ := if fits i window then row i else 0
    have hterm (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :
        Tendsto (fun window => restricted window i) atTop (𝓝 (row i)) := by
      let support := (Finset.univ : Finset (Fin (i.1 + 1))).biUnion
        (fun v => firstTreePatchSupport (firstSourceCombinedData L T (i.2 v)).2.2)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop support] with window hwindow
      have hw : fits i window := fun v hv hh =>
        hwindow (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hh⟩)
      exact (ite_eq_left hw).symm
    have hlim := tendsto_tsum_of_dominated_convergence hrow.norm hterm
      (Eventually.of_forall fun window i => by
        change ‖if fits i window then row i else 0‖ ≤ ‖row i‖
        split <;> simp)
    change Tendsto (fun window => movingFirstStepMarkedWindowCoefficient Q K L T sites y S m window)
      atTop (𝓝 (movingFirstStepBulkKernel Q K L T sites y S m))
    simpa only [movingFirstStepMarkedWindowCoefficient, movingFirstStepBulkKernel,
      hm, hS, not_true_eq_false, or_self, ↓reduceIte, restricted, fits, row, X, d] using
      hlim.const_mul (initialEndpoint_supportSign sites S)
  · change Tendsto (fun window => movingFirstStepMarkedWindowCoefficient Q K L T sites y S m window)
      atTop (𝓝 (movingFirstStepBulkKernel Q K L T sites y S m))
    simpa only [movingFirstStepMarkedWindowCoefficient, movingFirstStepBulkKernel,
      hm, hS, not_false_eq_true, or_true, ↓reduceIte] using
      (tendsto_const_nhds (f := (atTop : Filter (Finset HexVertex))) (x := (0 : ℂ)))

/-! ## Statement

* The dispersion, first-step family member, weight and slice stay
  fixed throughout the exhaustion. All vertex supports of a tuple
  must lie in the input window.
* The theorem follows the nonzero source multiplicity coefficient,
  including the field-free output support. At a nonphysical output
  support both coefficients are zero.
* The conclusion uses `atTop` for window inclusion, hence also
  holds after composition with any cofinal window family.
  A uniform bound on the support-and-multiplicity sum is a
  separate estimate.
-/

end TiltedIsing.Impl.RG
