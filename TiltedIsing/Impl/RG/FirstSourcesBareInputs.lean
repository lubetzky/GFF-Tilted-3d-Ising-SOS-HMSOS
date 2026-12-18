-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesMixedMultipliers
public import TiltedIsing.Impl.RG.FirstSourcesPowerSeries
public import TiltedIsing.Impl.RG.FirstSourcesSizeReserve
import Mathlib.Tactic

/-! # Actual source factors and bare mixed Gaussian coefficients

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. A bare pure vertex includes its original edge weight
and its paired Grassmann fields. It is used only inside the Taylor
expansion; the full source supplies `exp(A)-1` at that vertex.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge Dimers Grassmann

/-- Bare mixed vertex coefficients, before evaluating source factors. -/
noncomputable def firstSourceBareCoefficient
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (twist : Fin 3 → ℂ) (J : Finset FirstSourceEdge) :
    FirstSourceCombinedInput → ℂ
  | .inl p => firstTreeCanonicalInputCoefficient Q w twist p
  | .inr e => if e ∈ J then rgPlanarBerezinEdgeCoefficient w twist
      (blackVertex e.1,whiteVertex (honeycombNeighborCoord e.1 e.2)) else 0

/-- A pure-source flag on the unchanged physical vertex carrier. -/
def firstSourceIsPure : FirstSourceCombinedInput → Bool
  | .inl _ => false
  | .inr _ => true

/-- The original edge count at an interaction vertex, and one at a pure
quadratic vertex. This controls every source linear form uniformly. -/
noncomputable def firstSourceInputSize : FirstSourceCombinedInput → ℕ
  | .inl p => rgPlanarPatternSize p.1
  | .inr _ => 1

/-- Source linear form attached to one actual vertex. -/
noncomputable def firstSourceInputLinearForm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : (HexVertex × HexVertex) → E →L[ℂ] ℂ)
    (Afree : FirstSourceEdge → E →L[ℂ] ℂ) : FirstSourceCombinedInput → E →L[ℂ] ℂ
  | .inl p => ∑ e ∈ rgPlanarPatternEdges p.1, A e
  | .inr e => Afree e

theorem firstSourceInputLinearForm_norm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : (HexVertex × HexVertex) → E →L[ℂ] ℂ)
    (Afree : FirstSourceEdge → E →L[ℂ] ℂ)
    (hA : ∀ e, ‖A e‖ ≤ 1) (hf : ∀ e, ‖Afree e‖ ≤ 1) (p : FirstSourceCombinedInput) :
    ‖firstSourceInputLinearForm A Afree p‖ ≤ (firstSourceInputSize p : ℝ) := by
  cases p with
  | inl p =>
      apply (norm_sum_le _ _).trans
      apply (Finset.sum_le_sum (fun e _ => hA e)).trans_eq
      simp [firstSourceInputSize,rgPlanarPatternEdges_card]
  | inr e => simpa only [firstSourceInputLinearForm,firstSourceInputSize,Nat.cast_one] using hf e

/-- Multilinearity transfers arbitrary vertex factors to every physical
window coefficient, retaining both the support cutoff and the factorial.
-/
theorem firstSourceCombinedWindow_mul_coefficient {P : Type*}
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (input : P → FirstSourceCombinedInput) (coefficient factor : P → ℂ)
    (window : Finset HexVertex) (i : FirstTreeInputTupleIndex P) (U : Finset (Fin (2*d))) :
    firstSourceCombinedWindowCoefficient L T D ζ radius c site input
      (fun p => factor p * coefficient p) window i U =
    (∏ v, factor (i.2 v)) * firstSourceCombinedWindowCoefficient L T D ζ radius c site
      input coefficient window i U := by
  unfold firstSourceCombinedWindowCoefficient
  split_ifs
  · unfold firstSourceCombinedLogCoefficient
    change (monomialBasis d).coord U (firstSourceCombinedCumulant L T D ζ radius c site
      (input ∘ i.2) (fun v => factor (i.2 v)*coefficient (i.2 v))) / _ = _
    rw [firstSourceCombinedCumulant_mul_coefficient,map_smul,smul_eq_mul,mul_div_assoc]
    rfl
  · simp

/-- The original source coefficient is exactly its bare coefficient
times its original exponential or pure exponential-minus-one factor. -/
noncomputable def firstSourceInputFactor
    (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ) :
    FirstSourceCombinedInput → ℂ
  | .inl p => Complex.exp (∑ e ∈ rgPlanarPatternEdges p.1, A e)
  | .inr e => Complex.exp (Afree e)-1

/- The identity holds on the full carrier, including inactive free vertices. -/
theorem firstSourceCombinedCoefficient_eq_bare
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (twist : Fin 3 → ℂ) (J : Finset FirstSourceEdge)
    (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ)
    (p : FirstSourceCombinedInput) :
    firstSourceCombinedCoefficient Q w twist A J Afree p =
      firstSourceInputFactor A Afree p * firstSourceBareCoefficient Q w twist J p := by
  cases p with
  | inl p => simp [firstSourceCombinedCoefficient,firstSourceInputFactor,
      firstSourceBareCoefficient,rgPlanarPatternSourceMultiplier,Complex.exp_sum]
  | inr e =>
      simp only [firstSourceCombinedCoefficient,firstSourceInputFactor,firstSourceBareCoefficient]
      split_ifs <;> simp [firstSourceFreeCoefficient,mul_comm]

/-- Positive exponential envelope at one mixed vertex. -/
noncomputable def firstSourceInputMajorant (R : ℝ) (p : FirstSourceCombinedInput) : ℝ :=
  if firstSourceIsPure p then Real.exp R-1
  else Real.exp (R*(firstSourceInputSize p : ℝ))

theorem firstSourceInputMajorant_nonneg {R : ℝ} (hR : 0 ≤ R) (p : FirstSourceCombinedInput) :
    0 ≤ firstSourceInputMajorant R p := by
  unfold firstSourceInputMajorant
  split_ifs
  · exact sub_nonneg.mpr (Real.one_le_exp hR)
  · exact (Real.exp_pos _).le

theorem firstSourceInputFactor_constant (R : ℝ) (p : FirstSourceCombinedInput) :
    firstSourceInputFactor (fun _ => (R : ℂ)) (fun _ => (R : ℂ)) p =
      (firstSourceInputMajorant R p : ℂ) := by
  cases p with
  | inl p =>
      simp [firstSourceInputFactor,firstSourceInputMajorant,firstSourceIsPure,
        firstSourceInputSize,Finset.sum_const,rgPlanarPatternEdges_card,
        nsmul_eq_mul,Complex.ofReal_exp,Complex.ofReal_mul,mul_comm]
  | inr e =>
      simp [firstSourceInputFactor,firstSourceInputMajorant,firstSourceIsPure,Complex.ofReal_exp]

theorem firstSourceInputFactor_linear {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : (HexVertex × HexVertex) → E →L[ℂ] ℂ)
    (Afree : FirstSourceEdge → E →L[ℂ] ℂ) (p : FirstSourceCombinedInput) (y : E) :
    firstSourceInputFactor (fun e => A e y) (fun e => Afree e y) p =
      if firstSourceIsPure p then Complex.exp (firstSourceInputLinearForm A Afree p y)-1
      else Complex.exp (firstSourceInputLinearForm A Afree p y) := by
  cases p <;> simp [firstSourceInputFactor,firstSourceIsPure,firstSourceInputLinearForm,
    ContinuousLinearMap.sum_apply]

/-- Actual mixed Gaussian coefficients factor into their bare Gaussian
coefficient and original vertex source factors, before resummation. -/
theorem firstSourceWindow_eq_bare_factors
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (twist : Fin 3 → ℂ) (J : Finset FirstSourceEdge)
    (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ)
    (window : Finset HexVertex) (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J))
    (U : Finset (Fin (2*d))) :
    firstSourceCombinedWindowCoefficient L T D ζ radius c site (firstSourceFiniteInputMap J)
      (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) window i U =
    (∏ v, firstSourceInputFactor A Afree (firstSourceFiniteInputMap J (i.2 v))) *
      firstSourceCombinedWindowCoefficient L T D ζ radius c site (firstSourceFiniteInputMap J)
        (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J) window i U := by
  have hc : firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J =
      fun p => firstSourceInputFactor A Afree (firstSourceFiniteInputMap J p) *
        firstSourceBareCoefficient Q D.weights twist J (firstSourceFiniteInputMap J p) := by
    funext p
    exact firstSourceCombinedCoefficient_eq_bare Q D.weights twist J A Afree _
  rw [hc]
  exact firstSourceCombinedWindow_mul_coefficient L T D ζ radius c site _ _ _ window i U

/-- The norm of the positive-source Gaussian coefficient is exactly the
bare coefficient norm times the positive vertex envelope, without an
inequality that could lose a pure-source smallness factor. -/
theorem firstSourceWindow_constant_norm
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c R : ℝ) (hR : 0 ≤ R) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (twist : Fin 3 → ℂ) (J : Finset FirstSourceEdge)
    (window : Finset HexVertex) (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J))
    (U : Finset (Fin (2*d))) :
    ‖firstSourceCombinedWindowCoefficient L T D ζ radius c site (firstSourceFiniteInputMap J)
      (firstSourceCombinedCoefficient Q D.weights twist (fun _ => (R : ℂ)) J
        (fun _ => (R : ℂ)) ∘ firstSourceFiniteInputMap J) window i U‖ =
    ‖firstSourceCombinedWindowCoefficient L T D ζ radius c site (firstSourceFiniteInputMap J)
      (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J) window i U‖ *
      ∏ v, firstSourceInputMajorant R (firstSourceFiniteInputMap J (i.2 v)) := by
  rw [firstSourceWindow_eq_bare_factors,norm_mul,norm_prod]
  simp only [firstSourceInputFactor_constant,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (firstSourceInputMajorant_nonneg hR _)]
  ring

end TiltedIsing.Impl.RG
