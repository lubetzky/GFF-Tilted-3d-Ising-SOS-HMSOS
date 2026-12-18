-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesBareInputs
public import TiltedIsing.Impl.RG.FirstSourcesMixedJoint
import all Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-! # Joint analyticity of the actual canonical mixed-source series

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. The source dimension and all source locations are
quantified after the radius. Pure free vertices remain inside the same
Gaussian cumulants and retain their positive Taylor gain.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators Topology ENNReal NNReal
namespace TiltedIsing.Impl.RG
open Lozenge Dimers Grassmann

/-- The canonical positive source envelope pays the operator norm of
each original source form, with no factor depending on dimension. -/
theorem firstSourceInputLinearForm_majorant_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : (HexVertex × HexVertex) → E →L[ℂ] ℂ)
    (Afree : FirstSourceEdge → E →L[ℂ] ℂ)
    (hA : ∀ e, ‖A e‖ ≤ 1) (hf : ∀ e, ‖Afree e‖ ≤ 1)
    (R : ℝ) (hR : 0 ≤ R) (p : FirstSourceCombinedInput) :
    (if firstSourceIsPure p then Real.exp (R*‖firstSourceInputLinearForm A Afree p‖)-1
      else Real.exp (R*‖firstSourceInputLinearForm A Afree p‖)) ≤
        firstSourceInputMajorant R p := by
  cases p with
  | inl p =>
      simp only [firstSourceIsPure,ite_false,firstSourceInputMajorant]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (firstSourceInputLinearForm_norm_le A Afree hA hf (.inl p)) hR)
  | inr e =>
      simp only [firstSourceIsPure,ite_true,firstSourceInputMajorant,firstSourceInputLinearForm]
      exact sub_le_sub_right (Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_left (hf e) hR).trans_eq (mul_one R))) 1

set_option backward.isDefEq.respectTransparency false in
/-- The entire actual combined canonical cumulant series is jointly
analytic on a fixed positive source polydisc. Coordinate projections
on any finite sup-norm source space satisfy the hypotheses, so neither
the source dimension nor its locations affect the radius. All output
coefficients, including the empty set, are included. External
hypotheses are exactly the honeycomb-parity and free-liquid inputs.
-/
theorem firstSourceCanonicalWindow_jointAnalytic_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ζ : FirstParametersProfile) (c : ℝ) (hc : 0 ≤ c) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      ∀ (J : Finset FirstSourceEdge) (dout : ℕ) (site : Fin dout → ℤ × ℤ),
      Function.Injective site → ∀ (window : Finset HexVertex) (V : Finset (Fin (2*dout))),
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E],
      ∀ (A : (HexVertex × HexVertex) → E →L[ℂ] ℂ) (Afree : FirstSourceEdge → E →L[ℂ] ℂ),
      (∀ e, ‖A e‖ ≤ 1) → (∀ e, ‖Afree e‖ ≤ 1) →
      AnalyticOnNhd ℂ (fun y => ∑' i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J),
        firstSourceCombinedWindowCoefficient L T D ζ.toFun d c site (firstSourceFiniteInputMap J)
          (firstSourceCombinedCoefficient Q D.weights twist (fun e => A e y) J
            (fun e => Afree e y) ∘ firstSourceFiniteInputMap J) window i V) (Metric.ball 0 R) := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hconvergence⟩ :=
    firstSourceCanonicalWindow_converges_of_externalInputs hexistence hparity w F ζ c hc
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨L,T,R,hR,hR₁,C,hC,hseries⟩ := hconvergence D hw hD hprofile
  refine ⟨L,T,R,hR,hR₁,?_⟩
  filter_upwards [hseries] with β hβseries
  intro hβ ξ hξ Q twist htwist J dout site hinj window V E _ _ A Afree hA hfree
  let I := FirstTreeInputTupleIndex (FirstSourceFiniteInput J)
  let input := firstSourceFiniteInputMap J
  let m := fun i : I => i.1+1
  let l := fun (i : I) (v : Fin (m i)) => firstSourceInputLinearForm A Afree (input (i.2 v))
  let pure := fun (i : I) (v : Fin (m i)) => firstSourceIsPure (input (i.2 v))
  let X := fun i : I => firstSourceCombinedWindowCoefficient L T D ζ.toFun d c site input
    (firstSourceBareCoefficient Q D.weights twist J ∘ input) window i V
  have hRb : ‖(R : ℂ)‖ ≤ R := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  have hs := (hβseries hβ ξ hξ Q twist htwist J (fun _ => (R : ℂ)) (fun _ => (R : ℂ))
    (fun _ => hRb) (fun _ _ => hRb) dout site hinj window).2 V
  have hmoment : Summable (fun i : I => ‖X i‖ * ∏ v,
      if pure i v then Real.exp (R*‖l i v‖)-1 else Real.exp (R*‖l i v‖)) := by
    apply hs.1.of_nonneg_of_le
    · intro i
      apply mul_nonneg (norm_nonneg _)
      apply Finset.prod_nonneg
      intro v hv
      split_ifs
      · exact sub_nonneg.mpr (Real.one_le_exp (by positivity))
      · exact (Real.exp_pos _).le
    · intro i
      rw [firstSourceWindow_constant_norm Q L T D ζ.toFun d c R hR.le site twist J window i V]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Finset.prod_le_prod₀
      · intro v hv
        split_ifs
        · exact sub_nonneg.mpr (Real.one_le_exp (by positivity))
        · exact (Real.exp_pos _).le
      · intro v hv
        exact firstSourceInputLinearForm_majorant_le A Afree hA hfree R hR.le _
  have hh := firstSourceMixedJoint_analytic_of_envelope m l pure X ⟨R,hR.le⟩ hR hmoment
  have hspace : (NormedField.toNormedSpace : NormedSpace ℂ ℂ) =
      (CommCStarAlgebra.toNonUnitalCommCStarAlgebra ℂ).toNonUnitalCStarAlgebra.toNormedSpace := by
    ext z w <;> rfl
  rw [hspace] at hh
  have heq (i : I) (y : E) :
      firstSourceCombinedWindowCoefficient L T D ζ.toFun d c site input
        (firstSourceCombinedCoefficient Q D.weights twist (fun e => A e y) J
          (fun e => Afree e y) ∘ input) window i V = firstSourceMixedJointTerm m l pure X i y := by
    rw [firstSourceWindow_eq_bare_factors]
    rw [mul_comm]
    change X i * (∏ v, firstSourceInputFactor (fun e => A e y) (fun e => Afree e y)
      (input (i.2 v))) = X i * (∏ v, if pure i v then Complex.exp (l i v y)-1 else Complex.exp (l i v y))
    congr 1
    apply Finset.prod_congr rfl
    intro v hv
    exact firstSourceInputFactor_linear A Afree _ y
  intro y hy
  have hy' : y ∈ Metric.ball (0 : E) ((⟨R,hR.le⟩ : ℝ≥0) : ℝ) := by
    simpa only [NNReal.coe_mk] using hy
  have hanalytic := hh y hy'
  simpa only [← heq,I,input] using hanalytic

end TiltedIsing.Impl.RG
