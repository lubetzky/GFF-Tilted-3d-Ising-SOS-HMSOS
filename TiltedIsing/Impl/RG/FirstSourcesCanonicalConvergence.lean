-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesCombinedConvergence
import Mathlib.Tactic

/-! # Canonical interaction and free sources converge together

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. The source profiles multiply the original paired
vertices inside the actual normalized Berezin cumulants. Every input
vertex is restricted to the input window, and every external coefficient,
including the empty one, is summed absolutely.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge Dimers Grassmann

/-- The actual combined coefficient agrees with its literal paid
envelope on both summands of the physical input carrier. -/
theorem firstSourceFinitePaidActivity_eq
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (d b c : ℝ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (twist : Fin 3 → ℂ) (J : Finset FirstSourceEdge)
    (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ) :
    firstSourceFinitePaidActivity Q L T D ζ d b c W B twist J A Afree =
      fun p => ENNReal.ofReal (firstTreePaddedPatchEnvelope
        (firstSourceCombinedData L T (firstSourceFiniteInputMap J p)).2.2 D ζ d b c
        (firstSourceCombinedCoefficient Q D.weights twist A J Afree (firstSourceFiniteInputMap J p)) W B) := by
  funext p
  cases p with
  | inl p => rfl
  | inr e =>
      simp [firstSourceFinitePaidActivity,firstSourceCombinedData,firstSourceFiniteInputMap,
        firstSourceCombinedCoefficient,e.property]

/-- Uniform absolute convergence of the actual canonical mixed-source
cumulant series on a fixed positive source polydisc. The bound has one
input-volume factor, also for the constant external monomial. No
smallness, summability, determinant, or tree criterion is a premise.
The only external hypotheses are the honeycomb-parity and free-liquid inputs.
-/
theorem firstSourceCanonicalWindow_converges_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ζ : FirstParametersProfile) (c : ℝ) (hc : 0 ≤ c) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      ∀ (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ)
        (Afree : FirstSourceEdge → ℂ),
      (∀ e, ‖A e‖ ≤ ρ₀) → (∀ e ∈ J, ‖Afree e‖ ≤ ρ₀) →
      ∀ (dout : ℕ) (site : Fin dout → ℤ × ℤ), Function.Injective site →
      ∀ window : Finset HexVertex,
      let X := firstSourceCombinedWindowCoefficient L T D ζ.toFun d c site
        (firstSourceFiniteInputMap J)
        (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) window
      (∑' i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J),
        ∑ U : Finset (Fin (2*dout)), ENNReal.ofReal ‖X i U‖) ≤ (window.card : ℝ≥0∞)*C ∧
      ∀ U : Finset (Fin (2*dout)), Summable (fun i => ‖X i U‖) ∧
        HasSum (fun i => X i U) (∑' i, X i U) := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hcriterion⟩ :=
    firstSourceCombinedCriterion_of_externalInputs hexistence hparity w F ζ c hc
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨W,B,hgram,hs,L,T,a,ρ₀,ha,hρ₀,hρ₁,C,hC,hseries⟩ := hcriterion D hw hD hprofile
  refine ⟨L,T,ρ₀,hρ₀,hρ₁,C,hC,?_⟩
  filter_upwards [hseries] with β hβseries
  intro hβ ξ hξ Q twist htwist J A Afree hA hAfree dout site hinj window
  obtain ⟨hdet,hroot⟩ := hβseries hβ ξ hξ Q twist htwist
  have hcc : c ≤ 2*Real.exp 1*c := by
    have := Real.add_one_le_exp (1 : ℝ)
    nlinarith
  apply firstSourceCombinedWindow_perVolume_of_rooted L T D ζ.toFun d (2*a) b c
    (2*Real.exp 1*c) (by positivity) hb.le hc hcc site hinj (firstSourceFiniteInputMap J)
    (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J)
    (3*(1+fatPatternGramConstant w)) u W B hgram _ hs _ C hC _ window
  · intro p
    exact firstSourceCombinedCoefficient_active_det Q L T D.weights twist A J Afree
      hdet (firstSourceFiniteInputMap J p)
  · intro p
    cases p with
    | inl p =>
        change (firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2).Nonempty
        rw [firstTreeCanonicalInputData_support]
        exact firstTreeCanonicalInputSupport_nonempty p
    | inr e =>
        change (firstTreePatchSupport (firstSourceFreePatch e.val)).Nonempty
        rw [firstSourceFreePatch_support]
        exact Finset.Nonempty.image ⟨blackVertex e.val.1,by simp [firstSourceFreeSupport]⟩ _
  · intro root
    simpa only [firstSourceFinitePaidActivity_eq,Function.comp_def] using hroot J A Afree hA hAfree root

end TiltedIsing.Impl.RG
