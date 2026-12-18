-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesGlobalMarked
public import TiltedIsing.Impl.RG.FirstTreesSourceScaling
import Mathlib.Tactic

/-! # Actual global first-integration kernels and their anchored norm

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Global coefficients are compatible complex source
coefficients, not positive comparison weights. The kernel itself uses
unscaled external fields; every prescribed degree weight is recovered
by the proved scaling identity.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge Dimers Grassmann

theorem firstTreeSourceGlobalCoefficient_scale
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (S : Finset FieldOccurrence) :
    firstTreeSourceGlobalCoefficient Q L T D twist ζ radius c sites i S =
      (c : ℂ)^S.card * firstTreeSourceGlobalCoefficient Q L T D twist ζ radius 1 sites i S := by
  by_cases hp : FirstTreePhysicalSupport S
  · simp only [firstTreeSourceGlobalCoefficient,hp,ite_true,firstTreeSourceWindowCoefficient]
    rw [firstTreeCanonicalSourceSeriesTerm_scale_coordinate]
    have hS := firstTreeWindowLabels_image sites (firstTreeSupportWindowSize sites S) S
      (firstTreePhysicalSupport_subset_window sites S hp)
    have hc := congrArg Finset.card hS
    rw [Finset.card_image_of_injective _ (firstTreeWindowOutput_injective _ _)] at hc
    rw [hc]
  · simp [firstTreeSourceGlobalCoefficient,hp]

/-- The actual first-integration effective kernel is the connected
source cumulant series, with the exact logarithmic symmetry factors.
The norm weight is not an argument of this kernel. -/
noncomputable def firstTreeSourceEffectiveKernel
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) : Finset FieldOccurrence → ℂ :=
  firstTreeEffectiveKernel (firstTreeSourceGlobalCoefficient Q L T D twist ζ radius 1 sites)

/-- The global kernel has the actual summed source coefficient in every
containing finite window. For nonempty supports the node below proves
that both sides are genuinely absolutely convergent. The extensive
constant is treated separately by the per-volume clause. -/
theorem firstTreeSourceEffectiveKernel_eq_window
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ) (S : Finset FieldOccurrence)
    (hS : S ⊆ firstTreeWindowSupport sites n) :
    firstTreeSourceEffectiveKernel Q L T D twist ζ radius sites S =
      ∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeSourceWindowCoefficient Q L T D twist ζ radius 1 sites n i S := by
  apply tsum_congr
  intro i
  exact firstTreeSourceGlobalCoefficient_eq_window Q L T D twist ζ radius 1 sites n i S hS

/-- Finite-window marked bounds imply genuine global source convergence
and the full positive spatial and degree weighted anchored norm. -/
theorem firstTreeSourceEffectiveKernel_bound_of_marked
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (radius : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (a c : {x : ℝ // 0 < x}) (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstTreeCanonicalSourceSeriesTerm Q L T D twist ζ radius c.val (firstTreeWindowSite sites n) i)
          (firstTreeWindowOutput sites n) a.val root) ≤ δ) :
    (∀ x : FieldOccurrence,
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        ∑' S : Finset FieldOccurrence, if x ∈ S then ENNReal.ofReal
          (‖firstTreeSourceGlobalCoefficient Q L T D twist ζ radius 1 sites i S‖ * c.val^S.card *
            Real.exp (a.val*anchoredTreeLength S)) else 0) ≤ δ) ∧
    anchoredKernelNorm (firstTreeSourceEffectiveKernel Q L T D twist ζ radius sites) a c ≤ δ ∧
    ∀ S : Finset FieldOccurrence, S.Nonempty →
      Summable (fun i => ‖firstTreeSourceGlobalCoefficient Q L T D twist ζ radius 1 sites i S‖) ∧
      Summable (fun i => firstTreeSourceGlobalCoefficient Q L T D twist ζ radius 1 sites i S) := by
  have hweight (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence) :
      ‖firstTreeSourceGlobalCoefficient Q L T D twist ζ radius c.val sites i S‖ *
          Real.exp (a.val*anchoredTreeLength S) =
      ‖firstTreeSourceGlobalCoefficient Q L T D twist ζ radius 1 sites i S‖ * c.val^S.card *
          Real.exp (a.val*anchoredTreeLength S) := by
    rw [firstTreeSourceGlobalCoefficient_scale,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos c.property]
    ring
  have habs (x : FieldOccurrence) := firstTreeSourceGlobalCoefficient_absolute_bound
    Q L T D twist ζ radius c.val sites a.val δ hbound x
  simp only [hweight] at habs
  exact ⟨habs,firstTreeEffectiveKernel_norm_le_of_absolute_bound _ a c δ habs,
    firstTreeEffectiveKernel_summable_of_absolute_bound _ a c δ hδ habs⟩

/-- Step 5 of the proof of Proposition 5.12 [`st:first-trees`], for the actual thin/fat coefficients
of any admissible family. Conditional exactly on the honeycomb-parity input
(torus parity signs) and the free-liquid input (free liquid law existence). Parameter choices
precede the cutoff and beta; compatibility with its radius/profile is
explicit. The unweighted global kernel has arbitrarily small anchored
norm for every prescribed degree weight; constants are bounded per input
volume. No envelope, rooted criterion, or extraction assumption is added. -/
theorem firstTreesNode_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ζ : FirstParametersProfile) (c : {x : ℝ // 0 < x}) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x},
      ∀ ε : ℝ, 0 < ε → ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      (∀ sites : ℕ ≃ (ℤ × ℤ),
        (∀ x : FieldOccurrence,
          (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
            ∑' S : Finset FieldOccurrence, if x ∈ S then ENNReal.ofReal
              (‖firstTreeSourceGlobalCoefficient Q L T D twist ζ.toFun d 1 sites i S‖ * c.val^S.card *
                Real.exp (a.val*anchoredTreeLength S)) else 0) ≤ ENNReal.ofReal ε) ∧
        anchoredKernelNorm (firstTreeSourceEffectiveKernel Q L T D twist ζ.toFun d sites) a c ≤
          ENNReal.ofReal ε ∧
        ∀ S : Finset FieldOccurrence, S.Nonempty →
          Summable (fun i => ‖firstTreeSourceGlobalCoefficient Q L T D twist ζ.toFun d 1 sites i S‖) ∧
          Summable (fun i => firstTreeSourceGlobalCoefficient Q L T D twist ζ.toFun d 1 sites i S)) ∧
      (∀ (n : ℕ) (site : Fin n → ℤ × ℤ), Function.Injective site →
        ∀ window : Finset HexVertex,
          (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
            ENNReal.ofReal ‖(monomialBasis n).coord ∅
              (firstTreeCanonicalSourceWindowTerm Q L T D twist ζ.toFun d 1 site window i)‖) ≤
              (window.card : ℝ≥0∞)*ENNReal.ofReal ε) := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hsmall⟩ := firstTreeSourceSeries_small_of_externalInputs
    hexistence hparity w F ζ c.val c.property.le
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨L,T,a,ha,hseries⟩ := hsmall D hw hD hprofile
  refine ⟨L,T,⟨a,ha⟩,?_⟩
  intro ε hε
  let η := min ε (ε/(36*Real.exp (2*a)))
  have hη : 0 < η := lt_min hε (div_pos hε (by positivity))
  have hηε : η ≤ ε := min_le_left _ _
  have hηbound : 2*(ENNReal.ofReal η*(18*ENNReal.ofReal (Real.exp (2*a)))) ≤ ENNReal.ofReal ε := by
    have hh : 2*(η*(18*Real.exp (2*a))) ≤ ε := by
      have hh := min_le_right ε (ε/(36*Real.exp (2*a)))
      change η ≤ ε/(36*Real.exp (2*a)) at hh
      have hh' := (le_div_iff₀ (by positivity : 0 < 36*Real.exp (2*a))).mp hh
      nlinarith
    have he : ENNReal.ofReal (2*(η*(18*Real.exp (2*a)))) =
        2*(ENNReal.ofReal η*(18*ENNReal.ofReal (Real.exp (2*a)))) := by
      simp only [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul hη.le,ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 18)]
      norm_num
    rw [← he]
    exact ENNReal.ofReal_le_ofReal hh
  filter_upwards [hseries η hη] with β hβsmall
  intro hβ ξ hξ Q twist htwist
  refine ⟨?_,?_⟩
  · intro sites
    apply firstTreeSourceEffectiveKernel_bound_of_marked Q L T D twist ζ.toFun d sites
      ⟨a,ha⟩ c (ENNReal.ofReal ε) (by finiteness)
    intro n root
    have hinj : Function.Injective (firstTreeWindowSite sites n) :=
      sites.injective.comp Fin.val_injective
    obtain ⟨hmarked,_,_⟩ := hβsmall hβ ξ hξ Q twist htwist n (firstTreeWindowSite sites n) hinj
    have he : (fun j => ((firstTreeWindowOutput sites n j).1,
        firstTreeOutputCoordinate (firstTreeWindowSite sites n) j)) = firstTreeWindowOutput sites n := by
      funext j
      exact Prod.ext rfl (firstTreeWindowOutput_coordinate sites n j).symm
    have hh := hmarked (fun j => (firstTreeWindowOutput sites n j).1) root
    rw [he] at hh
    exact hh.trans hηbound
  · intro n site hinj window
    obtain ⟨_,hvolume,_⟩ := hβsmall hβ ξ hξ Q twist htwist n site hinj
    have hcoef (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
        (monomialBasis n).coord ∅
          (firstTreeCanonicalSourceWindowTerm Q L T D twist ζ.toFun d 1 site window i) =
        (monomialBasis n).coord ∅
          (firstTreeCanonicalSourceWindowTerm Q L T D twist ζ.toFun d c.val site window i) := by
      unfold firstTreeCanonicalSourceWindowTerm
      split_ifs
      · rw [firstTreeCanonicalSourceSeriesTerm_scale_coordinate Q L T D twist ζ.toFun d c.val site i ∅]
        simp only [Finset.card_empty,pow_zero,one_mul]
      · rfl
    apply le_trans _ ((hvolume window).trans
      (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hηε) (by positivity)))
    apply ENNReal.tsum_le_tsum
    intro i
    rw [hcoef]
    exact Finset.single_le_sum (f := fun U : Finset (Fin (2*n)) => ENNReal.ofReal
      ‖(monomialBasis n).coord U
        (firstTreeCanonicalSourceWindowTerm Q L T D twist ζ.toFun d c.val site window i)‖)
      (fun _ _ => bot_le) (Finset.mem_univ ∅)

end TiltedIsing.Impl.RG
