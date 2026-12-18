-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesAssembly
import Mathlib.Tactic

/-! # The closed zero-radius source endpoint

The proof of Theorem 5.13 [`thm:bulk-first-step`] explicitly includes rho = 0. At this endpoint the
kernel, constant and Gaussian identities remain substantive, while
the analytic statement on the empty open ball is immediate.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The actual rooted Gaussian/source assembly also applies at zero
source radius; every absolute bound and coefficient identity is retained. -/
theorem firstBulkSourcesAt_of_spatialRooted_nonneg
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (D : FirstIntegrationCutoff) (ζ : ℝ × ℝ → ℂ) (d b a u R : ℝ)
    (c : {x : ℝ // 0 < x}) (ha : 0 < a) (hb : 0 < b)
    (hab : 2*a ≤ b) (ha₁ : 2*a ≤ 1) (hR : 0 ≤ R)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D (3*(1+fatPatternGramConstant w)) u W B)
    (hs : Summable (fun z => firstIntegrationSpatialWeight b z *
      ‖firstIntegrationExternalKernel D.weights ζ (2*d) 0 z‖))
    (twist : Fin 3 → ℂ)
    (hdet : ∀ p : FirstTreeCanonicalInput,
      firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0)
    (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hroot : ∀ (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ)
      (Afree : FirstSourceEdge → ℂ), (∀ e, ‖A e‖ ≤ R) → (∀ e ∈ J, ‖Afree e‖ ≤ R) →
      ∀ x, firstTreePatternSeries
        (fun p : FirstSourceFiniteInput J => firstTreePatchSupport
          (firstSourceCombinedData L T (firstSourceFiniteInputMap J p)).2.2)
        (firstSourceCombinedSpatialActivity (firstSourceFiniteInputMap J) L T D ζ d b a c.val
          (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) W B)
        (firstTreeFastEndpointEdges D (2*a)) x ≤ C) :
    FirstSourcesAt Q L T D ζ d c ⟨a,ha⟩ R
      (C+2*(C*(18*ENNReal.ofReal (Real.exp (2*a))))) twist := by
  apply firstSourcesAt_of_supported
  let Cg := 2*(C*(18*ENNReal.ofReal (Real.exp (2*a))))
  let Ct := C+Cg
  have hCg : Cg ≠ ∞ := by dsimp [Cg]; finiteness
  have hCt : Ct ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hC,hCg⟩
  have hC_le : C ≤ Ct := le_add_right le_rfl
  have hCg_le : Cg ≤ Ct := le_add_left le_rfl
  have hwindow (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ)
      (Afree : FirstSourceEdge → ℂ) (hA : ∀ e, ‖A e‖ ≤ R) (hfree : ∀ e ∈ J, ‖Afree e‖ ≤ R)
      (dout : ℕ) (site : Fin dout → ℤ × ℤ) (hinj : Function.Injective site)
      (window : Finset HexVertex) :=
    firstSourceSpatial_window_perVolume_of_rooted (firstSourceFiniteInputMap J)
      (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J)
      L T D ζ d b a c.val ha.le hb.le c.property.le site hinj
      (3*(1+fatPatternGramConstant w)) u W B hgram
      (fun p => firstSourceCombinedCoefficient_active_det Q L T D.weights twist A J Afree
        hdet (firstSourceFiniteInputMap J p)) hs
      (fun p => by
        cases p with
        | inl p =>
          change (firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2).Nonempty
          rw [firstTreeCanonicalInputData_support]
          exact firstTreeCanonicalInputSupport_nonempty p
        | inr e =>
          change (firstTreePatchSupport (firstSourceFreePatch e.val)).Nonempty
          rw [firstSourceFreePatch_support]
          exact Finset.Nonempty.image ⟨blackVertex e.val.1,by simp [firstSourceFreeSupport]⟩ _)
      C hC (hroot J A Afree hA hfree) window
  constructor
  · intro J A Afree hA hfree
    dsimp only
    constructor
    · intro sites
      apply firstSourceEffectiveKernel_bound_of_marked _ _ L T D ζ d sites
        ⟨a,ha⟩ c Ct hCt
      intro n root
      have hinj : Function.Injective (firstTreeWindowSite sites n) := sites.injective.comp Fin.val_injective
      have hmarked := firstSourceCombinedSeries_marked_bound_of_rooted_bound
        (firstSourceFiniteInputMap J)
        (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J)
        L T D ζ d b a c.val ha.le hb.le hab ha₁ c.property.le hs
        (firstTreeWindowSite sites n) hinj (fun j => (firstTreeWindowOutput sites n j).1) root
        (3*(1+fatPatternGramConstant w)) u W B hgram
        (fun p => firstSourceCombinedCoefficient_active_det Q L T D.weights twist A J Afree
          hdet (firstSourceFiniteInputMap J p)) C (by
            intro x
            simpa only [firstSourceCombinedPattern_support] using hroot J A Afree hA hfree x)
      have he : (fun j => ((firstTreeWindowOutput sites n j).1,
          firstTreeOutputCoordinate (firstTreeWindowSite sites n) j)) = firstTreeWindowOutput sites n := by
        funext j
        exact Prod.ext rfl (firstTreeWindowOutput_coordinate sites n j).symm
      rw [he] at hmarked
      exact hmarked.trans hCg_le
    · intro dout site hinj window
      obtain ⟨hbound,hsum⟩ := hwindow J A Afree hA hfree dout site hinj window
      obtain ⟨hlog,hexp⟩ := firstSourceSupportedWindowGaussian_exp_log_of_summable L T D ζ d c.val
        site J _ window (fun U => (hsum U).1)
      refine ⟨hbound.trans (mul_le_mul' le_rfl hC_le),fun U => (hsum U).1,hlog,hexp,?_⟩
      intro U
      exact firstSourceSupportedWindowGaussian_log_coordinate_of_summable L T D ζ d c.val
        site J _ window (fun U => (hsum U).1) U
  · intro J dout site hinj window U E _ _ A Afree hA hfree
    dsimp only
    have hRb : ‖(R : ℂ)‖ ≤ R := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR]
    have hsum := (hwindow J (fun _ => (R : ℂ)) (fun _ => (R : ℂ))
      (fun _ => hRb) (fun _ _ => hRb) dout site hinj window).2 U |>.1
    by_cases hpos : 0 < R
    · refine ⟨firstSourceWindow_jointAnalytic_of_majorant Q L T D ζ d c.val R hpos
      site twist J window U E A Afree hA hfree hsum,?_⟩
      intro s hspos hsR y hy
      exact firstSourceWindow_termwise_fderiv_of_majorant Q L T D ζ d c.val R hpos
        site twist J window U E A Afree hA hfree hsum s hspos hsR y hy
    · have hz : R = 0 := le_antisymm (le_of_not_gt hpos) hR
      subst R
      constructor
      · intro y hy
        exact False.elim (by simpa using hy)
      · intro s hspos hsR
        exact False.elim (not_lt_of_ge hspos.le hsR)

end TiltedIsing.Impl.RG
