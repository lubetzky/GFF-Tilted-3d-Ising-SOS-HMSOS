-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesNodeDefs
public import TiltedIsing.Impl.RG.FirstSourcesSpatialWindow
import Mathlib.Tactic

/-! # Assemble source conclusions from the spatial rooted criterion

An internal reusable application of the proofs of Step 6 of the proof of Proposition 5.12 [`st:first-sources`].
Convergence ingredients here are premises of a distinctly named helper;
source nodes prove them from the admissible-family estimates.
-/

@[expose] public section
open Classical
open scoped BigOperators Topology ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The full source conclusion at fixed physical data follows from the
spatial rooted bound, with its explicit linear normalization factor. -/
theorem firstSourcesAt_of_spatialRooted
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (D : FirstIntegrationCutoff) (ζ : ℝ × ℝ → ℂ) (d b a u R : ℝ)
    (c : {x : ℝ // 0 < x}) (ha : 0 < a) (hb : 0 < b)
    (hab : 2*a ≤ b) (ha₁ : 2*a ≤ 1) (hR : 0 < R)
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
    have hRb : ‖(R : ℂ)‖ ≤ R := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    have hsum := (hwindow J (fun _ => (R : ℂ)) (fun _ => (R : ℂ))
      (fun _ => hRb) (fun _ _ => hRb) dout site hinj window).2 U |>.1
    refine ⟨firstSourceWindow_jointAnalytic_of_majorant Q L T D ζ d c.val R hR
      site twist J window U E A Afree hA hfree hsum,?_⟩
    intro s hspos hsR y hy
    exact firstSourceWindow_termwise_fderiv_of_majorant Q L T D ζ d c.val R hR
      site twist J window U E A Afree hA hfree hsum s hspos hsR y hy

set_option backward.isDefEq.respectTransparency false in
/-- Increasing a genuine finite source bound preserves every analytic
identity and absolute convergence clause. -/
theorem firstSourcesAt_mono_bound
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c a : {x : ℝ // 0 < x}) (R : ℝ)
    (C C' : ℝ≥0∞) (twist : Fin 3 → ℂ) (hCC : C ≤ C')
    (h : FirstSourcesAt Q L T D ζ radius c a R C twist) :
    FirstSourcesAt Q L T D ζ radius c a R C' twist := by
  apply firstSourcesAt_of_supported
  rcases h.1 with ⟨hscalar,hjoint⟩
  refine ⟨?_,hjoint⟩
  intro J A Afree hA hfree
  obtain ⟨hg,hw⟩ := hscalar J A Afree hA hfree
  constructor
  · intro sites
    obtain ⟨hm,hk,hs⟩ := hg sites
    exact ⟨fun x => (hm x).trans hCC,hk.trans hCC,hs⟩
  · intro dout site hinj window
    obtain ⟨hb,hs,hl,he,hi⟩ := hw dout site hinj window
    exact ⟨hb.trans (mul_le_mul' le_rfl hCC),hs,hl,he,hi⟩

end TiltedIsing.Impl.RG
