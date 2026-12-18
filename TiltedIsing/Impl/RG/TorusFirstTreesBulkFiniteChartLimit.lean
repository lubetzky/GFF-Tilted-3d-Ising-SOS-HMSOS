-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesBulkOutputComparison
import Mathlib.Tactic

/-! # Uniform comparison on finite families of rooted outputs -/

public section
open Classical Filter
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- A window support and its exterior indices have exactly the same
projected vertices in an ordered full quotient listing. -/
theorem torusFirstTrees_bulkWindow_image {Γ : AddSubgroup HexCoord} {d e : ℕ}
    (sites : ℕ ≃ HexCoord) (out : Fin (2*e) → QuotientHexVertex Γ)
    (f : Fin (2*d) ↪o Fin (2*e))
    (hf : out ∘ f = quotientHex Γ ∘ torusFirstTreesBulkOutput (firstTreeWindowSite sites d))
    (S : Finset FieldOccurrence) (hS : S ⊆ firstTreeWindowSupport sites d) :
    ((firstTreeWindowLabels sites d S).image f).image out =
      S.image (quotientHex Γ ∘ torusFirstTreesBulkField) := by
  rw [Finset.image_image,hf,torusFirstTrees_bulkOutput_window, ← Function.comp_assoc,
    ← Finset.image_image, firstTreeWindowLabels_image _ _ _ hS]

/-- A simultaneous finite comparison in any complete ordered extension
of the common output chart. The weights are exactly equal on each
matched support. -/
theorem torusFirstTrees_bulkFiniteChartLimit
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (cut : TorusFirstStepCutoff) (c ρ₀ : ℝ)
    {z : HexCoord} (hfixed : TorusFirstTreesBulkFixedOutputAt A β ξ cut c ρ₀ z)
    (T : ℕ → RGTorusShape) (hT : ∀ n, T n ∈ A.tori)
    (hscale : Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop)
    (F : Finset TorusFirstTreesPlanarSourceEdge) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρmax : ρ ≤ ρ₀)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (d : ℕ)
    (B : Finset (Finset FieldOccurrence)) (b : Bool)
    (hB : ∀ S ∈ B, S ⊆ firstTreeWindowSupport sites d ∧ torusFirstTreesBulkOccurrence (z,b) ∈ S)
    (ε : ℝ) (hε : 0 < ε) :
    let p := torusFirstTreesBulkOutput (firstTreeWindowSite sites d)
    ∀ᶠ n : ℕ in atTop,
      let Γ := rgPeriodLattice (T n).basis
      ∀ e (out : Fin (2*e) ≃ QuotientHexVertex Γ) (f : Fin (2*d) ↪o Fin (2*e)),
        (out : Fin (2*e) → _) ∘ f = quotientHex Γ ∘ p →
        ∀ S ∈ B, let U := firstTreeWindowLabels sites d S
          out.symm (quotientHex Γ (z,b)) ∈ U.image f ∧
          torusFirstTreesQuotientTreeLength Γ Prod.fst ((U.image f).image out) = anchoredTreeLength S ∧
          ∀ (y : TorusFirstTreesBulkParameters F ρ),
            ‖torusFirstTreesBulkPhase y.1.val p U *
              torusFirstTreesBulkTorusEffective A β ξ (hT n) cut y.1.val c
                (torusFirstTreesProjectedSource (T n) F y.2.val) out (U.image f) -
              torusFirstTreesBulkPlanarEffective A β ξ cut L M F y.2.val c sites S‖ < ε := by
  intro p
  let family := torusFirstTreesAdmissibleTorusFamily A T hT hscale
  have hx := B.eventually_all.mpr fun S hS =>
    torusFirstTrees_bulkOutput_weight_eventually family (firstTreeWindowSite sites d)
      (firstTreeWindowOutput sites d) (firstTreeWindowOutput_injective sites d)
      (firstTreeWindowOutput_coordinate sites d) (firstTreeWindowLabels sites d S)
  have hlocal := B.eventually_all.mpr fun S hS =>
    (Metric.tendstoUniformly_iff.mp
      (torusFirstTrees_bulkWindowKernel_uniform A β ξ cut c ρ₀ hfixed T hT hscale F ρ hρ hρmax
        L M sites d S (hB S hS).1 b (hB S hS).2).2) ε hε
  filter_upwards [hx,hlocal] with n hn hloc
  intro Γ e out f hf S hS U
  have hproj : Function.Injective (quotientHex Γ ∘ p) :=
    hf ▸ out.injective.comp f.injective
  have himage : (U.image f).image out = U.image (quotientHex Γ ∘ p) := by
    rw [Finset.image_image,hf]
  have hroot : quotientHex Γ (z,b) ∈ (U.image f).image out := by
    rw [torusFirstTrees_bulkWindow_image sites out f hf S (hB S hS).1]
    exact Finset.mem_image.mpr ⟨_,(hB S hS).2,
      congrArg (quotientHex Γ) (torusFirstTrees_bulkField_occurrence _)⟩
  refine ⟨?_,?_,?_⟩
  · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hroot
    rwa [← he,out.symm_apply_apply]
  · rw [himage]
    exact (hn S hS hproj.injOn).trans
      (congrArg anchoredTreeLength (firstTreeWindowLabels_image _ _ _ (hB S hS).1))
  · intro y
    have hv := hloc S hS y
    rw [dist_comm,dist_eq_norm] at hv
    have he := torusFirstTrees_bulkTorusEffective_restrict A β ξ (hT n) cut y.1.val c
      (torusFirstTreesProjectedSource (T n) F y.2.val) out f U
    rw [hf] at he
    simpa only [← he] using hv

end TiltedIsing.Impl.RG
