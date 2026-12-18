-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesBulkFiniteChartLimit
import Mathlib.Tactic

/-! # Uniform anchored output tails on both sides of the bulk limit -/

public section
open Classical Filter
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- The rooted output coefficients discarded by a common planar window. -/
@[expose] noncomputable def torusFirstTreesBulkOutside {Γ : AddSubgroup HexCoord} {e : ℕ}
    (out : Fin (2*e) ≃ QuotientHexVertex Γ) (W : Finset FieldOccurrence) (b : Bool) (z : HexCoord := 0) :
    Finset (Finset (Fin (2*e))) :=
  Finset.univ.filter fun U => out.symm (quotientHex Γ (z,b)) ∈ U ∧
    ¬ U.image out ⊆ W.image (quotientHex Γ ∘ torusFirstTreesBulkField)

/-- A planar support belongs to the discarded rooted output tail
precisely when it is physical and extends beyond the common window. -/
@[expose] def TorusFirstTreesBulkPlanarOutside (W : Finset FieldOccurrence) (b : Bool) (z : HexCoord := 0) :
    Set (Finset FieldOccurrence) :=
  {S | FirstTreePhysicalSupport S ∧ torusFirstTreesBulkOccurrence (z,b) ∈ S ∧ ¬ S ⊆ W}

/-- The actual torus output mass on a family of rooted supports. -/
@[expose] noncomputable def torusFirstTreesBulkOutputMass
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} (A : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (c a : ℝ) (source : RGTorusEdgeOrbit T → ℂ)
    {e : ℕ} (out : Fin (2*e) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (B : Finset (Finset (Fin (2*e)))) : ℝ≥0∞ :=
  ∑ U ∈ B, ENNReal.ofReal (‖torusFirstTreesBulkTorusEffective A β ξ hT cut y c source out U‖ *
    Real.exp (a * torusFirstTreesQuotientTreeLength (rgPeriodLattice T.basis) Prod.fst (U.image out)))

/-- A finite footprint reserve bounds the output tail of the summed
kernel, with the quotient spatial weight at the smaller exponent. -/
theorem torusFirstTrees_bulkOutsideMass_le
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} (A : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (c a s η ρ Q : ℝ) (ha : 0 ≤ a) (hs : 0 ≤ s/2-a)
    (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    {e : ℕ} (out : Fin (2*e) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (W : Finset FieldOccurrence) {z : HexCoord} (b : Bool)
    (source : RGTorusEdgeOrbit T → ℂ) (hsource : ∀ p, ‖source p‖ ≤ ρ)
    (B : ℝ≥0∞) (hB : B ≠ ⊤) :
    let Γ := rgPeriodLattice T.basis
    let root := quotientHex Γ (z,b)
    let ell := torusFirstTreesQuotientTreeLength Γ Prod.fst
    let base (p : TorusFirstTreesInput T Finset.univ) :=
      torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
        torusFirstTreesInputBaseScalar A β ξ hT cut.cutoff.weights y p
    (∀ S : Finset (QuotientHexVertex Γ), root ∈ S → ell S < Q →
      S ⊆ W.image (quotientHex Γ ∘ torusFirstTreesBulkField)) →
    torusFirstTreesFullFootprintRootedMass cut y c s η ρ out base root ≤ B →
    torusFirstTreesBulkOutputMass A β ξ hT cut y c a source out
      (torusFirstTreesBulkOutside out W b z) ≤ ENNReal.ofReal (Real.exp (-(s/2-a)*Q)) * B := by
  intro Γ root ell base hball hreserve
  let J := FirstTreeInputTupleIndex (TorusFirstTreesInput T Finset.univ)
  let tail (U : Finset (Fin (2*e))) :=
    ¬ U.image out ⊆ W.image (quotientHex Γ ∘ torusFirstTreesBulkField)
  let C := ENNReal.ofReal (Real.exp (-(s/2-a)*Q)) * B
  have hC : C ≠ ⊤ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hB)).ne
  apply torusFirstTrees_outputSum_norm_le
    (fun (i : J) U => torusFirstTreesTorusKernelTerm A β ξ hT cut y c source out U i)
    (fun U => Real.exp (a*ell (U.image out))) (fun _ => Real.exp_nonneg _)
    (torusFirstTreesBulkOutside out W b z) C hC
  have htail U (hroot : out.symm root ∈ U) (hn : tail U) : Q ≤ ell (U.image out) := by
    by_contra! h
    apply hn
    exact hball (U.image out)
      (out.apply_symm_apply root ▸ Finset.mem_image_of_mem _ hroot) h
  have h := torusFirstTrees_bulkOutputTail_le (F := Finset.univ) A β ξ hT cut y c a s η ρ Q
    ha hs hη hρ out root source hsource tail htail
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left hreserve bot_le))
  apply ENNReal.tsum_le_tsum
  intro i
  rw [torusFirstTreesBulkOutside,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro U _
  by_cases hU : out.symm root ∈ U ∧ tail U
  · rw [if_pos hU,if_pos hU]
  · rw [if_neg hU,if_neg hU]

/-- Injectivity of the projected physical window follows from an
ordered quotient extension of that window. -/
theorem torusFirstTrees_bulkWindow_proj_injOn {Γ : AddSubgroup HexCoord} {d e : ℕ}
    (sites : ℕ ≃ HexCoord) (out : Fin (2*e) ≃ QuotientHexVertex Γ)
    (f : Fin (2*d) ↪o Fin (2*e))
    (hf : (out : Fin (2*e) → _) ∘ f =
      quotientHex Γ ∘ torusFirstTreesBulkOutput (firstTreeWindowSite sites d)) :
    Set.InjOn (quotientHex Γ ∘ torusFirstTreesBulkField)
      (firstTreeWindowSupport sites d : Set FieldOccurrence) := by
  intro x hx y hy h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  apply congrArg (firstTreeWindowOutput sites d)
  have h' : (out ∘ f) i = (out ∘ f) j := by
    rw [hf,torusFirstTrees_bulkOutput_window]
    exact h
  exact (out.injective.comp f.injective) h'

/-- The uniform quotient tail passes to the planar kernel by comparing
every finite part of the planar tail in a larger common window. -/
theorem torusFirstTrees_bulkPlanarOutside_le
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (cut : TorusFirstStepCutoff) (c a ρ₀ : ℝ)
    {z : HexCoord} (hfixed : TorusFirstTreesBulkFixedOutputAt A β ξ cut c ρ₀ z)
    (T : ℕ → RGTorusShape) (hT : ∀ n, T n ∈ A.tori)
    (hscale : Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop)
    (F : Finset TorusFirstTreesPlanarSourceEdge) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρmax : ρ ≤ ρ₀)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (W : Finset FieldOccurrence) (hW : FirstTreePhysicalSupport W) (b : Bool)
    (C : ℝ≥0∞)
    (hTail : ∀ᶠ n : ℕ in atTop,
      let Γ := rgPeriodLattice (T n).basis
      ∀ (y : TorusFirstTreesBulkParameters F ρ) e (out : Fin (2*e) ≃ QuotientHexVertex Γ),
        torusFirstTreesBulkOutputMass A β ξ (hT n) cut y.1.val c a
            (torusFirstTreesProjectedSource (T n) F y.2.val) out (torusFirstTreesBulkOutside out W b z) ≤ C)
    (y : TorusFirstTreesBulkParameters F ρ) :
    (∑' S : TorusFirstTreesBulkPlanarOutside W b z, ENNReal.ofReal
      (‖torusFirstTreesBulkPlanarEffective A β ξ cut L M F y.2.val c sites S.val‖ *
        Real.exp (a*anchoredTreeLength S.val))) ≤ C := by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro B
  let V := B.image Subtype.val
  have hphys S (hS : S ∈ insert W V) : FirstTreePhysicalSupport S := by
    rcases Finset.mem_insert.mp hS with rfl | hS
    · exact hW
    · obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hS
      exact q.property.1
  obtain ⟨d,hd⟩ := torusFirstTrees_bulkFiniteOutputs_inWindow sites (insert W V) hphys
  have hinside (S : TorusFirstTreesBulkPlanarOutside W b z) (hS : S ∈ B) :
      S.val ⊆ firstTreeWindowSupport sites d :=
    hd _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hS))
  have hV S (hS : S ∈ V) :
      S ⊆ firstTreeWindowSupport sites d ∧ torusFirstTreesBulkOccurrence (z,b) ∈ S := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hS
    exact ⟨hinside q hq,q.property.2.1⟩
  let p := torusFirstTreesBulkOutput (firstTreeWindowSite sites d)
  let U (S : Finset FieldOccurrence) := firstTreeWindowLabels sites d S
  let value (n : ℕ) (S : TorusFirstTreesBulkPlanarOutside W b z) :=
    torusFirstTreesBulkPhase y.1.val p (U S.val) *
      torusFirstTreesBulkTorusEffective A β ξ (hT n) cut y.1.val c
        (torusFirstTreesProjectedSource (T n) F y.2.val)
        (quotientHex (rgPeriodLattice (T n).basis) ∘ p) (U S.val)
  have hlim (S : TorusFirstTreesBulkPlanarOutside W b z) (hS : S ∈ B) :
      Tendsto (fun n => ENNReal.ofReal (‖value n S‖ * Real.exp (a*anchoredTreeLength S.val)))
        atTop (𝓝 (ENNReal.ofReal
          (‖torusFirstTreesBulkPlanarEffective A β ξ cut L M F y.2.val c sites S.val‖ *
            Real.exp (a*anchoredTreeLength S.val)))) := by
    have h := (torusFirstTrees_bulkWindowKernel_uniform A β ξ cut c ρ₀ hfixed T hT hscale F
      ρ hρ hρmax L M sites d S.val (hinside S hS) b S.property.2.1).2.tendsto_at y
    exact ENNReal.tendsto_ofReal (h.norm.mul_const _)
  apply le_of_tendsto (tendsto_finset_sum B hlim)
  filter_upwards [hTail,torusFirstTrees_bulkOutputChart_eventually A T hT hscale F p
    (torusFirstTrees_bulkOutput_window_inj sites d),
    torusFirstTrees_bulkFiniteChartLimit A β ξ cut c ρ₀ hfixed T hT hscale F ρ hρ hρmax
      L M sites d V b hV 1 one_pos] with n hn hchart hcomp
  obtain ⟨_,out,f,hf⟩ := hchart
  let proj (S : TorusFirstTreesBulkPlanarOutside W b z) := (U S.val).image f
  have hinj : Set.InjOn proj (B : Set _) := by
    intro x hx z hz he
    have hU : U x.val = U z.val := Finset.image_injective f.injective he
    apply Subtype.ext
    dsimp only [U] at hU
    rw [← firstTreeWindowLabels_image sites d x.val (hinside x hx),hU,
      firstTreeWindowLabels_image sites d z.val (hinside z hz)]
  have hsubset : B.image proj ⊆ torusFirstTreesBulkOutside out W b z := by
    intro q hq
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hq
    have hcompS := hcomp _ out f hf S.val (Finset.mem_image_of_mem _ hS)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,hcompS.1,?_⟩
    intro he
    rw [torusFirstTrees_bulkWindow_image sites out f hf S.val (hinside S hS)] at he
    have hInj := torusFirstTrees_bulkWindow_proj_injOn sites out f hf
    exact S.property.2.2 ((Finset.image_subset_image_iff_of_injOn hInj
      (hinside S hS) (hd W (Finset.mem_insert_self _ _))).mp he)
  have hmass : (∑ S ∈ B, ENNReal.ofReal (‖value n S‖ *
      Real.exp (a*anchoredTreeLength S.val))) ≤
      torusFirstTreesBulkOutputMass A β ξ (hT n) cut y.1.val c a
        (torusFirstTreesProjectedSource (T n) F y.2.val) out (B.image proj) := by
    unfold torusFirstTreesBulkOutputMass
    rw [Finset.sum_image hinj]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro S hS
    have hcompS := hcomp _ out f hf S.val (Finset.mem_image_of_mem _ hS)
    have hw : ‖value n S‖ = ‖torusFirstTreesBulkTorusEffective A β ξ (hT n) cut
        y.1.val c (torusFirstTreesProjectedSource (T n) F y.2.val) out (proj S)‖ := by
      dsimp only [value]
      rw [norm_mul,torusFirstTrees_bulkPhase_norm,one_mul, ← hf,
        torusFirstTrees_bulkTorusEffective_restrict]
    rw [hw,hcompS.2.1]
  exact hmass.trans ((Finset.sum_mono_set _ hsubset).trans (hn y _ out))

end TiltedIsing.Impl.RG
