-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesBulkOutputChart
public import TiltedIsing.Impl.RG.TorusFirstTreesBulkFixedOutputTail
public import TiltedIsing.Impl.RG.TorusFirstTreesBulkLocalUniform
import Mathlib.Tactic

/-! # Summing the actual connected terms at a fixed rooted output -/

public section
open Classical Filter
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG
open Lozenge

/-- Twist and source polydisc parameters for one fixed planar source set. -/
abbrev TorusFirstTreesBulkParameters (F : Finset TorusFirstTreesPlanarSourceEdge) (ρ : ℝ) :=
  {y : Fin 3 → ℂ // y 0 = 1 ∧ ‖y 1‖ = 1 ∧ ‖y 2‖ = 1} ×
    {a : F → ℂ // ∀ e, ‖a e‖ ≤ ρ}

private theorem reserveCutoff (s η : ℝ) (hs : 0 < s) (hη : 0 < η)
    (B : ℝ≥0∞) (hB : B ≠ ⊤) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℕ, (ENNReal.ofReal (Real.exp (-η*R)) +
      ENNReal.ofReal (Real.exp (-s*R))) * B ≤ ENNReal.ofReal ε := by
  have hlim (k : ℝ) (hk : 0 < k) :
      Tendsto (fun R : ℕ => Real.exp (-k*(R : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop).const_mul_atTop_of_neg
        (neg_lt_zero.mpr hk))
  have h := ((hlim η hη).add (hlim s hs)).mul_const B.toReal
  have h' : ∀ᶠ R : ℕ in atTop,
      (Real.exp (-η*(R : ℝ)) + Real.exp (-s*(R : ℝ))) * B.toReal < ε :=
    h.eventually_lt_const (by simpa using hε)
  obtain ⟨R,hR⟩ := h'.exists
  use R
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_toReal hB, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hR.le

private theorem sumNorms_le_of_ennreal {I : Type*} (f : I → ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : (∑' i, ENNReal.ofReal ‖f i‖) ≤ ENNReal.ofReal ε) :
    Summable (fun i => ‖f i‖) ∧ (∑' i, ‖f i‖) ≤ ε := by
  have hsum : (∑' i, ENNReal.ofReal ‖f i‖) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simp only [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal hε] at hreal
  exact ⟨by simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hsum,
    hreal⟩

/-- The actual connected expansion converges absolutely and uniformly in
twist and sources at each fixed rooted output. The quantitative reserve
is supplied by the torus node bound. -/
theorem torusFirstTrees_bulkFixedOutputSum_of_reservedMass
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (T : ℕ → RGTorusShape) (hT : ∀ n, T n ∈ A.tori)
    (hscale : Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop)
    (β : ℝ) (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
    (cut : TorusFirstStepCutoff) (hcProfile : cut.profile = firstParametersProfile)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (c s η ρ : ℝ)
    (hs : 0 < s) (hη : 0 < η) (hρ : 0 ≤ ρ)
    (F : Finset TorusFirstTreesPlanarSourceEdge) {d : ℕ}
    (site : Fin d → HexCoord) (U : Finset (Fin (2*d)))
    (hinj : Function.Injective (torusFirstTreesBulkOutput site))
    {z : HexCoord} (b : Bool) (hroot : (z,b) ∈ U.image (torusFirstTreesBulkOutput site))
    (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hreserve : ∀ᶠ n : ℕ in atTop,
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ d' (out : Fin (2*d') ≃ QuotientHexVertex (rgPeriodLattice (T n).basis)),
      let base (p : TorusFirstTreesInput (T n) Finset.univ) :=
        torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
          torusFirstTreesInputBaseScalar A β ξ (hT n) cut.cutoff.weights y p
      torusFirstTreesFullFootprintRootedMass cut y c s η ρ out base
        (quotientHex (rgPeriodLattice (T n).basis) (z,b)) ≤ B) :
    let p := torusFirstTreesBulkOutput site
    let planar (y : TorusFirstTreesBulkParameters F ρ)
        (i : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput) :=
      torusFirstTreesPlanarKernelTerm A β ξ cut L M F y.2.val c site U i
    let torus (n : ℕ) (y : TorusFirstTreesBulkParameters F ρ)
        (i : FirstTreeInputTupleIndex (TorusFirstTreesInput (T n) Finset.univ)) :=
      ((∏ j ∈ U, torusFirstTreesPlanarOutputSign j) *
        (∏ j ∈ U, torusFirstTreesLocalOutputGauge y.1.val (p j))⁻¹) *
      torusFirstTreesTorusKernelTerm A β ξ (hT n) cut y.1.val c
        (torusFirstTreesProjectedSource (T n) F y.2.val) (quotientHex (rgPeriodLattice (T n).basis) ∘ p) U i
    (∀ y, Summable (fun i => ‖planar y i‖)) ∧
      TendstoUniformly (fun n y => ∑' i, torus n y i) (fun y => ∑' i, planar y i) atTop := by
  intro p planar torus
  let Y := TorusFirstTreesBulkParameters F ρ
  let I := FirstTreeInputTupleIndex TorusFirstTreesPlanarInput
  let J (n : ℕ) := FirstTreeInputTupleIndex (TorusFirstTreesInput (T n) Finset.univ)
  let H := F.biUnion (fun e => {e.val.1,e.val.2})
  let Z := U.image p
  let mk := torusFirstTreesFixedOutputIndex Z hroot
  have htail : ∀ᶠ n : ℕ in atTop,
      let Γ := rgPeriodLattice (T n).basis
      ∀ (R Q : ℝ) (bad : Set (J n)),
        (∀ i ∈ bad,
          R ≤ ∑ j, ((torusFirstTreesInputSupport (i.2 j)).card : ℝ) ∨
          Q ≤ torusFirstTreesQuotientTreeLength Γ Prod.fst
            ((Finset.univ.biUnion fun j => torusFirstTreesInputSupport (i.2 j)) ∪ Z.image (quotientHex Γ))) →
        ∀ (y : Y), (∑' j : bad, ENNReal.ofReal ‖torus n y j.val‖) ≤
          (ENNReal.ofReal (Real.exp (-η*R)) + ENNReal.ofReal (Real.exp (-s*Q))) * B := by
    filter_upwards [hreserve,torusFirstTrees_bulkOutputChart_eventually A T hT hscale F p hinj]
      with n hn hchart
    intro Γ R Q bad hbad y
    obtain ⟨hF,dout,f,hf⟩ := hchart
    let source := torusFirstTreesProjectedSource (T n) F y.2.val
    have hsource := torusFirstTrees_projectedSource_norm_le (T n) F y.2.val ρ hρ y.2.property hF
    have hout : (U.image f).image dout = Z.image (quotientHex Γ) := by
      simp only [Finset.image_image,Z,hf,Γ]
    have hU : dout.symm (quotientHex Γ (z,b)) ∈ U.image f := by
      have hm : quotientHex Γ (z,b) ∈ (U.image f).image dout := by
        rw [hout]
        exact Finset.mem_image_of_mem _ hroot
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
      rwa [← he,dout.symm_apply_apply]
    have hmass := torusFirstTrees_fixedOutputTail_le A β ξ (hT n) cut y.1.val c s η ρ R Q
      hs.le hη.le hρ dout (quotientHex Γ (z,b)) source hsource (U.image f) hU bad
      (by simpa only [hout] using hbad)
    have hres := hn y.1.val y.1.property.1 y.1.property.2.1 y.1.property.2.2 _ dout
    refine le_trans ?_ (hmass.trans (mul_le_mul_of_nonneg_left hres bot_le))
    apply ENNReal.tsum_le_tsum
    intro j
    change ENNReal.ofReal ‖torus n y j.val‖ ≤
      ENNReal.ofReal ‖torusFirstTreesTorusKernelTerm A β ξ (hT n) cut y.1.val c source
        dout (U.image f) j.val‖
    dsimp only [torus]
    rw [norm_mul,torusFirstTrees_localPhase_norm,one_mul]
    apply le_of_eq
    congr 2
    unfold torusFirstTreesTorusKernelTerm
    rw [← hf,torusFirstTrees_actualSiteTupleCoefficient_restrict]
  apply torusFirstTrees_tannery_of_injectiveTruncations torus planar
  · filter_upwards [htail] with n hn
    intro y
    have h := hn 0 0 Set.univ
      (fun i _ => Or.inl (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) y
    have hf : (∑' j : J n, ENNReal.ofReal ‖torus n y j‖) < ⊤ := by
      rw [← (Equiv.Set.univ (J n)).tsum_eq]
      refine h.trans_lt ?_
      exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩)
        (lt_top_iff_ne_top.mpr hB)
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hf.ne
  · intro ε hε
    obtain ⟨R,hR⟩ := reserveCutoff s η hs hη B hB ε hε
    obtain ⟨S,hS⟩ := torusFirstTrees_fixedOutputCover_eventually A T hT hscale Z hroot H R R
      (Nat.cast_nonneg R)
    refine ⟨S,?_⟩
    intro W hSW τ hτ
    have hloc := eventually_all.2 fun i : ↥W =>
      torusFirstTrees_commonKernelTerm_eventually_uniform A T hT hscale β hβ ξ hξ
        (mk i.val) F ρ hρ cut hcProfile L M c site U τ hτ
    have hchart := torusFirstTrees_bulkOutputChart_eventually A T hT hscale F p hinj
    filter_upwards [hS W hSW,hloc,htail,hchart] with n hn hlocal htn hcout
    obtain ⟨hi,e,he,hcover⟩ := hn
    refine ⟨e,?_,?_⟩
    · intro y i
      obtain ⟨_,h⟩ := hlocal i
      rw [he]
      simpa only [torus, planar, p, mk, torusFirstTreesBulkOutput,
        torusFirstTreesFixedOutputIndex, H, Function.comp_def] using
        h y.1.val y.1.property.1 y.1.property.2.1 y.1.property.2.2 y.2.val y.2.property
    · intro y
      let bad : Set (J n) := (torusFirstTreesImageInChart S W hSW e : Set (J n))ᶜ
      have hbad (i : J n) (hmem : i ∈ bad) :
          (R : ℝ) ≤ ∑ j, ((torusFirstTreesInputSupport (i.2 j)).card : ℝ) ∨
          (R : ℝ) ≤ torusFirstTreesQuotientTreeLength (rgPeriodLattice (T n).basis) Prod.fst
            ((Finset.univ.biUnion fun j => torusFirstTreesInputSupport (i.2 j)) ∪
              Z.image (quotientHex (rgPeriodLattice (T n).basis))) := by
        by_contra! h
        obtain ⟨_,out,f,hf⟩ := hcout
        have hout : (U.image f).image out = Z.image (quotientHex (rgPeriodLattice (T n).basis)) := by
          simp only [Finset.image_image,Z,hf]
        have hsize : (∑ j, (torusFirstTreesInputSupport (i.2 j)).card) < R := by exact_mod_cast h.1
        exact hmem (hcover _ out i (U.image f) hout hsize (by rw [hout]; exact h.2))
      exact (sumNorms_le_of_ennreal (fun i : bad => torus n y i.val) ε hε.le
        ((htn R R bad hbad y).trans hR)).2

end TiltedIsing.Impl.RG
