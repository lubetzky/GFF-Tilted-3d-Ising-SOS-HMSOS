-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingUniformPiece
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingUniformMass
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingRestriction
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingFixedOutputTail
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingTailCutoff
import TiltedIsing.Impl.RG.TorusFirstTreesBulkOutputChart
import TiltedIsing.Impl.RG.TorusFirstTreesBulkFixedOutputTail

/-! # Summing the moving one-edge ultraviolet expansion at fixed external fields -/

public section

namespace TiltedIsing.Impl.RG

open Classical Filter Lozenge
open scoped Topology ENNReal

/-- At fixed rooted external fields, the actual moving marked series
converges to the planar marked series uniformly in the torus twist.
The positive saturation radius used in the absolute majorant also
scales the coefficients in this comparison (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_movingMarkedFixedOutputSum_of_reservedMass
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (T : ℕ → RGTorusShape) (hT : ∀ n, T n ∈ A.tori)
    (hscale : Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop)
    (β : ℝ) (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (q : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hfast : ∀ x, K.covariance.kernel q x = dressedSourceFastSpatialMatrixElement F q x)
    (hsmall : 2*C.scale < firstIntegrationBoundaryScale K.weights)
    (hprofile : ∀ k, K.externalMultiplier q k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2*C.scale) k)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (c s η ρ : ℝ)
    (hs : 0 < s) (hη : 0 < η) (hρ : 0 < ρ)
    (E : TorusFirstTreesPlanarSourceEdge) {d : ℕ}
    (site : Fin d → HexCoord) (U : Finset (Fin (2*d)))
    (hinj : Function.Injective (torusFirstTreesMovingPhysicalOutput site))
    (root : HexVertex) (hroot : root ∈ U.image (torusFirstTreesMovingPhysicalOutput site))
    (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hreserve : ∀ᶠ n : ℕ in atTop, ∀ y : TorusFirstTreesMovingTwist,
      ∀ d' (out : Fin (2*d') ≃ QuotientHexVertex (rgPeriodLattice (T n).basis)),
      let base (v : TorusFirstTreesInput (T n) Finset.univ) :=
        torusFirstTreesPatchInputSign (torusFirstTreesInputPattern v) *
          torusFirstTreesMovingInputActivity A β ξ (hT n) v
      torusFirstTreesMovingFullFootprintRootedMass K.weights y.val
        (movingFastCovarianceSymbol (sourceFastSetup F q)) (K.externalMultiplier q)
        (c / Real.sqrt C.scale) (c * Real.sqrt C.scale) s η ρ out base
        (quotientHex (rgPeriodLattice (T n).basis) root) ≤ B) :
    let planar (i : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput) :=
      (ρ : ℂ) * torusFirstTreesMovingMarkedPlanarTerm A β ξ K q L M c E site U i
    let torus (n : ℕ) (y : TorusFirstTreesMovingTwist)
        (i : FirstTreeInputTupleIndex (TorusFirstTreesInput (T n) Finset.univ)) :=
      (ρ : ℂ) * torusFirstTreesMovingMarkedTorusTerm K.weights y.val
        (movingFastCovarianceSymbol (sourceFastSetup F q)) (K.externalMultiplier q)
        (c / Real.sqrt C.scale) (c * Real.sqrt C.scale) (torusFirstTreesMovingPhysicalOutput site) U
        (fun v => torusFirstTreesPatchInputSign (torusFirstTreesInputPattern v) *
          torusFirstTreesMovingInputActivity A β ξ (hT n) v)
        (rgPlanarEdgeOrbit (T n) E.val) i
    Summable (fun i => ‖planar i‖) ∧
      TendstoUniformly (fun n y => ∑' i, torus n y i) (fun _ => ∑' i, planar i) atTop := by
  intro planar torus
  let Y := TorusFirstTreesMovingTwist
  let I := FirstTreeInputTupleIndex TorusFirstTreesPlanarInput
  let J n := FirstTreeInputTupleIndex (TorusFirstTreesInput (T n) Finset.univ)
  let p := torusFirstTreesMovingPhysicalOutput site
  let Z := U.image p
  let H := ({E} : Finset TorusFirstTreesPlanarSourceEdge).biUnion (fun e => {e.val.1,e.val.2})
  have hE₁ : E.val.1 ∈ H := by simp [H]
  have hE₂ : E.val.2 ∈ H := by simp [H]
  let mk := torusFirstTreesFixedOutputIndex (z := root.1) (b := root.2) Z hroot
  have hchart := torusFirstTrees_bulkOutputChart_eventually A T hT hscale {E} p hinj
  have htail : ∀ᶠ n : ℕ in atTop,
      let Γ := rgPeriodLattice (T n).basis
      ∀ (R Q : ℝ) (bad : Set (J n)),
        (∀ i ∈ bad, R ≤ ∑ j, ((torusFirstTreesInputSupport (i.2 j)).card : ℝ) ∨
          Q ≤ torusFirstTreesQuotientTreeLength Γ Prod.fst
            ((Finset.univ.biUnion fun j => torusFirstTreesInputSupport (i.2 j)) ∪ Z.image (quotientHex Γ))) →
        ∀ (y : Y), (∑' j : bad, ENNReal.ofReal ‖torus n y j.val‖) ≤
          (ENNReal.ofReal (Real.exp (-η*R)) + ENNReal.ofReal (Real.exp (-s*Q))) * B := by
    filter_upwards [hreserve, hchart] with n hn hchartn
    intro Γ R Q bad hbad y
    obtain ⟨_, out, f, hf⟩ := hchartn
    have hout : (U.image f).image out = Z.image (quotientHex Γ) := by
      simp only [Finset.image_image, Z, hf, Γ]
    have hU : out.symm (quotientHex Γ root) ∈ U.image f := by
      have h : quotientHex Γ root ∈ (U.image f).image out := by
        rw [hout]
        exact Finset.mem_image_of_mem _ hroot
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
      rwa [← he, out.symm_apply_apply]
    let base (v : TorusFirstTreesInput (T n) Finset.univ) :=
      torusFirstTreesPatchInputSign (torusFirstTreesInputPattern v) *
        torusFirstTreesMovingInputActivity A β ξ (hT n) v
    let fast := movingFastCovarianceSymbol (sourceFastSetup F q)
    let slow := K.externalMultiplier q
    let rB := c / Real.sqrt C.scale
    let rW := c * Real.sqrt C.scale
    let E' := rgPlanarEdgeOrbit (T n) E.val
    have hmass := torusFirstTrees_movingFixedOutputDerivativeTail_le K.weights y.val fast slow
      rB rW s η ρ R Q hs.le hη.le hρ.le out base (quotientHex Γ root) E' (U.image f) hU bad
      (by simpa only [hout] using hbad)
    refine le_trans ?_ (hmass.trans (mul_le_mul_of_nonneg_left (hn y _ out) bot_le))
    apply ENNReal.tsum_le_tsum
    intro j
    let term := deriv (fun t : ℂ =>
      torusFirstTreesMovingSiteTupleCoefficient K.weights y.val fast slow rB rW out j.val.2 base
        (fun e => if e = E' then t else 0) (U.image f)) 0
    change ENNReal.ofReal ‖torus n y j.val‖ ≤
      ENNReal.ofReal ‖(ρ : ℂ) * term / ((j.val.1+1).factorial : ℂ)‖
    have hrest : deriv (fun t : ℂ =>
        torusFirstTreesMovingSiteTupleCoefficient K.weights y.val fast slow rB rW
          (quotientHex Γ ∘ p) j.val.2 base (fun e => if e = E' then t else 0) U) 0 = term := by
      rw [← hf, torusFirstTrees_movingSiteTupleDerivative_restrict]
    dsimp only [torus, torusFirstTreesMovingMarkedTorusTerm]
    rw [hrest, ← mul_assoc (∏ j ∈ U, torusFirstTreesPlanarOutputSign j)]
    let phase := (∏ j ∈ U, torusFirstTreesPlanarOutputSign j) *
      (∏ j ∈ U, torusFirstTreesLocalOutputGauge y.val (p j))⁻¹
    change ENNReal.ofReal ‖(ρ : ℂ) * (phase * term / _)‖ ≤
      ENNReal.ofReal ‖(ρ : ℂ) * term / _‖
    have hphase : ‖phase‖ = 1 := torusFirstTrees_localPhase_norm y.val p U
    simp only [norm_div, norm_mul, hphase, one_mul, mul_div_assoc]
    exact le_rfl
  let y₀ : Y := ⟨fun _ => 1, by simp⟩
  suffices hsums : (∀ _ : Y, Summable (fun i => ‖planar i‖)) ∧
      TendstoUniformly (fun n y => ∑' i, torus n y i) (fun _ => ∑' i, planar i) atTop by
    exact ⟨hsums.1 y₀, hsums.2⟩
  apply torusFirstTrees_tannery_of_injectiveTruncations torus (fun _ => planar)
  · filter_upwards [htail] with n hn
    intro y
    have h := hn 0 0 Set.univ
      (fun i _ => Or.inl (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) y
    have hf : (∑' j : J n, ENNReal.ofReal ‖torus n y j‖) < ⊤ := by
      rw [← (Equiv.Set.univ (J n)).tsum_eq]
      exact h.trans_lt (ENNReal.mul_lt_top
        (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
        (lt_top_iff_ne_top.mpr hB))
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hf.ne
  · intro ε hε
    obtain ⟨R, hR⟩ := torusFirstTrees_movingDerivativeReserveCutoff_exists s η hs hη B hB ε hε
    obtain ⟨S, hS⟩ := torusFirstTrees_fixedOutputCover_eventually A T hT hscale
      (z := root.1) (b := root.2) Z hroot H R R
      (Nat.cast_nonneg R)
    refine ⟨S, ?_⟩
    intro W hSW τ hτ
    have hloc := eventually_all.2 fun i : ↥W =>
      torusFirstTrees_movingMarkedTerm_eventually_uniform A T hT hscale β hβ ξ hξ
        (mk i.val) E H hE₁ hE₂ F K q hfast hsmall hprofile L M c site U (τ/ρ) (div_pos hτ hρ)
    filter_upwards [hS W hSW, hloc, htail, hchart] with n hn hlocal htn hcout
    obtain ⟨hi, e, he, hcover⟩ := hn
    refine ⟨e, ?_, ?_⟩
    · intro y i
      obtain ⟨_, h⟩ := hlocal i
      rw [he]
      dsimp only [torus, planar]
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      simpa only [mul_comm ρ, mk, torusFirstTreesFixedOutputIndex] using (lt_div_iff₀ hρ).mp (h y)
    · intro y
      let bad : Set (J n) := (torusFirstTreesImageInChart S W hSW e : Set (J n))ᶜ
      have hbad (i : J n) (hmem : i ∈ bad) :
          (R : ℝ) ≤ ∑ j, ((torusFirstTreesInputSupport (i.2 j)).card : ℝ) ∨
          (R : ℝ) ≤ torusFirstTreesQuotientTreeLength (rgPeriodLattice (T n).basis) Prod.fst
            ((Finset.univ.biUnion fun j => torusFirstTreesInputSupport (i.2 j)) ∪
              Z.image (quotientHex (rgPeriodLattice (T n).basis))) := by
        by_contra! h
        obtain ⟨_, out, f, hf⟩ := hcout
        have hout : (U.image f).image out = Z.image (quotientHex (rgPeriodLattice (T n).basis)) := by
          simp only [Finset.image_image, Z, hf]
        have hsize : (∑ j, (torusFirstTreesInputSupport (i.2 j)).card) < R := by exact_mod_cast h.1
        exact hmem (hcover _ out i (U.image f) hout hsize (by rw [hout]; exact h.2))
      have hb := (htn R R bad hbad y).trans hR.le
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
      simpa only [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),
        ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal hε.le] using hreal

end TiltedIsing.Impl.RG
