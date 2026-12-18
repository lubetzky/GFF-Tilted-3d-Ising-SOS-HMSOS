-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRegularSummation
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRootComparison
import TiltedIsing.Impl.RG.TorusFirstStepImageTorusMass
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Convergence of the signed regular ultraviolet comparison -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The regular torus series is absolutely summable by the same marked
comparison that bounds its difference from the planar fibres. Absolute
planar summability and the reserved rooted mass suffice for both conclusions
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVRegularDisc_le_of_planarSummable_and_fibreMass
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar)
    {Cf : FirstStepFamilyConstants}
    (Kf : FirstStepFamilyData (DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar) Cf)
    (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : Finset CoefficientRgEdge) (ρ a c κ δ η : ℝ)
    (hη : 0 < η) (hκ : 0 ≤ κ) (hδ : 0 ≤ δ)
    (activity : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) → ℝ≥0∞)
    (edge : QuotientHexVertex (rgPeriodLattice T.basis) → QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (hsymm : ∀ x x', edge x x' = edge x' x) :
    let S := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let IT := HmsosSampledUVTorusTuple T E
    let IP := FirstTreeInputTupleIndex (FirstSourceFiniteInput E)
    let regular := hmsosSampledUVRegularTorusSet T E a
    let embedded := hmsosSampledUVEmbeddedPlanarSet T E
    let small := hmsosSampledUVSmallPlanarSet T E a
    let project := hmsosSampledUVRegularProjection T E a
    let torus (A : CoefficientRgFiniteSource E) (i : IT) :=
      (hmsosSampledUVTupleSource i.2 (torusFirstStepProjectSources T E A) -
        hmsosSampledUVTupleSource i.2 0) *
          hmsosSampledUVTupleCoefficient F β ξ T hT w y (sourceFastSetup fast z) i ∅
    let plane (A : CoefficientRgFiniteSource E) (i : IP) :=
      hmsosMovingFirstStepSourceSummand Q Kf L packing sites z E A ∅ i
    let marks := E.image (fun e => quotientHex (rgPeriodLattice T.basis) (torusFirstStepSourceEdge e).1)
    let leg x : ℝ≥0∞ := if x ∈ marks then 1 else 0
    let support := torusFirstTreesInputSupport (T := T) (F := S)
    let inc (r : ℕ) := ENNReal.ofReal (((r + 1 : ℕ) : ℝ) * E.card + 2)
    let mass (i : IT) :=
      (inc i.1 * firstTreePatternTupleWeight support activity edge i.2 *
        ∑ v, ∑ x ∈ support (i.2 v), leg x) / ((i.1 + 1).factorial : ℝ≥0∞)
    let rate := Real.exp (-c * Real.sqrt (T.scale : ℝ))
    let Cr := κ * (((E.card : ℝ) / η + 2) * (δ * E.card))
    (∀ x, firstTreePatternSeries support
      (fun p => ENNReal.ofReal (Real.exp (η * (support p).card)) * activity p) edge x ≤ ENNReal.ofReal δ) →
    (∀ A, ‖A‖ ≤ ρ → Summable (fun i => ‖plane A i‖)) →
    (∀ A, ‖A‖ ≤ ρ → ∀ i : regular,
      ENNReal.ofReal ‖torus A i.val - ∑' j : project ⁻¹' {i}, plane A j.val.val.val‖ ≤
        ENNReal.ofReal (κ * rate) * mass i.val) →
    ∀ A, ‖A‖ ≤ ρ →
      Summable (fun i : regular => ‖torus A i.val‖) ∧
      Summable (fun i => ‖plane A i‖) ∧
      ‖(∑' i : regular, torus A i.val) -
        ∑' i : {i : embedded // i.val ∈ small}, plane A i.val.val‖ ≤ Cr * rate := by
  intro S IT IP regular embedded small project torus plane marks leg support inc mass rate Cr
    hroot hplane hlocal
  have htorus (A : CoefficientRgFiniteSource E) (hA : ‖A‖ ≤ ρ) :
      Summable (fun i : regular => ‖torus A i.val‖) := by
    let plane' (j : {j : embedded // j.val ∈ small}) := plane A j.val.val
    have hp := hplane A hA
    have hpinj : Function.Injective (fun j : {j : embedded // j.val ∈ small} => j.val.val) :=
      Subtype.val_injective.comp Subtype.val_injective
    let err (i : regular) := torus A i.val - ∑' j : project ⁻¹' {i}, plane' j.val
    have hleg : (∑' x, leg x) ≤ (E.card : ℝ≥0∞) := by
      have hsum : (∑' x, leg x) = (marks.card : ℝ≥0∞) := by
        rw [tsum_eq_sum (s := marks)]
        · simp [leg]
        · intro x hx
          simp [leg, hx]
      rw [hsum]
      exact_mod_cast (Finset.card_image_le : marks.card ≤ E.card)
    have hnonempty (j : TorusFirstTreesInput T S) : (support j).Nonempty := by
      cases j with
      | inl P =>
        obtain ⟨e, he⟩ := P.property.1
        exact ⟨_, Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_insert_self _ _⟩⟩
      | inr e => exact ⟨_, Finset.mem_insert_self _ _⟩
    have htotal :=
      hmsosSampledUVSourceIncidence_rootedSeries_le support hnonempty activity edge hsymm leg
        E hη (ENNReal.ofReal δ) hroot
    have hmass : (∑' i : regular, mass i.val) ≤
        ENNReal.ofReal ((E.card : ℝ) / η + 2) * (ENNReal.ofReal δ * (E.card : ℝ≥0∞)) := by
      refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective mass).trans ?_
      change (∑' i : IT, mass i) ≤ _
      rw [ENNReal.tsum_sigma']
      simp only [mass, inc]
      simp_rw [div_eq_mul_inv, ENNReal.tsum_mul_right]
      exact htotal.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hleg bot_le) bot_le)
    have hfinite : ENNReal.ofReal (κ * rate) *
        (ENNReal.ofReal ((E.card : ℝ) / η + 2) * (ENNReal.ofReal δ * (E.card : ℝ≥0∞))) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top E.card)))
    have hbound : (∑' i, ENNReal.ofReal ‖err i‖) ≤ ENNReal.ofReal (κ * rate) *
        (ENNReal.ofReal ((E.card : ℝ) / η + 2) * (ENNReal.ofReal δ * (E.card : ℝ≥0∞))) := by
      refine (ENNReal.tsum_le_tsum (hlocal A hA)).trans ?_
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hmass bot_le
    have herr := (torusFirstStep_summable_of_ofReal_le (fun i => norm_nonneg (err i))
      hfinite hbound).1
    have hfib : Summable (fun i : regular => ∑' j : project ⁻¹' {i}, ‖plane' j.val‖) := by
      let e := Equiv.sigmaFiberEquiv project
      have h := e.summable_iff.mpr (hp.comp_injective hpinj)
      exact ((summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mp h).2
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) (herr.add hfib)
    have hfi : Summable (fun j : project ⁻¹' {i} => ‖plane' j.val‖) :=
      (hp.comp_injective hpinj).comp_injective Subtype.val_injective
    rw [show torus A i.val = err i + ∑' j : project ⁻¹' {i}, plane' j.val from
      (sub_add_cancel _ _).symm]
    exact (norm_add_le _ _).trans (add_le_add_right (norm_tsum_le_tsum_norm hfi) _)
  exact hmsosSampledUVRegularDisc_le_of_fibreMass Q hT w y fast z Kf L packing sites
    E ρ a c κ δ η hη hκ hδ activity edge hsymm hroot
    (fun A hA => ⟨(htorus A hA).of_norm, (hplane A hA).of_norm⟩) hlocal

end TiltedIsing.Impl.Transfer

end
