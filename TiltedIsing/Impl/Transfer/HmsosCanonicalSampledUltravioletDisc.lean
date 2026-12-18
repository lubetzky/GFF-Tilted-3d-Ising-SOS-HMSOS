-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRootComparison
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSourceIdentification
import TiltedIsing.Impl.RG.TorusFirstStepImageTorusMass
import Mathlib.Tactic

/-! # The centered physical ultraviolet sum on a closed source disc -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical ENNReal

private theorem sampledUV_sum_four_parts
    {IT IP : Type} (torus : IT → ℂ) (plane : IP → ℂ)
    (regular : Set IT) (embedded small : Set IP)
    (ht : Summable (fun i : regular => ‖torus i.val‖))
    (hp : Summable (fun i => ‖plane i‖))
    {R et ep ec : ℝ} (het : 0 ≤ et) (hep : 0 ≤ ep) (hec : 0 ≤ ec)
    (hreg : ‖(∑' i : regular, torus i.val) -
      ∑' i : {i : embedded // i.val ∈ small}, plane i.val.val‖ ≤ R)
    (htail : (∑' i : ↥(regularᶜ), ENNReal.ofReal ‖torus i.val‖) ≤ ENNReal.ofReal et)
    (hsize : (∑' i : {i : embedded // i.val ∉ small}, ENNReal.ofReal ‖plane i.val.val‖) ≤
      ENNReal.ofReal ep)
    (hcollision : (∑' i : ↥(embeddedᶜ), ENNReal.ofReal ‖plane i.val‖) ≤ ENNReal.ofReal ec) :
    ‖(∑' i, torus i) - ∑' i, plane i‖ ≤ R + et + ep + ec := by
  have hbound {I : Type} (f : I → ℂ) {B : ℝ} (hB : 0 ≤ B)
      (h : (∑' i, ENNReal.ofReal ‖f i‖) ≤ ENNReal.ofReal B) :
      Summable f ∧ ‖∑' i, f i‖ ≤ B := by
    obtain ⟨hs, hb⟩ := torusFirstStep_summable_of_ofReal_le (fun i => norm_nonneg (f i))
      ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal hB] at hb
    exact ⟨hs.of_norm, (norm_tsum_le_tsum_norm hs).trans hb⟩
  obtain ⟨ht', htb⟩ := hbound (fun i : ↥(regularᶜ) => torus i.val) het htail
  have hpb := (hbound (fun i : {i : embedded // i.val ∉ small} => plane i.val.val) hep hsize).2
  have hcb := (hbound (fun i : ↥(embeddedᶜ) => plane i.val) hec hcollision).2
  have split {I : Type} (f : I → ℂ) (s : Set I)
      (hs : Summable (fun i : s => f i.val)) (hc : Summable (fun i : ↥(sᶜ) => f i.val)) :
      (∑' i, f i) = (∑' i : s, f i.val) + (∑' i : ↥(sᶜ), f i.val) := by
    rw [← (Equiv.Set.sumCompl s).tsum_eq f]
    exact Summable.tsum_sum hs hc
  have hsplitPlane {I : Type} (f : I → ℂ) (hf : Summable f) (s : Set I) :=
    split f s (hf.comp_injective Subtype.val_injective) (hf.comp_injective Subtype.val_injective)
  have hpe : (∑' i : embedded, plane i.val) =
      (∑' i : {i : embedded // i.val ∈ small}, plane i.val.val) +
      (∑' i : {i : embedded // i.val ∉ small}, plane i.val.val) :=
    hsplitPlane (fun i : embedded => plane i.val)
      (hp.of_norm.comp_injective Subtype.val_injective) (Subtype.val ⁻¹' small)
  rw [split torus regular ht.of_norm ht', hsplitPlane plane hp.of_norm embedded, hpe]
  calc
    _ = ‖(((∑' i : regular, torus i.val) -
          ∑' i : {i : embedded // i.val ∈ small}, plane i.val.val) +
        (∑' i : ↥(regularᶜ), torus i.val) -
          (∑' i : {i : embedded // i.val ∉ small}, plane i.val.val)) -
          ∑' i : ↥(embeddedᶜ), plane i.val‖ := by congr 1; abel
    _ ≤ _ :=
      (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hreg htb)) hpb))
        hcb)

/-- Source-weighted counterpart of the rooted vacuum comparison.
Both sums use the original signed coefficients. The torus row is centered
before summation, so it already carries a source occurrence when nonzero.
The planar partition first removes colliding footprints, then large
embedded interaction patterns. Free inputs remain labelled in both sums.
The four constants give one estimate on the original closed disc.
The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVDisc_le_of_regular_and_tails
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar)
    {Cf : FirstStepFamilyConstants}
    (Kf : FirstStepFamilyData (DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar) Cf)
    (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : Finset CoefficientRgEdge) (ρ a c Cr Ct Cp Cc : ℝ)
    (hCt : 0 ≤ Ct) (hCp : 0 ≤ Cp) (hCc : 0 ≤ Cc) :
    let S := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let IT := FirstTreeInputTupleIndex (TorusFirstTreesInput T S)
    let IP := FirstTreeInputTupleIndex (FirstSourceFiniteInput E)
    let torus (A : CoefficientRgFiniteSource E) (i : IT) :=
      (hmsosSampledUVTupleSource i.2 (torusFirstStepProjectSources T E A) -
        hmsosSampledUVTupleSource i.2 0) *
          hmsosSampledUVTupleCoefficient F β ξ T hT w y (sourceFastSetup fast z) i ∅
    let plane (A : CoefficientRgFiniteSource E) (i : IP) :=
      hmsosMovingFirstStepSourceSummand Q Kf L packing sites z E A ∅ i
    let threshold := a * (T.scale : ℝ)
    let regular : Set IT := {i | ∀ v P, i.2 v = Sum.inl P → (rgTorusPatternSize P : ℝ) < threshold}
    let support (p : FirstSourceFiniteInput E) := p.elim
      (fun P => rgPlanarPatternSupportFinset P.1) (fun e => firstSourceFreeSupport e.val)
    let embedded : Set IP := {i | Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (((Finset.univ.biUnion (support ∘ i.2)).image Prod.fst : Finset HexCoord) : Set HexCoord)}
    let small : Set IP := {i | ∀ v P, i.2 v = Sum.inl P → (rgPlanarPatternSize P.1 : ℝ) < threshold}
    let rate := Real.exp (-c * Real.sqrt (T.scale : ℝ))
    (∀ A, ‖A‖ ≤ ρ →
      Summable (fun i : regular => ‖torus A i.val‖) ∧
      Summable (fun i => ‖plane A i‖) ∧
      ‖(∑' i : regular, torus A i.val) -
        ∑' i : {i : embedded // i.val ∈ small}, plane A i.val.val‖ ≤ Cr * rate ∧
      (∑' i : ↥(regularᶜ), ENNReal.ofReal ‖torus A i.val‖) ≤ ENNReal.ofReal (Ct * rate) ∧
      (∑' i : {i : embedded // i.val ∉ small}, ENNReal.ofReal ‖plane A i.val.val‖) ≤
        ENNReal.ofReal (Cp * rate) ∧
      (∑' i : ↥(embeddedᶜ), ENNReal.ofReal ‖plane A i.val‖) ≤ ENNReal.ofReal (Cc * rate)) →
    ∀ A, ‖A‖ ≤ ρ →
      ‖(∑' i, torus A i) - ∑' i, plane A i‖ ≤ (Cr + Ct + Cp + Cc) * rate := by
  intro S IT IP torus plane threshold regular support embedded small rate hb A hA
  obtain ⟨ht, hp, hr, he, hs, hc⟩ := hb A hA
  have hrate : 0 ≤ rate := (Real.exp_pos _).le
  exact (sampledUV_sum_four_parts (torus A) (plane A) regular embedded small ht hp
    (mul_nonneg hCt hrate) (mul_nonneg hCp hrate) (mul_nonneg hCc hrate) hr he hs hc).trans_eq (by ring)

end TiltedIsing.Impl.Transfer

end
