-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledRetainedPrefix
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRegularSummation
public import TiltedIsing.Impl.RG.CoefficientRgSourceFirstStepTie
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses

import Mathlib.Tactic

/-! # Signed scalar readouts of the physical first integration -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped Classical FirstSourceGaussianBanach

/-- The centered finite ultraviolet scalar before the sampled shell prefix.
It is the empty exterior coordinate of the finite logarithm at the
projected amplitude, centered at zero (eq. (5.40) [`eq:finite-source-shell-difference`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] noncomputable def hmsosSampledUVScalar
    (F : RGAdmissible (ℝ × ℝ)) (β : ℝ) (ξ : ℝ × ℝ)
    (T : RGTorusShape) (hT : T ∈ F.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (P : PhysicalDispersionSetup) (E : Finset CoefficientRgEdge)
    (A : CoefficientRgFiniteSource E) : ℂ :=
  let scalar := grassmannScalarPart (Fintype.card (hmsosStoppedSlow T y P))
  let log (B : RGTorusEdgeOrbit T → ℂ) := ∑' r, hmsosSampledSourceUVOrder F β ξ T hT w y P B r
  scalar (log (torusFirstStepProjectSources T E A)) - scalar (log 0)

set_option backward.isDefEq.respectTransparency false in
/-- The physical finite ultraviolet scalar is the signed torus tuple sum.
At each activity order the finite sum retains both labelled branches and
their logarithmic factorial (eq. (5.40) [`eq:finite-source-shell-difference`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledUVScalar_eq_torusRows_of_summable
    (F : RGAdmissible (ℝ × ℝ)) (β : ℝ) (ξ : ℝ × ℝ)
    (T : RGTorusShape) (hT : T ∈ F.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (P : PhysicalDispersionSetup)
    (hχ : ∀ i, physicalDispersionCutoff P (hmsosStoppedMomentum T y i) ≤ 1)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) :
    let Aₜ := torusFirstStepProjectSources T E A
    let term (i : HmsosSampledUVTorusTuple T E) :=
      (hmsosSampledUVTupleSource i.2 Aₜ - hmsosSampledUVTupleSource i.2 0) *
        hmsosSampledUVTupleCoefficient F β ξ T hT w y P i ∅
    Summable (hmsosSampledSourceUVOrder F β ξ T hT w y P Aₜ) →
    Summable (hmsosSampledSourceUVOrder F β ξ T hT w y P 0) →
    Summable (fun i => ‖term i‖) →
    hmsosSampledUVScalar F β ξ T hT w y P E A = ∑' i, term i := by
  intro Aₜ term hA hzero hterm
  let f a := hmsosSampledSourceUVOrder F β ξ T hT w y P a
  let scalar := (grassmannScalarPart (Fintype.card (hmsosStoppedSlow T y P))).toContinuousLinearMap
  let S := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  have hsupp (e : RGTorusEdgeOrbit T) (he : e ∉ S) : Aₜ e = 0 := by
    unfold Aₜ torusFirstStepProjectSources
    apply Finset.sum_eq_zero
    intro x _
    exact ite_eq_right (fun hx => he (Finset.mem_image.mpr ⟨x.val, x.property, hx⟩))
  change scalar (∑' r, f Aₜ r) - scalar (∑' r, f 0 r) = _
  rw [← map_sub, ← hA.tsum_sub hzero, scalar.map_tsum (hA.sub hzero)]
  let centered r := scalar (f Aₜ r - f 0 r)
  change (∑' r, centered r) = _
  have hcenter : Summable centered := (hA.sub hzero).mapL scalar
  have h₀ : centered 0 = 0 := by
    simp [centered, f, hmsosSampledSourceUVOrder, firstSourceOrdinaryLogCoefficient]
  have hsum := hcenter.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, h₀, zero_add] at hsum
  rw [← hsum, hterm.of_norm.tsum_sigma]
  simp only [tsum_fintype]
  refine tsum_congr fun r => ?_
  change scalar (f Aₜ (r + 1) - f 0 (r + 1)) = _
  simp only [f, hmsosSampledSourceUVOrder_eq_siteReadout F β ξ T hT w y P hχ, ← map_sub]
  change grassmannScalarPart _ (ExteriorAlgebra.map (hmsosSampledUVSiteReadout T y P) _) = _
  rw [grassmannScalarPart_exteriorMap]
  exact hmsosCanonicalSampledUVIncrement_coordinate_eq_markedRows F β ξ T hT w y P
    S Aₜ hsupp r ∅

/-- Taking the sampled prefix and rescaling the terminal fields leave the
centered finite ultraviolet scalar intact (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledUVReadout_eq_scalar
    (F : RGAdmissible (ℝ × ℝ)) (β : ℝ) (ξ : ℝ × ℝ)
    (T : RGTorusShape) (hT : T ∈ F.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (P : PhysicalDispersionSetup) {m : ℕ}
    (G : HmsosCanonicalSampledSourcePrefix (Fintype.card (hmsosStoppedSlow T y P)) m)
    (polynomial : (RGTorusEdgeOrbit T → ℂ) → Algebra 2) (Z N t : ℂ)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) :
    (((hmsosCanonicalSampledPhysicalTerminalMoments F β ξ T hT w y P G).toReadouts
      polynomial).rescale Z N t).ultraviolet E A = hmsosSampledUVScalar F β ξ T hT w y P E A :=
  rfl

/-- The ultraviolet scalar in the rescaled sampled retained readout is the
centered signed torus tuple sum (eq. (5.40) [`eq:finite-source-shell-difference`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledUVReadout_eq_torusRows_of_summable
    (F : RGAdmissible (ℝ × ℝ)) (β : ℝ) (ξ : ℝ × ℝ)
    (T : RGTorusShape) (hT : T ∈ F.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (P : PhysicalDispersionSetup)
    (hχ : ∀ i, physicalDispersionCutoff P (hmsosStoppedMomentum T y i) ≤ 1)
    {m : ℕ}
    (G : HmsosCanonicalSampledSourcePrefix (Fintype.card (hmsosStoppedSlow T y P)) m)
    (polynomial : (RGTorusEdgeOrbit T → ℂ) → Algebra 2) (Z N t : ℂ)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) :
    let Aₜ := torusFirstStepProjectSources T E A
    let term (i : HmsosSampledUVTorusTuple T E) :=
      (hmsosSampledUVTupleSource i.2 Aₜ - hmsosSampledUVTupleSource i.2 0) *
        hmsosSampledUVTupleCoefficient F β ξ T hT w y P i ∅
    Summable (hmsosSampledSourceUVOrder F β ξ T hT w y P Aₜ) →
    Summable (hmsosSampledSourceUVOrder F β ξ T hT w y P 0) →
    Summable (fun i => ‖term i‖) →
    (((hmsosCanonicalSampledPhysicalTerminalMoments F β ξ T hT w y P G).toReadouts
      polynomial).rescale Z N t).ultraviolet E A = ∑' i, term i := by
  rw [hmsosSampledUVReadout_eq_scalar]
  exact hmsosSampledUVScalar_eq_torusRows_of_summable F β ξ T hT w y P hχ E A

/-- At the bulk kernel tied to the moving physical first integration, the
field-free projected source term is the original signed planar tuple
sum. This uses the same bulk kernel at every exterior support, specialized
here to the empty support (Theorem 5.34 [`thm:bulk-source-functional`]). -/
theorem hmsosSampledUVReadout_eq_planarRows_of_hasSum
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {ι : Type} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (member : ι)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (hkernel : ∀ S, HasSum (hmsosMovingFirstStepSourceSummand Q D L M sites member E A S)
      (coefficientRgFirstStepSourcePart kernel A S)) :
    coefficientRgFirstStepUltravioletSource kernel E A =
      ∑' i, hmsosMovingFirstStepSourceSummand Q D L M sites member E A ∅ i :=
  (hkernel ∅).tsum_eq.symm

/-- Transfer a closed-disc comparison of the literal tuple rows to the
finite sampled scalar and the physical bulk ultraviolet scalar. The
bulk tie is read on the same disc, using any strictly larger radius on
which its signed coefficient series converges. This is the ultraviolet
inequality used by the scalar-pieces consumer (eq. (5.40) [`eq:finite-source-shell-difference`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledUVReadout_le_of_tupleDisc
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar)
    {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData (DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar) C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (E : Finset CoefficientRgEdge) (ρ R B c : ℝ) (hρ : ρ < R)
    (hχ : ∀ i, physicalDispersionCutoff (sourceFastSetup fast z) (hmsosStoppedMomentum T y i) ≤ 1)
    {m : ℕ}
    (G : HmsosCanonicalSampledSourcePrefix
      (Fintype.card (hmsosStoppedSlow T y (sourceFastSetup fast z))) m)
    (polynomial : (RGTorusEdgeOrbit T → ℂ) → Algebra 2) (Z N t : ℂ) :
    let P := sourceFastSetup fast z
    let torus (A : CoefficientRgFiniteSource E) (i : HmsosSampledUVTorusTuple T E) :=
      (hmsosSampledUVTupleSource i.2 (torusFirstStepProjectSources T E A) -
        hmsosSampledUVTupleSource i.2 0) *
        hmsosSampledUVTupleCoefficient F β ξ T hT w y P i ∅
    let plane (A : CoefficientRgFiniteSource E) :=
      hmsosMovingFirstStepSourceSummand Q D L M sites z E A ∅
    let S := ((hmsosCanonicalSampledPhysicalTerminalMoments F β ξ T hT w y P G).toReadouts
      polynomial).rescale Z N t
    Summable (hmsosSampledSourceUVOrder F β ξ T hT w y P 0) →
    (∀ A : CoefficientRgFiniteSource E, ‖A‖ < R → ∀ U,
      HasSum (hmsosMovingFirstStepSourceSummand Q D L M sites z E A U)
        (coefficientRgFirstStepSourcePart kernel A U)) →
    (∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ ρ →
      Summable (hmsosSampledSourceUVOrder F β ξ T hT w y P (torusFirstStepProjectSources T E A)) ∧
      Summable (fun i => ‖torus A i‖) ∧
      ‖(∑' i, torus A i) - ∑' i, plane A i‖ ≤ B * Real.exp (-c * Real.sqrt (T.scale : ℝ))) →
    ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ ρ →
      ‖S.ultraviolet E A - coefficientRgFirstStepUltravioletSource kernel E A‖ ≤
        B * Real.exp (-c * Real.sqrt (T.scale : ℝ)) := by
  intro P torus plane S hzero hbulk hdisc A hA
  obtain ⟨hsum, htorus, hbound⟩ := hdisc A hA
  rw [hmsosSampledUVReadout_eq_torusRows_of_summable F β ξ T hT w y P hχ
    G polynomial Z N t E A hsum hzero htorus,
    hmsosSampledUVReadout_eq_planarRows_of_hasSum Q D L M sites z kernel E A
      (hbulk A (hA.trans_lt hρ))]
  exact hbound

end TiltedIsing.Impl.Transfer

end
