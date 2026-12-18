-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedProjectionPhase
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSourceGridSeed
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSourceIdentification
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedTailProjection
import Mathlib.Tactic

/-! # The periodized planar source seed in physical site coordinates -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical ENNReal

/-- Periodize the signed, centered planar seed on the numbered physical
sites. Each output is projected independently. A collision contributes
zero to the exterior coefficient (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledUVPlanarSiteSeed
    [LinearOrder FieldOccurrence] {T : RGTorusShape} {n : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (y : Fin 3 → ℂ) (c : ℝ) (K : Finset FieldOccurrence → ℂ) : Algebra n :=
  let project (S : Finset FieldOccurrence) :=
    S.image (out.symm ∘ quotientHex (rgPeriodLattice T.basis) ∘ hmsosSampledUVOutputVertex)
  let phase := hmsosSampledUVPlanarProjectionPhase out y c
  ∑ U : Finset (Fin (2 * n)), (∑' S : project ⁻¹' {U},
    if S.val.card = U.card then phase S.val * K S.val else 0) • monomialBasis n U

private theorem sampledUV_planarSiteSeed_coordinate
    [LinearOrder FieldOccurrence] {T : RGTorusShape} {n : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (y : Fin 3 → ℂ) (c : ℝ) (K : Finset FieldOccurrence → ℂ)
    (U : Finset (Fin (2 * n))) :
    let project (S : Finset FieldOccurrence) :=
      S.image (out.symm ∘ quotientHex (rgPeriodLattice T.basis) ∘ hmsosSampledUVOutputVertex)
    (monomialBasis n).coord U (hmsosSampledUVPlanarSiteSeed out y c K) =
      ∑' S : project ⁻¹' {U}, if S.val.card = U.card then
        hmsosSampledUVPlanarProjectionPhase out y c S.val * K S.val else 0 := by
  intro project
  unfold hmsosSampledUVPlanarSiteSeed
  rw [map_sum, Finset.sum_eq_single U]
  · simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
    rfl
  · intro V _ hVU
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hVU.symm]
  · simp

set_option backward.isDefEq.respectTransparency false in
private theorem sampledUV_planarProjection_exchange
    {I O : Type*} (project : Finset FieldOccurrence → O) (degree : O → ℕ)
    (phase : Finset FieldOccurrence → ℂ) (hphase : ∀ S, ‖phase S‖ ≤ 1)
    (row : I → Finset FieldOccurrence → ℂ) (K : Finset FieldOccurrence → ℂ)
    (hK : ∀ S, HasSum (fun i => row i S) (K S))
    {q : ℝ} (hq : 0 < q) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hmass : (∑' i, ∑' S, ENNReal.ofReal (q ^ S.card * ‖row i S‖)) ≤ B) (U : O) :
    let planar (i : I) := ∑' S : project ⁻¹' {U},
      if S.val.card = degree (project S.val) then phase S.val * row i S.val else 0
    Summable (fun i => ‖planar i‖) ∧
      (∑' S : project ⁻¹' {U}, if S.val.card = degree U then phase S.val * K S.val else 0) =
        ∑' i, planar i := by
  intro planar
  let J := project ⁻¹' ({U} : Set O)
  let key (a : I × Finset FieldOccurrence) := project a.2
  let entry (i : I) (S : J) :=
    if S.val.card = degree (project S.val) then phase S.val * row i S.val else 0
  let e : I × J ≃ key ⁻¹' {U} :=
    { toFun := fun a => ⟨(a.1, a.2.val), a.2.property⟩
      invFun := fun a => (a.val.1, ⟨a.val.2, a.property⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum : Summable fun a : I × J => ‖entry a.1 a.2‖ := by
    have h := (hmsosSampledUVPlanarTail_projectedMass_le project degree row
      (fun _ => phase) (fun _ => hphase) hq hB hmass).1 U
    change Summable ((fun a : key ⁻¹' {U} => ‖if a.val.2.card = degree (key a.val)
      then phase a.val.2 * row a.val.1 a.val.2 else 0‖) ∘ e)
    exact e.summable_iff.mpr h
  have hRows := (summable_prod_of_nonneg (fun a : I × J => norm_nonneg (entry a.1 a.2))).mp hsum
  have hp : Summable (fun i => ‖planar i‖) :=
    hRows.2.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => norm_tsum_le_tsum_norm (hRows.1 i))
  refine ⟨hp, ?_⟩
  have hs (S : J) : (∑' i, entry i S) =
      if S.val.card = degree U then phase S.val * K S.val else 0 := by
    have heq : project S.val = U := S.property
    simp only [entry, heq]
    split_ifs
    · rw [tsum_mul_left, (hK S.val).tsum_eq]
    · exact tsum_zero
  have hCols : ∀ S : J, Summable (fun i => entry i S) := fun S =>
    hsum.of_norm.comp_injective (i := fun i => (i, S)) (fun _ _ h => congrArg Prod.fst h)
  simp_rw [← hs]
  change (∑' S : J, ∑' i, entry i S) = ∑' i, ∑' S : J, entry i S
  exact Summable.tsum_comm' (f := entry) hsum.of_norm (fun i => (hRows.1 i).of_norm) hCols

/-- Absolute summability allows the signed planar output-period sum of the
physical seed to be evaluated before or after the labelled input sum
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPlanarSiteSeed_coordinate_of_hasSum
    [LinearOrder FieldOccurrence] {I : Type*} {T : RGTorusShape} {n : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (y : Fin 3 → ℂ) {c : ℝ} (hc : |c| ≤ 1)
    (row : I → Finset FieldOccurrence → ℂ) (K : Finset FieldOccurrence → ℂ)
    (hK : ∀ S, HasSum (fun i => row i S) (K S))
    {q : ℝ} (hq : 0 < q) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hmass : (∑' i, ∑' S, ENNReal.ofReal (q ^ S.card * ‖row i S‖)) ≤ B)
    (U : Finset (Fin (2 * n))) :
    let project (S : Finset FieldOccurrence) :=
      S.image (out.symm ∘ quotientHex (rgPeriodLattice T.basis) ∘ hmsosSampledUVOutputVertex)
    let phase := hmsosSampledUVPlanarProjectionPhase out y c
    let planar (i : I) := ∑' S : project ⁻¹' {U},
      if S.val.card = (project S.val).card then phase S.val * row i S.val else 0
    Summable (fun i => ‖planar i‖) ∧
      (monomialBasis n).coord U (hmsosSampledUVPlanarSiteSeed out y c K) = ∑' i, planar i := by
  intro project phase planar
  obtain ⟨hs, he⟩ := sampledUV_planarProjection_exchange project Finset.card phase
    (hmsosSampledUVPlanarProjectionPhase_norm_le out y hc) row K hK hq hB hmass U
  exact ⟨hs, (sampledUV_planarSiteSeed_coordinate out y c K U).trans he⟩

set_option backward.isDefEq.respectTransparency false in
/-- The projected planar seed changes by the same exterior degree factor
as the torus coordinate under an external leg rescaling. This uses the
degree test in the physical projection (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPlanarSiteSeed_coordinate_scale
    [LinearOrder FieldOccurrence] {T : RGTorusShape} {n : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (y : Fin 3 → ℂ) (a c : ℝ) (K : Finset FieldOccurrence → ℂ)
    (U : Finset (Fin (2 * n))) :
    (monomialBasis n).coord U (hmsosSampledUVPlanarSiteSeed out y (a * c) K) =
      (a : ℂ) ^ U.card * (monomialBasis n).coord U (hmsosSampledUVPlanarSiteSeed out y c K) := by
  let project (S : Finset FieldOccurrence) :=
    S.image (out.symm ∘ quotientHex (rgPeriodLattice T.basis) ∘ hmsosSampledUVOutputVertex)
  rw [sampledUV_planarSiteSeed_coordinate, sampledUV_planarSiteSeed_coordinate, ← tsum_mul_left]
  apply tsum_congr
  intro S
  by_cases h : S.val.card = U.card
  · have he : project S.val = U := S.property
    simp only [ite_eq_left h, hmsosSampledUVPlanarProjectionPhase]
    change (if S.val.card = (project S.val).card then _ else _) * _ =
      _ * ((if S.val.card = (project S.val).card then _ else _) * _)
    simp only [he, h, ite_true, Complex.ofReal_mul, mul_pow]
    ring
  · simp only [ite_eq_right h, mul_zero]

/-- The same moving bulk source coefficients, projected to the site's
numbering, give the signed planar tuple rows used in the UV comparison.
The source-part identification is taken on the chosen finite support. -/
theorem hmsosSampledUVPlanarSiteSeed_coordinate_of_movingRows
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (member : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {T : RGTorusShape} (y : Fin 3 → ℂ) {c : ℝ} (hc : |c| ≤ 1)
    {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E)
    (kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    {q : ℝ} (hq : 0 < q) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (U : Finset (Fin (2 * torusFirstStepSiteCount T))) :
    let out := torusFirstStepImageSiteEquiv T
    let project (S : Finset FieldOccurrence) :=
      S.image (out.symm ∘ quotientHex (rgPeriodLattice T.basis) ∘ hmsosSampledUVOutputVertex)
    let raw (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E)) (S : Finset FieldOccurrence) :=
      hmsosMovingFirstStepSourceSummand Q D L M sites member E A S i
    let K := fun S => coefficientRgFirstStepSourcePart kernel A S
    let row i := ∑' S : project ⁻¹' {U}, if S.val.card = (project S.val).card then
      hmsosSampledUVPlanarProjectionPhase out y c S.val * raw i S.val else 0
    (∀ S, HasSum (fun i => raw i S) (K S)) →
    (∑' i, ∑' S, ENNReal.ofReal (q ^ S.card * ‖raw i S‖)) ≤ B →
    Summable (fun i => ‖row i‖) ∧
      (monomialBasis (torusFirstStepSiteCount T)).coord U (hmsosSampledUVPlanarSiteSeed out y c K) =
        ∑' i, row i := by
  intro out project raw K row hK hmass
  exact hmsosSampledUVPlanarSiteSeed_coordinate_of_hasSum out y hc raw K hK hq hB hmass U

end TiltedIsing.Impl.Transfer

end
