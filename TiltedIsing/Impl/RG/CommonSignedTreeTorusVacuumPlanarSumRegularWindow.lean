-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowNonvanishing
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindow
import TiltedIsing.Impl.RG.FirstSourcesWindowInputs
import TiltedIsing.Impl.RG.TorusFirstTreesProjectedInputs
import TiltedIsing.Impl.RG.BulkFirstStepGaussianContinuity
import Mathlib.Tactic

/-! # Regularity of the actual two-cutoff planar site windows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach Topology

noncomputable local instance vacuumPlanarRegularWindowRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

/-- A finite set of triangles admits finitely many planar interaction patterns and free edges. -/
theorem vacuumPlanarWindowInput_finite (W : Finset HexVertex) :
    {P : TorusFirstTreesPlanarInput | P.support ⊆ W}.Finite := by
  classical
  let L := {P : RGPlanarPattern | rgPlanarPatternSupportFinset P ⊆ W}
  let R := {e : TorusFirstTreesPlanarSourceEdge | e.val.1 ∈ W ∧ e.val.2 ∈ W}
  have hL : L.Finite := firstSource_patterns_in_window_finite W
  have hR : R.Finite := by
    apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    apply (W.product W).finite_toSet.subset
    rintro _ ⟨e, he, rfl⟩
    exact Finset.mem_product.mpr he
  apply ((hL.image (Sum.inl : RGPlanarPattern → TorusFirstTreesPlanarInput)).union
    (hR.image (Sum.inr : TorusFirstTreesPlanarSourceEdge → TorusFirstTreesPlanarInput))).subset
  intro P hP
  cases P with
  | inl P => exact Or.inl ⟨P,hP,rfl⟩
  | inr e =>
    change ({e.val.1,e.val.2} : Finset HexVertex) ⊆ W at hP
    exact Or.inr ⟨e, ⟨hP (by simp), hP (by simp)⟩, rfl⟩

/-- Every original planar endpoint supported in the site window is
included, once with its original planar label. -/
@[expose] noncomputable def vacuumPlanarWindowInputs (W : Finset HexVertex) :
    Finset TorusFirstTreesPlanarInput :=
  (vacuumPlanarWindowInput_finite W).toFinset

@[simp] theorem mem_vacuumPlanarWindowInputs (W : Finset HexVertex) (P : TorusFirstTreesPlanarInput) :
    P ∈ vacuumPlanarWindowInputs W ↔ P.support ⊆ W :=
  (vacuumPlanarWindowInput_finite W).mem_toFinset

private theorem vacuumPlanar_emptyAmplitude_le_split
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (a : ℝ) (ha : 0 ≤ a) (P : TorusFirstTreesPlanarInput) :
    ‖vacuumPlanarAllocatedAmplitude D β ξ w P []‖ ≤
      ∑ c, (if P.isRight then a else 1) * vacuumPlanarSplitCoefficient Q w c P := by
  cases P with
  | inl p =>
    simpa only [Sum.isRight_inl, Bool.false_eq_true, ite_false, one_mul] using
      vacuumPlanar_allocatedAmplitude_norm_le_sum_split Q w (.inl p) []
  | inr e =>
    simp only [vacuumPlanarAllocatedAmplitude, Sum.isRight_inr, eq_self, and_self, ite_true, norm_zero]
    exact Finset.sum_nonneg (fun _ _ => mul_nonneg ha (vacuumPlanarSplitCoefficient_nonneg Q _ _ _))

/-- On any finite original endpoint window the two base moments are
nonzero, using the same split patch coefficients and the two rooted
activity series. The rooted hypothesis is local in the window. -/
theorem physicalVacuumPlanarWindow_base_ne_zero_of_rootedActivity
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (m a : ℝ) (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M c P).2.2 K.weights).det ≠ 0)
    (hlocal : ∀ j w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w)
      (volume.prod volume))
    (hmass : ∀ j w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w q‖
        ∂(volume.prod volume)) ≤ m)
    (window : Finset HexVertex) {n : ℕ} (site : Fin n → HexCoord) (loc : HexVertex → Fin n)
    (hsite : ∀ x ∈ window, site (loc x) = torusFirstStepModeCoordinates x.1) :
    let f := physicalVacuumNativeLatticeRow S.family S.member O
    let act P := ∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c P
    let C (j : Fin 2) : Matrix (Fin n) (Fin n) ℂ := fun i l => f j (site i - site l)
    let X := ∑ P ∈ vacuumPlanarWindowInputs window, vacuumPlanarWindowInput loc
      (fun P => vacuumPlanarAllocatedAmplitude D β ξ K.weights P []) P
    (∀ j, ∀ x ∈ window, firstTreePatternSeries TorusFirstTreesPlanarInput.support
      act (vacuumPlanarAbsorbedLine (f j)) x ≠ ⊤) →
    ∀ j, gaussianCovarianceFunctional (C j) (NormedSpace.exp X) ≠ 0 := by
  intro f act C X hroot j
  have hb := vacuumPlanarWindow_logOrders_mass_of_activity Q S O j K hK u W B hGram
    L M m a hm ha hdet (hlocal j) (hmass j) window (vacuumPlanarWindowInputs window)
    (fun P hP => (mem_vacuumPlanarWindowInputs window P).mp hP) site loc hsite
    (fun P => vacuumPlanarAllocatedAmplitude D β ξ K.weights P [])
    (fun P _ => vacuumPlanar_emptyAmplitude_le_split Q K.weights a ha P)
  rw [vacuumPlanarWindow_moment_eq_exp_of_logOrderMass (C j) X
    (ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr (hroot j)) hb)]
  exact Complex.exp_ne_zero _

/-- The two nonzero site moments remain nonzero for the same sufficiently
fine momentum meshes at each fixed window. No uniform choice of mesh over
windows is used. -/
theorem vacuumPlanarSection_base_ne_zero_eventually_of_limit
    {n : ℕ} (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (R : ℝ) (site : Fin n → HexCoord) (Z : Algebra n)
    (hrow : ∀ j x, Tendsto (fun h => physicalVacuumPlanarSectionRow F z O R h j x) (𝓝[>] 0)
      (𝓝 (physicalVacuumNativeLatticeRow F z O j x))) :
    let C (h : ℝ) (j : Fin 2) : Matrix (Fin n) (Fin n) ℂ := fun a b =>
      physicalVacuumPlanarSectionRow F z O R h j (site a - site b)
    let D (j : Fin 2) : Matrix (Fin n) (Fin n) ℂ := fun a b =>
      physicalVacuumNativeLatticeRow F z O j (site a - site b)
    (∀ j, gaussianCovarianceFunctional (D j) Z ≠ 0) →
      ∀ᶠ h in 𝓝[>] 0, ∀ j, gaussianCovarianceFunctional (C h j) Z ≠ 0 := by
  intro C D hn
  rw [Filter.eventually_all]
  intro j
  have ht := firstBulkGaussian_tendsto_of_covariance (fun h => C h j) (D j)
    (fun a b => hrow j (site a - site b)) Z
  exact ht.eventually_ne (hn j)

end TiltedIsing.Impl.RG.Packet3

