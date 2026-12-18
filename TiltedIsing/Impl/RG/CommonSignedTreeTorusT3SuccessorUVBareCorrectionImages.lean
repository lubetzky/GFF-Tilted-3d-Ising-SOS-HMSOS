-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSelectedLines
public import TiltedIsing.Impl.RG.InfraredTorusImageTranslation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSexticSelfSection
import TiltedIsing.Impl.RG.JetKernelLowFourierSupport
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartCorrection

/-! # Plane images of the bare cutoff-zero correction pair -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Weak51
open scoped ContDiff

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]

private theorem cutoffZero_pairing_eq_inverse
    (O : AdaptedInfraredCutoffData) (w : Fin 2) (b a : Pt) :
    (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
        ((jetBlackLabel w, JetMultiIndex.zero), b) ((jetWhiteLabel w, JetMultiIndex.zero), a) =
      shellInverseFourierInterpolation (vacuumPlanarSectionDiagonal O 0 w)
        (rgIntegerDisplacement (b - a)) := by
  let H := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)
  have ht := H.translate a
    ((jetBlackLabel w, JetMultiIndex.zero), b - a) ((jetWhiteLabel w, JetMultiIndex.zero), 0)
  simp only [sub_add_cancel, zero_add] at ht
  change H.value _ _ = _
  rw [ht]
  simpa only [jetLegMultiplier_zero, one_mul] using
    vacuumPlanarSpatial_line_eq_inverse O (vacuumPlanarSectionDiagonal O 0)
      w JetMultiIndex.zero (b - a)

/-- At any specified lifts, dephase the original quotient pairing of
the bare UV correction and split its image sum at a finite period
window. Each term uses the actual independent cutoff-zero plane pairing.
The principal term has boundary character one. -/
theorem physicalT3_bareCorrectionPair_sub_plane_eq_images_of_memberReserves
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves P O M) (w : Fin 2)
    (hτ : ∀ x, ‖G.flavorTwist O w x‖ = 1) (b a : Pt)
    (W : Finset Γ[T]) :
    let τ := G.flavorTwist O w
    let g := vacuumPlanarSectionDiagonal O 0
    let pair (x y : Pt) := (sourceRGShellPairing O g).value
      ((jetBlackLabel w, JetMultiIndex.zero), x) ((jetWhiteLabel w, JetMultiIndex.zero), y)
    let term (γ : Γ[T]) := τ γ.val * pair (b + γ.val) a
    (τ (b - a))⁻¹ * finiteVolumeBBFGridPairing Γ[T] (G.flavorTwist O) g
        (w, JetMultiIndex.zero, (b : Q[T])) (w, JetMultiIndex.zero, (a : Q[T])) -
        pair b a =
      (∑ γ ∈ W.erase 0, term γ) +
        ∑' γ : {γ : Γ[T] // γ ∉ W.erase 0 ∧ γ ≠ 0}, term γ.val := by
  intro τ g pair term
  let f := g w
  let kernel (x : Pt) := shellInverseFourierInterpolation f (rgIntegerDisplacement x)
  have hband (q : ℝ × ℝ) (h : f q ≠ 0) : ‖q‖ < Real.pi := by
    have hneq : physicalTorusUVLocalCorrection P O 0 w q ≠ 0 :=
      (vacuumPlanarSectionDiagonal_absorb P O 0 w q) ▸ div_ne_zero h ((hM 0 w).1 q)
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans_lt ((hM 0 w).2.1 q hneq)
  have hf : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (vacuumPlanarSectionDiagonal O 0 w)
    rw [vacuumPlanarSpatial_sectionDiagonal_zero]
    exact (movingNativeCorrection_regular O w).1
  have hseam (x : Fin 2 → ℝ) (hx : ∃ i, 1 / 2 ≤ |x i|) : infraredUnitChart f x = 0 := by
    obtain ⟨i, hi⟩ := hx
    let q := (2 * Real.pi * x 0, 2 * Real.pi * x 1)
    have hpi : |2 * Real.pi| = 2 * Real.pi := abs_of_nonneg (by positivity)
    have hi' : Real.pi ≤ 2 * Real.pi * |x i| := by nlinarith [Real.pi_pos]
    have h₀ : 2 * Real.pi * |x 0| ≤ ‖q‖ := by
      simpa only [q, Real.norm_eq_abs, abs_mul, hpi] using norm_fst_le q
    have h₁ : 2 * Real.pi * |x 1| ≤ ‖q‖ := by
      simpa only [q, Real.norm_eq_abs, abs_mul, hpi] using norm_snd_le q
    have hq : Real.pi ≤ ‖q‖ := by
      fin_cases i
      · exact hi'.trans h₀
      · exact hi'.trans h₁
    change f q = 0
    by_contra h
    exact (not_lt_of_ge hq) (hband q h)
  have hs : Summable (fun x => ‖kernel x‖) := jetSmoothKernel_lattice_summable f hf hseam
  have ht (γ : Γ[T]) : term γ = τ γ.val * kernel (b - a + γ.val) := by
    have hp : pair (b + γ.val) a = kernel (b + γ.val - a) :=
      cutoffZero_pairing_eq_inverse O w (b + γ.val) a
    change τ γ.val * pair (b + γ.val) a = _
    rw [hp, show b + γ.val - a = b - a + γ.val by abel]
  have hts : Summable term := by
    apply Summable.of_norm
    have hτ' (x : Pt) : ‖τ x‖ = 1 := hτ x
    simp only [ht, norm_mul, hτ', one_mul]
    exact hs.comp_injective (i := fun γ : Γ[T] => b - a + γ.val)
      (fun _ _ he => Subtype.ext (add_left_cancel he))
  have hfourier := infraredSymbol_lattice_fourier f hf.continuous hseam hs.of_norm
  have hgrid :
      (τ (b - a))⁻¹ * finiteVolumeBBFGridPairing Γ[T] (G.flavorTwist O) g
          (w, JetMultiIndex.zero, (b : Q[T])) (w, JetMultiIndex.zero, (a : Q[T])) =
        ∑' γ : Γ[T], term γ := by
    have hp := infraredTorusImageCovariance_fourier_of_lattice_fourier Γ[T] τ hτ kernel hs f
      hfourier (infraredTorusImageEquiv Γ[T] (((b - a : Pt) : Q[T]), 0))
    have hform : jetFiniteVolumeShellJet Γ[T] τ f w JetMultiIndex.zero JetMultiIndex.zero
        ((b - a : Pt) : Q[T]) =
        infraredTorusImageCovariance Γ[T] τ kernel
          (infraredTorusImageEquiv Γ[T] (((b - a : Pt) : Q[T]), 0)) := by
      rw [hp]
      simp only [jetFiniteVolumeShellJet, jetShellJetSymbol, jetLegMultiplier_zero, one_mul]
    rw [finiteVolumeBBFGridPairing, ite_eq_left rfl, ← QuotientAddGroup.mk_sub, finiteVolumeJetGaugeShell,
      hform, infraredTorusImageCovariance_lift, infraredTwistedPeriodization_gauge]
    change infraredTorusImageCovariance Γ[T] τ kernel (b - a) = _
    rw [infraredTorusImageCovariance_eq_image_sum]
    exact tsum_congr fun γ => (ht γ).symm
  have hzero : term 0 = pair b a := by simp [term]
  let U := W.erase 0
  have hpart := hts.sum_add_tsum_compl (s := insert (0 : Γ[T]) U)
  rw [Finset.sum_insert (by simp [U]), hzero] at hpart
  rw [hgrid, ← hpart]
  have he :
      (∑' γ : {γ : Γ[T] // γ ∉ insert (0 : Γ[T]) U}, term γ.val) =
        ∑' γ : {γ : Γ[T] // γ ∉ U ∧ γ ≠ 0}, term γ.val := by
    let e := Equiv.subtypeEquivRight
      (fun γ : Γ[T] => show γ ∉ insert (0 : Γ[T]) U ↔ γ ∉ U ∧ γ ≠ 0 by
        simp only [Finset.mem_insert, not_or, and_comm])
    exact e.tsum_eq (fun γ => term γ.val)
  change pair b a + (∑ γ ∈ U, term γ) +
      (∑' γ : {γ : Γ[T] // γ ∉ insert (0 : Γ[T]) U}, term γ.val) - pair b a =
    (∑ γ ∈ U, term γ) + ∑' γ : {γ : Γ[T] // γ ∉ U ∧ γ ≠ 0}, term γ.val
  rw [he]
  ring

/-- Compare the marked cutoff-zero pair to the lower factor of the
actual independent plane sextic address, with the same signed test on
both sides. The test can include the upper quartic vertex and the local
and sampled receiving terms. -/
theorem physicalT3_planeSexticSelf_testedFactor_sub_eq_images_of_memberReserves
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves P O M) (w : Fin 2)
    (hτ : ∀ x, ‖G.flavorTwist O w x‖ = 1) (b a : Pt)
    {f : GaussianOccurrenceFamily (Fin 1) (1 + 1 + 4)}
    {S : Finset (Fin (1 + 1) → JetLeg × Pt)}
    (v : PhysicalT3ProductionVertex f [] S) (hf : (f.words 0).length = 6)
    (hb : v.2.2.1.val 0 = ((jetBlackLabel w, JetMultiIndex.zero), b))
    (ha : v.2.2.1.val 1 = ((jetWhiteLabel w, JetMultiIndex.zero), a))
    (test : ℂ) (W : Finset Γ[T]) :
    let τ := G.flavorTwist O w
    let g := vacuumPlanarSectionDiagonal O 0
    let p (x y : Pt) := (sourceRGShellPairing O g).value
      ((jetBlackLabel w, JetMultiIndex.zero), x) ((jetWhiteLabel w, JetMultiIndex.zero), y)
    let term (γ : Γ[T]) := τ γ.val * p (b + γ.val) a
    let weight := (Equiv.Perm.sign v.2.1 : ℂ) * f.wickSign / (Nat.factorial 6 : ℂ)
    let torus := (τ (b - a))⁻¹ * finiteVolumeBBFGridPairing Γ[T] (G.flavorTwist O) g
      (w, JetMultiIndex.zero, (b : Q[T])) (w, JetMultiIndex.zero, (a : Q[T]))
    test * (weight * torus) - test * physicalT3PlaneVertexFactor (sourceRGShellPairing O g).value v =
      (test * weight) * ((∑ γ ∈ W.erase 0, term γ) +
        ∑' γ : {γ : Γ[T] // γ ∉ W.erase 0 ∧ γ ≠ 0}, term γ.val) := by
  intro τ g p term weight torus
  have h := physicalT3_bareCorrectionPair_sub_plane_eq_images_of_memberReserves G P O hM w hτ b a W
  change torus - p b a = _ at h
  rw [physicalT3_planeSexticSelf_vertexFactor_eq_pairing _ v hf, hb, ha, ← h]
  change test * (weight * torus) - test * (weight * p b a) = _
  ring

end TiltedIsing.Impl.RG.Packet3
