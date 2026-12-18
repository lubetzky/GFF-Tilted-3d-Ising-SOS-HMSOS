-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkHistory
public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalGaussianScalar
public import TiltedIsing.Impl.RG.MovingFirstIntegrationGaussian
import all TiltedIsing.Impl.RG.CommonSignedTreePhysicalGaussianScalar
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVPartition
import Mathlib.Tactic

/-! # The outgoing determinant in the unnormalized Berezin calculation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Weak51
open scoped BigOperators

/-- Move the reference kinetic jet into the inverse covariance on the
regular retained carrier. The interaction stays inside the Berezin
integral. The determinant ratio uses the remaining cutoff at scale
(j+1), before the outgoing change of field units (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem physicalT2_gaussianAbsorption (A : AdaptedInfraredCutoffData) (j : ℕ) (z Z : ℂ)
    (M : Finset (Fin 2 × (ℝ × ℝ))) {n : ℕ} (enum : Fin n ≃ M)
    (hz : ‖z‖ ≤ 1/4)
    (hM : ∀ m ∈ M, m.2 ≠ 0 ∧ nativeAdaptedInfraredCutoff A (j+1) m.2 ≠ 0 ∧
      ‖(localDispersion A.shell m.1 m.2 - linearDispersion A.shell m.1 m.2) / Z‖ ≤
        ‖linearDispersion A.shell m.1 m.2‖ / 4)
    (F : Algebra n) :
    let m (i : Fin n) := (enum i).val
    let L (i : Fin n) := linearDispersion A.shell (m i).1 (m i).2
    let χ (i : Fin n) := (nativeAdaptedInfraredCutoff A (j+1) (m i).2 : ℂ)
    let old (i : Fin n) := L i + (localDispersion A.shell (m i).1 (m i).2 - L i) / Z
    let new (i : Fin n) := (1+z*χ i)*L i + (localDispersion A.shell (m i).1 (m i).2 - L i) / Z
    let K₀ := movingSlowQuadraticKernel old χ
    let K₁ := movingSlowQuadraticKernel new χ
    let F₀ := F * bilinearExp n (movingSlowJetKernel (fun i => z * L i))
    berezin n (F₀ * bilinearExp n K₀) = berezin n (F * bilinearExp n K₁) ∧
    K₀.det ≠ 0 ∧ K₁.det ≠ 0 ∧
    K₁.det / K₀.det = physicalKineticGaussianFactor A (j+1) z Z M ∧
    movingSlowGaussianDensity K₀ F₀ =
      physicalKineticGaussianFactor A (j+1) z Z M * movingSlowGaussianDensity K₁ F
    := by
  classical
  intro m L χ old new K₀ K₁ F₀
  have hχ (i : Fin n) : χ i ≠ 0 := Complex.ofReal_ne_zero.mpr (hM _ (enum i).property).2.1
  have hL (i : Fin n) : 0 < ‖L i‖ := by
    apply norm_pos_iff.mpr
    intro h
    apply (hM _ (enum i).property).1
    apply (A.shell.differential_bijective (m i).1).injective
    change L i = _
    simpa only [map_zero] using h
  have hOld (i : Fin n) : old i ≠ 0 := by
    intro h
    have hb := (hM _ (enum i).property).2.2
    let E := (localDispersion A.shell (m i).1 (m i).2 - L i) / Z
    have he : L i = -E := eq_neg_of_add_eq_zero_left h
    have hn : ‖L i‖ = ‖E‖ := by rw [he, norm_neg]
    change ‖E‖ ≤ ‖L i‖ / 4 at hb
    linarith [hL i]
  have hNew (i : Fin n) : new i ≠ 0 := by
    intro h
    let E := (localDispersion A.shell (m i).1 (m i).2 - L i) / Z
    have hb : ‖E‖ ≤ ‖L i‖ / 4 := (hM _ (enum i).property).2.2
    have hcut := infraredCutoff_value_bounds (physicalNativeShellChart A).shell
      (A.A ((infraredScale A.shell (j+1))⁻¹ • (m i).2))
    change 0 ≤ nativeAdaptedInfraredCutoff A (j+1) (m i).2 ∧
      nativeAdaptedInfraredCutoff A (j+1) (m i).2 ≤ 1 at hcut
    have hχnorm : ‖χ i‖ ≤ 1 := by
      change ‖(nativeAdaptedInfraredCutoff A (j+1) (m i).2 : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcut.1]
      exact hcut.2
    have hp : ‖z*χ i‖ ≤ 1/4 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hχnorm).trans hz
    have hu : 3/4 ≤ ‖1 + z*χ i‖ := (by linarith : (3:ℝ)/4 ≤ 1 - ‖z*χ i‖).trans norm_one_add_ge
    have he : (1 + z*χ i) * L i = -E := eq_neg_of_add_eq_zero_left h
    have hn := congrArg norm he
    rw [norm_mul, norm_neg] at hn
    linarith only [hn,hb,hL i,mul_le_mul_of_nonneg_right hu (norm_nonneg (L i))]
  have hmode (i : Fin n) : new i - old i = χ i * (z * L i) := by
    dsimp only [new, old]
    ring
  have hB := movingSlowGaussian_unnormalized_reorganization new old χ
    (fun i => z * L i) hχ hmode F
  have hdet (f : Fin n → ℂ) (hf : ∀ i, f i ≠ 0) :
      (movingSlowQuadraticKernel f χ).det ≠ 0 := by
    rw [movingSlowQuadraticKernel, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => div_ne_zero (hf i) (hχ i))
  have hd := movingSlowGaussian_determinantRatio old new χ hOld hχ
  have hprod : (∏ i, new i / old i) = physicalKineticGaussianFactor A (j+1) z Z M := by
    let f (a : Fin 2 × (ℝ × ℝ)) :=
      let l := linearDispersion A.shell a.1 a.2
      let e := localDispersion A.shell a.1 a.2 - l
      ((1+z*(nativeAdaptedInfraredCutoff A (j+1) a.2 : ℂ))*l + e/Z) / (l+e/Z)
    calc
      _ = ∏ a : M, f a.val := Equiv.prod_comp enum (fun a : M => f a.val)
      _ = ∏ a ∈ M, f a := Finset.prod_attach M f
      _ = _ := rfl
  have hratio : K₁.det / K₀.det = physicalKineticGaussianFactor A (j+1) z Z M :=
    hd.trans hprod
  refine ⟨hB.symm, hdet old hOld, hdet new hNew, hratio, ?_⟩
  rw [← hratio]
  unfold movingSlowGaussianDensity
  have hberezin : berezin n (F₀ * bilinearExp n K₀) = berezin n (F * bilinearExp n K₁) :=
    hB.symm
  rw [hberezin]
  field_simp [show K₀.det ≠ 0 from hdet old hOld, show K₁.det ≠ 0 from hdet new hNew]

/-- The Gaussian jet moved at absorption is exactly the kinetic
polynomial of the physical chart on the diagonal mode. -/
theorem physicalT2_kineticSymbol (A : AdaptedInfraredCutoffData) (j : ℕ)
    (z : ℂ) (w : Fin 2) (q : ℝ × ℝ) :
    ((physicalKernelChart A false).kin j z).symbol 1 (jetQuadraticLabels w) (fun _ => q) =
      z * linearDispersion A.shell w q
    := by
  change (JetKernel.localize A.shell.p (infraredScale (physicalNativeShellChart A).shell j)
    ⟨fun _ => 0, fun v a => z * linearDispersion A.shell v (jetMomentumBasis a), 0⟩).symbol
      1 (jetQuadraticLabels w) (fun _ => q) = _
  rw [JetKernel.localize_quadratic_symbol]
  simp only [mul_zero, zero_add, Fin.sum_univ_two, jetMomentumCoordinate,
    Fin.isValue, ite_true, ite_false, one_ne_zero]
  have hq : q = q.1 • jetMomentumBasis 0 + q.2 • jetMomentumBasis 1 := by
    ext <;> simp [jetMomentumBasis]
  conv_rhs => rw [hq]
  simp only [linearDispersion, map_add, map_smul, RCLike.real_smul_eq_coe_mul]
  ring
  rfl

/-- In particular at the input to shell one, the residual physical slope
in the prepared kernel is the old-unit residual divided once. -/
theorem physicalT2_preparedSlope_of_finite
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (j : ℕ)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    let D := physicalNativeShellChart A
    let C := physicalKernelChart A false
    let s := infraredScale D.shell (j+1)
    let ζ := PhysicalT2BulkHistory.divisor A V j
    let z := KernelChart.z (PhysicalT2BulkHistory.state A V (j+1)).1
    let B := PhysicalT2BulkHistory.raw A V j
    (@JetKernel.trim (jetF54SamplingKernel D) _ (PhysicalT2BulkHistory.normalized A V (j+1))
      D.shell (j+1)).FiniteAt κ ρ s →
    ∀ w a, ((PhysicalT2BulkHistory.input A V (j+1)).localReadout s).slope w a =
      ((B.localReadout s).slope w a - z * C.unitJet w a) / ζ
    := by
  intro D C s ζ z B hR w a
  let u : KernelState C j := PhysicalT2BulkHistory.state A V j
  let u' : KernelState C (j+1) := C.referenceAdvance (physicalT2ReferenceScalar A) u
  let R : JetKernel D.shell.p := @JetKernel.trim (jetF54SamplingKernel D) _
    (PhysicalT2BulkHistory.normalized A V (j+1)) D.shell (j+1)
  let L := (PhysicalT2BulkHistory.prescription A V).localCoefficients (j+1)
  have hir : R.IsIrrelevant := @JetKernel.trim_isIrrelevant (jetF54SamplingKernel D) _ _ _ _
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hIn := PhysicalT2BulkHistory.input_succ A V j
  change PhysicalT2BulkHistory.input A V (j+1) = (JetKernel.localize D.shell.p s L).add R at hIn
  have hLoc : ((JetKernel.localize D.shell.p s L).add R).localReadout s = L :=
    JetKernel.localReadout_localize_add_irrelevant (p := D.shell.p) hir hR hκ hρ hs L
  have hRead := congrArg (fun K : JetKernel A.shell.p => (K.localReadout s).slope w a) hIn
  have hReadL := congrArg (fun l : JetLocalCoefficients => l.slope w a) hLoc
  refine hRead.trans (hReadL.trans ?_)
  have hstate : (u'.1 (Fin.last (j+1))).1 = C.readAtRatio (j := j) B z := by
    let z₀ := physicalT2ReferenceScalar A j (quarticPrefix u.1) (ratioPrefix u.1)
    have hu : u'.1 = Fin.snoc u.1 (C.readAtRatio (j := j) B z₀,z₀) := rfl
    rw [hu, Fin.snoc_last]
    have hz : z = z₀ := KernelChart.referenceAdvance_ratio C _ u
    rw [hz]
  change (u'.1 (Fin.last (j+1))).1.2.1 w a / ζ = _
  rw [hstate]
  rfl

/-- At scale two, curvature carries the first generated divisor. This
tests a shell where the previous cumulative normalization can differ
from one (§5.4.2 [`sec:critical-flow`]). -/
theorem physicalT2_multiplier_at_two (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (w : Fin 2) (q : ℝ × ℝ) :
    let C := physicalKernelChart A false
    let h := (PhysicalT2BulkHistory.state A V 2).1
    let z := KernelChart.z h
    let ζ₁ := PhysicalT2BulkHistory.divisor A V 0
    let L := linearDispersion A.shell w q
    let E := localDispersion A.shell w q - L
    C.mult 2 h w q =
      (1+z) * ((nativeAdaptedInfraredShell A 2 q : ℂ) /
        ((1+z*(nativeAdaptedInfraredCutoff A 2 q : ℂ))*L + E/ζ₁))
    := by
  intro C h z ζ₁ L E
  let u₁ : KernelState C 1 := PhysicalT2BulkHistory.state A V 1
  have he := physicalTreeData_multiplier A (fun _ : Unit => fun _ _ _ => 0) 2 h w q
  have hp : (h (⟨1, by decide⟩ : Fin 3)).2 = KernelChart.z u₁.1 := by
    have hf := KernelChart.referenceAdvance_castSucc C (physicalT2ReferenceScalar A) u₁ (Fin.last 1)
    exact congrArg Prod.snd hf
  have hz : criticalComplexCumulativeNormalization (physicalShellRatio h) (2-1) = ζ₁ := by
    change criticalComplexCumulativeNormalization (physicalShellRatio h) 1 = 1 + KernelChart.z u₁.1
    rw [criticalComplexCumulativeNormalization]
    simp only [criticalComplexCumulativeNormalization, one_mul, physicalShellRatio,
      dite_eq_left (show (1 : ℕ) ≤ 2 by decide)]
    rw [hp]
  dsimp only at he
  rw [hz] at he
  exact he

/-- The independently contracted polynomial and the chart step agree
on the interacting vacuum ratio and the connected field polynomial.
The input polynomial is already in the fields of the regular shell.
This uses only incoming vacuum nonvanishing, before any outgoing
analytic logarithm is taken. -/
theorem physicalT2_interactingVacuum_of_nonzeroIncoming {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (j : ℕ) (Z : Algebra G.modes) (hZ : GrassmannEven Z)
    (hz : grassmannScalarPart G.modes Z ≠ 0) :
    let D := physicalKernelChart A false
    let F := physicalKernelGrid G A
    letI _sites := F.sites
    let u := PhysicalT2BulkHistory.state A V j
    let C := physicalTorusGridMatrix G A j u.1
    let P := finiteVolumeActiveModeProjection (F.slow (j+1))
    let aug := grassmannScalarPart G.modes
    let W := finiteVolumeConnectedInteraction ((aug Z)⁻¹ • Z)
    let M := finiteVolumeShellMoment C LinearMap.id P Z
    let Q := finiteOutput (finiteVolumeBBFGridCovariance F.period F.twist F.index (D.mult j u.1))
      LinearMap.id P W
    Q.2 = (aug M) / (aug Z) ∧
      Q.1 = finiteVolumeConnectedInteraction ((aug M)⁻¹ • M)
    := by
  intro D F u C P aug W M Q
  letI _sites := F.sites
  let B := finiteVolumeShellMoment C LinearMap.id P (IsNilpotent.exp W)
  have hM : M = (aug Z) • B :=
    (finiteVolumeShellMoment_eq_uvVacuum_smul C LinearMap.id P Z hZ hz).2
  have hC : finiteVolumeBBFGridCovariance F.period F.twist F.index (D.mult j u.1) = C :=
    (physicalTorusGridMatrix_eq_grid G A j u.1).symm
  have hQ : Q = finiteOutput C LinearMap.id P W :=
    congrArg (fun c => finiteOutput c LinearMap.id P W) hC
  have hscalar : aug M = aug Z * aug B := by rw [hM, map_smul, smul_eq_mul]
  constructor
  · rw [hQ]
    change aug B = aug M / aug Z
    rw [hscalar]
    exact (eq_div_iff hz).2 (mul_comm _ _)
  · rw [hQ]
    change finiteVolumeConnectedInteraction ((aug B)⁻¹ • B) = _
    rw [hscalar, hM, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hz, mul_one]

/-- The actual preparation for the second native contraction preserves a
nonzero residual parallel to the physical kinetic slope, and distinguishes
its single field divisor from a repeated division. -/
theorem physicalT2_secondShell_parallelSlope_of_finite
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (t : ℂ) (ht : t ≠ 0) :
    let D := physicalNativeShellChart A
    let C := physicalKernelChart A false
    let s := infraredScale D.shell 1
    let ζ := PhysicalT2BulkHistory.divisor A V 0
    let z := KernelChart.z (PhysicalT2BulkHistory.state A V 1).1
    let B := PhysicalT2BulkHistory.raw A V 0
    let U := C.unitJet 0 0
    z ≠ 0 → ζ ≠ 0 →
    (@JetKernel.trim (jetF54SamplingKernel D) _ (PhysicalT2BulkHistory.normalized A V 1)
      D.shell 1).FiniteAt κ ρ s →
    (B.localReadout s).slope 0 0 - z*U = t*U →
    let y := ((PhysicalT2BulkHistory.input A V 1).localReadout s).slope 0 0
    y = t*U/ζ ∧ y ≠ t*U/ζ^2
    := by
  intro D C s ζ z B U hz hζ hR hU y
  have he : y = t*U/ζ := by
    have h := physicalT2_preparedSlope_of_finite A V 0 hκ hρ hR 0 0
    change y = ((B.localReadout s).slope 0 0 - z*U)/ζ at h
    rw [hU] at h
    exact h
  refine ⟨he, ?_⟩
  rw [he]
  exact physicalT2_parallelSlope_ne_double t U z ht C.unit_ne hz hζ

end TiltedIsing.Impl.RG.Packet3
