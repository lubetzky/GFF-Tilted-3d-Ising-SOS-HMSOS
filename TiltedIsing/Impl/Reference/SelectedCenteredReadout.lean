-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumNativeBilinear
public import TiltedIsing.Impl.Reference.ReceivingInteraction
public import TiltedIsing.Impl.Reference.ContinuumSourceJet
public import TiltedIsing.Impl.Reference.C3SelectedFamily
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import all TiltedIsing.Impl.Reference.ReceivingContractions
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniformTorus
import TiltedIsing.Impl.RG.TruncatedExpectationExternalSupport
import all TiltedIsing.Impl.Reference.FreeInsertion
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.ContinuumSourceMoment
import all TiltedIsing.Impl.Reference.ContinuumNativeBilinear
import Mathlib.Tactic

/-! # Centered readout on the native receiving shell

At zero transfer, the position of the incoming dipole enters through
the phase at a single mode. An incoming mode outside the integrated
shell has no interacting transfer, even before testing the output.
This isolates the first-moment factor on the actual finite run
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]).
-/

public section

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem externalCovarianceFunctional_mul_external {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (A : Algebra d) (F : GaussianExternalAlgebra n d) :
    let E := ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d))
    externalCovarianceFunctional C (F * E A) = externalCovarianceFunctional C F * A := by
  intro E
  let l := (externalCovarianceFunctional C).comp (LinearMap.mulRight ℂ (E A))
  let r := (LinearMap.mulRight ℂ A).comp (externalCovarianceFunctional C)
  have h : l = r := by
    apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n d)
    rintro _ ⟨p, q, t, b, w, e, _, _, rfl⟩
    simp only [l, r, LinearMap.comp_apply, LinearMap.mulRight_apply, gaussianExternalWord]
    change externalCovarianceFunctional C
      ((ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d))
        (gaussianColourWord b w) * E (ExteriorAlgebra.ιMulti ℂ t e)) * E A) =
        externalCovarianceFunctional C
          (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d))
            (gaussianColourWord b w) * E (ExteriorAlgebra.ιMulti ℂ t e)) * A
    rw [mul_assoc, ← map_mul, externalCovarianceFunctional_separated,
      externalCovarianceFunctional_separated, smul_mul_assoc]
  exact LinearMap.congr_fun h F

private theorem partialWick_mul_phi {m : ℕ} (cov : Fin m → ℂ) (A : Alg m)
    (a : Fin m) (p : Bool) :
    partialWick cov (A * phi p a) = partialWick cov A * phi p a := by
  let i := phiIdx a p
  let v := phiPart i
  let E := ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace m))
  have hi : i.val < 2 * m := inPhi a p
  have hs : splitAlg (phi p a) = E (ExteriorAlgebra.ι ℂ v) := by
    unfold phi gen splitAlg E
    rw [ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
    change ExteriorAlgebra.ι ℂ (xiGen (Pi.single i 1), phiGen (Pi.single i 1)) =
      ExteriorAlgebra.ι ℂ (0, v)
    rw [xiGen_single, phiGen_single, xiPart_of_lt hi]
  have he : phiEmbed (ExteriorAlgebra.ι ℂ v) = phi p a := by
    rw [phiEmbed, ExteriorAlgebra.map_apply_ι, phiEmbedGen_phiPart hi]
    rfl
  simp only [partialWick_eq_external, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, hs]
  rw [externalCovarianceFunctional_mul_external (Matrix.diagonal cov) (ExteriorAlgebra.ι ℂ v)
    (splitAlg A), map_mul, he]

private theorem partialWick_comp_kill_xi {m : ℕ} (cov : Fin m → ℂ) (a : Fin m)
    (ha : cov a = 0) (p : Bool) :
    (partialWick cov).comp (torus (killAt (xiIdx a p))).toLinearMap = partialWick cov := by
  classical
  apply (basis m).ext
  intro S
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, torus_basis, map_smul]
  by_cases h : xiIdx a p ∈ S
  · have hz : partialWick cov (basis m S) = 0 := by
      rw [partialWick, Module.Basis.constr_basis]
      split_ifs with hclosed
      · have hf : xiIdx a false ∈ S := by
          cases p
          · exact h
          · exact (hclosed a).mpr h
        have hp : a ∈ xiPairs S := by simp [xiPairs, hf]
        rw [Finset.prod_eq_zero hp ha, zero_smul]
      · rfl
    rw [hz, smul_zero]
  · have hprod : ∏ i ∈ S, killAt (xiIdx a p) i = 1 :=
      Finset.prod_eq_one fun i hi => by
        simp only [killAt, ite_eq_right_iff]
        rintro rfl
        exact (h hi).elim
    rw [hprod, one_smul]

private theorem partialWick_mul_xi_of_zero {m : ℕ} (cov : Fin m → ℂ) (A : Alg m)
    (a : Fin m) (ha : cov a = 0) (p : Bool) :
    partialWick cov (A * xi p a) = 0 := by
  have h := LinearMap.congr_fun (partialWick_comp_kill_xi cov a ha p) (A * xi p a)
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, xi,
    torus_killAt_gen, mul_zero, map_zero] using h.symm

private theorem wick_mul_density_of_zero {m : ℕ} (cov : Fin m → ℂ) (A : Alg m)
    (a : Fin m) (ha : cov a = 0) :
    partialWick cov (A * substitute (phi true a * phi false a)) =
      partialWick cov A * (phi true a * phi false a) := by
  rw [map_mul (substitute : Alg m →ₐ[ℂ] Alg m), fieldAddition, fieldAddition]
  rw [← mul_assoc A, mul_add, mul_add, add_mul, add_mul]
  simp only [map_add, ← mul_assoc, partialWick_mul_phi,
    partialWick_mul_xi_of_zero cov _ a ha, zero_mul, add_zero]

private noncomputable def nativeInteractionMap (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) :
    Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] Alg (irDim (packet7InitialRadius D) L) :=
  let wick := partialWick (nativeReceivingCovariance D g L j)
  let U := nativeReceivingWeight D g L j
  (logInsertionLinear (wick U)).comp
    ((wick.comp (LinearMap.mulLeft ℂ (U - 1)) -
      (LinearMap.mulLeft ℂ (wick (U - 1))).comp wick).comp
      (substitute.toLinearMap.comp (rescaleEven (nativeDivisor D g j)⁻¹)))

private theorem nativeInteractionMap_apply (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) (X : Alg (irDim (packet7InitialRadius D) L)) :
    nativeInteractionMap D g L j X = nativeInteractionInsertion D g L j X := by
  simp only [nativeInteractionMap, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, logInsertionLinear_apply,
    nativeInteractionInsertion]

/-- A diagonal source at a mode with zero shell covariance makes no
contribution to the interacting insertion. The two ordinary-weight
terms cancel on the entire outgoing exterior algebra. -/
theorem nativeInteractionInsertion_density_of_covariance_zero
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (a : Fin (irDim (packet7InitialRadius D) L))
    (ha : nativeReceivingCovariance D g L j a = 0) :
    nativeInteractionInsertion D g L j (phi true a * phi false a) = 0 := by
  rw [← nativeInteractionMap_apply]
  dsimp only [nativeInteractionMap, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
  simp only [rescale_density_pair, map_smul, mul_smul_comm]
  rw [wick_mul_density_of_zero _ _ a ha]
  have hpair := wick_mul_density_of_zero (nativeReceivingCovariance D g L j) 1 a ha
  rw [one_mul, partialWick_one, one_mul] at hpair
  rw [hpair, sub_self, map_zero]

private theorem nativeReceivingCovariance_eq_zero_of_radius_le
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ) (w : ℤˣ) {n : ℤ × ℤ}
    (hn : n ∈ irModes (packet7InitialRadius D) L)
    (hq : packet7InitialRadius D * ((2 : ℝ)^j)⁻¹ ≤ planeNorm (adaptedMode L n)) :
    nativeReceivingCovariance D g L j (irEquiv _ _ (⟨n, hn⟩, w)) = 0 := by
  let c := packet7InitialRadius D
  let P := packet7C3Parameters D
  let q := adaptedMode L n
  have hc : 0 < c := packet7Radius_pos D
  have hpow : 0 < (2 : ℝ) ^ j := by positivity
  have hq' : c ≤ planeNorm ((2 : ℝ)^j • q) := by
    rw [planeNorm_smul, abs_of_pos hpow]
    rw [mul_comm, ← div_le_iff₀ hpow]
    simpa only [c, q, div_eq_mul_inv] using hq
  have hG : P.shellMultiplier c j (nativeStepRatio D g j) w q = 0 := by
    rw [P.shellMultiplier_scale, P.shellMultiplier_eq_zero_of_le c hc _ _ _ hq', mul_zero]
  simp only [nativeReceivingCovariance, GMT20Parameters.shellCovariance, Equiv.symm_apply_apply,
    modeMomentum, mul_div_assoc]
  change (L : ℂ)^2 * P.shellMultiplier c j (nativeStepRatio D g j) w q = 0
  rw [hG, mul_zero]

/-- The coefficient of one incoming diagonal mode in the interacting
outgoing algebra, with its area normalization and incoming field divisor. -/
@[expose] noncomputable def nativeReceivingModeInsertion (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ) (n : ℤ × ℤ) :
    Alg (irDim (packet7InitialRadius D) L) :=
  let c := packet7InitialRadius D
  nativeInteractionInsertion D g L j
    ((nativeDivisor D g j * ((L : ℂ) ^ 2)⁻¹) •
      (phiMode c L true n w * phiMode c L false n w))

/-- An atom centered by the actual finite probe transfers as a signed
sum over receiving-shell momenta. The identity is in the full
outgoing algebra, so it also holds after trimming a local readout. -/
theorem nativeInteractionInsertion_centeredAtom_eq_sum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (hn₀ : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hdiv : nativeDivisor D g j ≠ 0) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    let c := packet7InitialRadius D
    let r := ((2 : ℝ) ^ j)⁻¹
    let p₀ := adaptedMode L (0, 0)
    let phase (n : ℤ × ℤ) := sourceBilinearPhase (adaptedMode L n) (adaptedMode L n) x
    let X := nativeReceivingBilinear D g w L j (VectorMeasure.dirac x 1)
    nativeInteractionInsertion D g L j
      (X - (nativeOutgoingProbe D g w L j X) • nativeSourceUnit D g w L j) =
      ∑ n ∈ (irModes c L).filter (fun n => planeNorm (adaptedMode L n) < c * r),
        (phase n - sourceBilinearPhase p₀ p₀ x) • nativeReceivingModeInsertion D g w L j n := by
  classical
  intro c r p₀ phase X
  let M (n : ℤ × ℤ) := phiMode c L true n w * phiMode c L false n w
  let a := nativeDivisor D g j * ((L : ℂ)^2)⁻¹
  have hread : nativeOutgoingProbe D g w L j X = phase (0, 0) := by
    change nativeOutgoingProbe D g w L j
      (nativeReceivingBilinear D g w L j (VectorMeasure.dirac x 1)) = _
    rw [nativeOutgoingProbe_nativeReceivingBilinear D g w hL j hn₀ hdiv]
    simp only [VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply', mul_one, phase]
  have hX : X = ∑ n ∈ irModes c L, phase n • (a • M n) := by
    change nativeReceivingBilinear D g w L j (VectorMeasure.dirac x 1) = _
    simp only [nativeReceivingBilinear, VectorMeasure.integral_dirac,
      ContinuousLinearMap.mul_apply', mul_one, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [smul_comm (phase n) a, mul_smul]
  have hU : nativeSourceUnit D g w L j = ∑ n ∈ irModes c L, a • M n := by
    unfold nativeSourceUnit localQuadratic
    simp only [c, M, a, mul_zero, add_zero, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_smul, Finset.smul_sum]
  have hV : X - (nativeOutgoingProbe D g w L j X) • nativeSourceUnit D g w L j =
      ∑ n ∈ irModes c L, (phase n - phase (0, 0)) • (a • M n) := by
    rw [hread, hX, hU, Finset.smul_sum, ← Finset.sum_sub_distrib]
    simp only [sub_smul]
  rw [hV]
  calc
    _ = ∑ n ∈ irModes c L, (phase n - phase (0, 0)) • nativeReceivingModeInsertion D g w L j n := by
      rw [← nativeInteractionMap_apply, map_sum]
      exact Finset.sum_congr rfl fun n _ => by
        rw [map_smul, nativeInteractionMap_apply]
        rfl
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro n hn hnot
      have hb : c * r ≤ planeNorm (adaptedMode L n) :=
        le_of_not_gt fun h => hnot (Finset.mem_filter.mpr ⟨hn, h⟩)
      have hz := nativeReceivingCovariance_eq_zero_of_radius_le D g L j w hn hb
      have hi := nativeInteractionInsertion_density_of_covariance_zero D g L j _ hz
      have hzero : nativeInteractionMap D g L j (M n) = 0 := by
        simpa only [nativeInteractionMap_apply, M, phiMode, dite_eq_left hn] using hi
      have hout : nativeReceivingModeInsertion D g w L j n = 0 := by
        change nativeInteractionInsertion D g L j (a • M n) = 0
        rw [← nativeInteractionMap_apply, map_smul, hzero, smul_zero]
      rw [hout, smul_zero]

private theorem norm_phase_sub_one_le (p : ℝ × ℝ) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    ‖sourceBilinearPhase p p x - 1‖ ≤ 2 * ‖p‖ * (‖x.1‖ + ‖x.2‖) := by
  unfold sourceBilinearPhase
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ((norm_sub_le _ _).trans ?_)
  rw [mul_add]
  exact add_le_add (norm_momentumPairing_le p x.1) (norm_momentumPairing_le p x.2)

/-- The centered readout gains one receiving radius times the displacement
of the atom. The right side uses the total mass of the exact mode readouts
against the chosen outgoing linear probe. -/
theorem norm_nativeInteractionInsertion_centeredAtom_read_le
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (hn₀ : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hdiv : nativeDivisor D g j ≠ 0) (x : (ℝ × ℝ) × (ℝ × ℝ))
    (read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] F) :
    let c := packet7InitialRadius D
    let r := ((2 : ℝ)^j)⁻¹
    let X := nativeReceivingBilinear D g w L j (VectorMeasure.dirac x 1)
    ‖adaptedMode L (0, 0)‖ ≤ c * r →
    ‖read (nativeInteractionInsertion D g L j
        (X - (nativeOutgoingProbe D g w L j X) • nativeSourceUnit D g w L j))‖ ≤
      (4 * c * r * (‖x.1‖ + ‖x.2‖)) *
        ∑ n ∈ (irModes c L).filter (fun n => planeNorm (adaptedMode L n) < c * r),
          ‖read (nativeReceivingModeInsertion D g w L j n)‖ := by
  intro c r X hsmall
  rw [nativeInteractionInsertion_centeredAtom_eq_sum D g w hL j hn₀ hdiv x, map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [map_smul, norm_smul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  let p := adaptedMode L n
  let q := adaptedMode L (0, 0)
  let F (u : ℝ × ℝ) := sourceBilinearPhase u u x
  have hp : ‖p‖ ≤ c * r := (norm_le_planeNorm p).trans ((Finset.mem_filter.mp hn).2.le)
  change ‖F p - F q‖ ≤ 4 * c * r * (‖x.1‖ + ‖x.2‖)
  rw [← sub_sub_sub_cancel_right (F p) (F q) 1]
  calc
    _ ≤ ‖F p - 1‖ + ‖F q - 1‖ := norm_sub_le _ _
    _ ≤ 2 * ‖p‖ * (‖x.1‖ + ‖x.2‖) + 2 * ‖q‖ * (‖x.1‖ + ‖x.2‖) :=
      add_le_add (norm_phase_sub_one_le p x) (norm_phase_sub_one_le q x)
    _ ≤ 4 * c * r * (‖x.1‖ + ‖x.2‖) := by
      rw [← add_mul, show 4 * c * r = 2 * (c * r) + 2 * (c * r) by ring]
      exact mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num))
          (mul_le_mul_of_nonneg_left hsmall (by norm_num))) (by positivity)

open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The selected centered density readout, on a common complex disc and
with the finite subtraction on the same native run (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
@[expose] def SelectedCenteredReadoutTarget
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) : Prop :=
  ∃ d A κ : ℝ, 0 < d ∧ 0 < A ∧ 0 < κ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (w : ℤˣ) (j : ℕ) (g : ℂ),
      ‖g‖ < d → ∀ x : (ℝ × ℝ) × (ℝ × ℝ),
      let D := packet7C3SelectedChart P i
      let r := ((2 : ℝ)^j)⁻¹
      let X L := nativeReceivingBilinear D g w L j (VectorMeasure.dirac x 1)
      let V L := X L - (nativeOutgoingProbe D g w L j (X L)) • nativeSourceUnit D g w L j
      ∃ v : ℂ, Tendsto (fun L : ℝ => nativeOutgoingProbe D g w L (j+1)
          (nativeInteractionInsertion D g L j (V L))) atTop (𝓝 v) ∧
        ‖v‖ₑ ≤ ENNReal.ofReal (A * ‖g‖ * r * (‖x.1‖ + ‖x.2‖)) *
          continuumSourceJetWeight κ r x

/-- Equal relative positions give the local unit at zero transfer.
The actual centered interacting output then vanishes at finite period. -/
theorem nativeInteractionInsertion_centeredDiagonal_eq_zero
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (hn₀ : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hdiv : nativeDivisor D g j ≠ 0) (u : ℝ × ℝ) :
    let X := nativeReceivingBilinear D g w L j (VectorMeasure.dirac (u, u) 1)
    nativeInteractionInsertion D g L j
      (X - (nativeOutgoingProbe D g w L j X) • nativeSourceUnit D g w L j) = 0 := by
  intro X
  rw [nativeInteractionInsertion_centeredAtom_eq_sum D g w hL j hn₀ hdiv (u, u)]
  simp [sourceBilinearPhase]

/-- The local contact atom samples to the actual native local unit. -/
theorem nativeReceivingBilinear_contact (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ) :
    nativeReceivingBilinear D g w L j (VectorMeasure.dirac 0 1) =
      nativeSourceUnit D g w L j := by
  have h := nativeReceivingBilinear_sub_contact D g w L j (VectorMeasure.dirac 0 1) 1
  have hzero : nativeReceivingBilinear D g w L j 0 = 0 := by
    simp [nativeReceivingBilinear]
  rw [sub_self, hzero, one_smul] at h
  exact sub_eq_zero.mp h.symm

/-- After trimming the outgoing local probe, the centered atom propagates
by the uncontracted carry plus the centered ordinary interaction. Its
free self-contraction contributes only to the discarded scalar. -/
theorem nativeReceivingRemainder_centeredAtom_eq_carry_add_interaction
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (hn₀ : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hdiv : nativeDivisor D g j ≠ 0) (hW : nativeReceivingVacuum D g L j ≠ 0)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    let X := nativeReceivingBilinear D g w L j (VectorMeasure.dirac x 1)
    let V := X - (nativeOutgoingProbe D g w L j X) • nativeSourceUnit D g w L j
    let Y := nativeInteractionInsertion D g L j V
    nativeReceivingRemainder D g w L j V = rescaleEven (nativeDivisor D g j)⁻¹ V +
      (Y - nativeOutgoingProbe D g w L (j + 1) Y • nativeSourceUnit D g w L (j + 1)) := by
  classical
  intro X V Y
  let c := packet7InitialRadius D
  let F : Alg (irDim c L) →ₗ[ℂ] Alg (irDim c L) :=
    (logInsertionLinear 1).comp ((partialWick (nativeReceivingCovariance D g L j)).comp
      substitute.toLinearMap) - LinearMap.id
  have hF (A : Alg (irDim c L)) : F A = gmt20NativeLogInsertion 1
      (partialWick (nativeReceivingCovariance D g L j) (substitute A)) - A := by
    simp only [F, LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.id_apply, logInsertionLinear_apply]
  have hsample (μ : VectorMeasure ((ℝ × ℝ) × (ℝ × ℝ)) ℂ) :
      F (rescaleEven (nativeDivisor D g j)⁻¹ (nativeReceivingBilinear D g w L j μ)) = 0 := by
    simp only [nativeReceivingBilinear, map_smul, map_sum]
    apply smul_eq_zero_of_right
    apply smul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro n hn
    simp only [phiMode, dite_eq_left hn]
    rw [rescale_density_pair, map_smul, hF, logInsertion_one_wick_diagonal, sub_self,
      smul_zero, smul_zero]
  have hX : F (rescaleEven (nativeDivisor D g j)⁻¹ X) = 0 := hsample (VectorMeasure.dirac x 1)
  have hU : F (rescaleEven (nativeDivisor D g j)⁻¹ (nativeSourceUnit D g w L j)) = 0 := by
    simpa only [nativeReceivingBilinear_contact] using hsample (VectorMeasure.dirac 0 1)
  have hself : nativeSelfContraction D g L j V = 0 := by
    unfold nativeSelfContraction
    rw [← hF]
    simp only [V, map_sub, map_smul, hX, hU, smul_zero, sub_self]
  have hV : nativeOutgoingProbe D g w L j V = 0 := by
    simp only [V, map_sub, map_smul, nativeOutgoingProbe_unit w hL hn₀ j hdiv, smul_eq_mul,
      mul_one, sub_self]
  have hT : nativeReceivingTransfer D g L j V = rescaleEven (nativeDivisor D g j)⁻¹ V + Y := by
    rw [nativeReceivingTransfer_eq_carry_add_contractions D g L j V hW, hself, zero_add]
  have hread : nativeOutgoingProbe D g w L (j + 1) (nativeReceivingTransfer D g L j V) =
      nativeOutgoingProbe D g w L (j + 1) Y := by
    rw [hT, map_add, nativeOutgoingProbe_rescale, hV, mul_zero, zero_add]
  simp only [nativeReceivingRemainder, trimSourceTransfer, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.smulRight_apply]
  rw [hread, hT, add_sub_assoc]

/-- The finite projected interaction obeys the same first-moment estimate
as the scalar readout, with the trim applied to each signed mode response. -/
theorem norm_nativeReceivingRemainder_centeredAtom_sub_carry_le
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (hn₀ : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hdiv : nativeDivisor D g j ≠ 0) (hW : nativeReceivingVacuum D g L j ≠ 0)
    (x : (ℝ × ℝ) × (ℝ × ℝ))
    (test : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] F) :
    let c := packet7InitialRadius D
    let r := ((2 : ℝ) ^ j)⁻¹
    let X := nativeReceivingBilinear D g w L j (VectorMeasure.dirac x 1)
    let V := X - (nativeOutgoingProbe D g w L j X) • nativeSourceUnit D g w L j
    let trim := LinearMap.id -
      (nativeOutgoingProbe D g w L (j + 1)).smulRight (nativeSourceUnit D g w L (j + 1))
    ‖adaptedMode L (0, 0)‖ ≤ c * r →
    ‖test (nativeReceivingRemainder D g w L j V - rescaleEven (nativeDivisor D g j)⁻¹ V)‖ ≤
      (4 * c * r * (‖x.1‖ + ‖x.2‖)) *
        ∑ n ∈ (irModes c L).filter (fun n => planeNorm (adaptedMode L n) < c * r),
          ‖test (trim (nativeReceivingModeInsertion D g w L j n))‖ := by
  intro c r X V trim hp
  rw [nativeReceivingRemainder_centeredAtom_eq_carry_add_interaction D g w hL j hn₀ hdiv hW x,
    add_sub_cancel_left]
  exact norm_nativeInteractionInsertion_centeredAtom_read_le D g w hL j hn₀ hdiv x
    (test.comp trim) hp

/-- The exact ordinary input coordinate used by the same receiving step.
The kinetic coordinate is subtracted before multiplying by the inverse
field divisor once for each fermion pair. -/
theorem nativeOrdinaryReceivingInput_coord
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius D) L))) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let z := nativeStepRatio D g j
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
    (basis _).coord S (gmt20NativeShellInput P c L z V) =
      ((1 + z)⁻¹) ^ (S.card / 2) * ((basis _).coord S V - (basis _).coord S K) := by
  intro P c z V K
  change (basis _).coord S (rescaleEven (1 + z)⁻¹ (V - K)) = _
  rw [coord_rescaleEven, map_sub]

private theorem one_le_continuumSourceJetWeight {κ : ℝ} (hκ : 0 ≤ κ) (r : ℝ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) : 1 ≤ continuumSourceJetWeight κ r x := by
  classical
  let z (i : Fin 2 ⊕ Fin 1) :=
    r • Sum.elim (Fin.cons x.1 (Fin.cons x.2 Fin.elim0)) (fun _ => (0 : ℝ × ℝ)) i
  let S := Finset.univ.image z
  change 1 ≤ ENNReal.ofReal
    ((1 + Metric.diam (S : Set (ℝ × ℝ))) ^ 2 * Real.exp (2 * κ * referenceUV_steinerLength S))
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  refine one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [Metric.diam_nonneg (s := (S : Set (ℝ × ℝ)))])) ?_
  have hS := referenceUV_steinerLength_nonneg S (Finset.univ_nonempty.image _)
  exact Real.one_le_exp (by positivity)

/-- Uncentered signed probe limits and a mass bound on the actual shell-mode
responses suffice for the centered readout. The finite contact coefficient
is retained until the limit, where it tends to one. -/
theorem selectedCenteredReadout_of_modeLimits_and_mass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) {d B : ℝ} (hd : 0 < d) (hB : 0 < B)
    (hmode : ∀ (i : W.weights × DressedSourceParameter s.val b) (w : ℤˣ) (j : ℕ) (g : ℂ),
      ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let r := ((2 : ℝ)^j)⁻¹
      let R L := nativeOutgoingProbe D g w L (j+1)
      nativeDivisor D g j ≠ 0 ∧
      (∀ x : (ℝ × ℝ) × (ℝ × ℝ), ∃ v : ℂ,
        Tendsto (fun L : ℝ => R L (nativeInteractionInsertion D g L j
          (nativeReceivingBilinear D g w L j (VectorMeasure.dirac x 1)))) atTop (𝓝 v)) ∧
      (∀ᶠ L : ℝ in atTop,
        ∑ n ∈ (irModes c L).filter (fun n => planeNorm (adaptedMode L n) < c * r),
          ‖R L (nativeReceivingModeInsertion D g w L j n)‖ ≤ B * ‖g‖)) :
    SelectedCenteredReadoutTarget P := by
  classical
  refine ⟨d, 4 * B, 1, hd, by positivity, by norm_num, ?_⟩
  intro i w j g hg x D r X V
  let c := packet7InitialRadius D
  let R (L : ℝ) := nativeOutgoingProbe D g w L (j+1)
  obtain ⟨hdiv, hlim, hmass⟩ := hmode i w j g hg
  obtain ⟨v, hv⟩ := hlim x
  obtain ⟨u, hu⟩ := hlim 0
  have hc : 0 < c := packet7Radius_pos D
  have hc₁ : c ≤ 1 := by
    have H := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.2
    change c / 2 ≤ 1 / 2 at H
    linarith
  let p (L : ℝ) := adaptedMode L (0, 0)
  have hp : Tendsto p atTop (𝓝 0) := by
    have hd₀ : Tendsto (fun L : ℝ => Real.pi / L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    change Tendsto p atTop (𝓝 ((0 : ℝ), (0 : ℝ)))
    simpa only [p, adaptedMode_zero_pair] using hd₀.prodMk_nhds hd₀
  have hφ : Continuous fun q : ℝ × ℝ => sourceBilinearPhase q q x := by
    unfold sourceBilinearPhase momentumPairing
    fun_prop
  have hzero : sourceBilinearPhase 0 0 x = 1 := by simp [sourceBilinearPhase, momentumPairing]
  have ha : Tendsto (fun L : ℝ => sourceBilinearPhase (p L) (p L) x) atTop (𝓝 1) := by
    rw [← hzero]
    exact hφ.continuousAt.tendsto.comp hp
  have ht : Tendsto (fun L : ℝ => R L (nativeInteractionInsertion D g L j (V L)))
      atTop (𝓝 (v - u)) := by
    have H := hv.sub (ha.mul hu)
    rw [one_mul] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D] with L hL hn₀
    have hprobe : nativeOutgoingProbe D g w L j (X L) = sourceBilinearPhase (p L) (p L) x := by
      change nativeOutgoingProbe D g w L j
        (nativeReceivingBilinear D g w L j (VectorMeasure.dirac x 1)) = _
      rw [nativeOutgoingProbe_nativeReceivingBilinear D g w hL j hn₀ hdiv]
      simp only [VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply', mul_one, p]
    simp only [V, R, hprobe, ← nativeReceivingBilinear_contact D g w L j,
      ← nativeInteractionMap_apply, map_sub, map_smul, smul_eq_mul, X]
    rfl
  have he : ∀ᶠ L : ℝ in atTop, ‖p L‖ ≤ c * r :=
    hp.norm.eventually_le_const (by rw [norm_zero]; positivity)
  have hbound : ∀ᶠ L : ℝ in atTop,
      ‖R L (nativeInteractionInsertion D g L j (V L))‖ ≤
        4 * B * ‖g‖ * r * (‖x.1‖ + ‖x.2‖) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D, he, hmass] with L hL hn₀ hpr hLmass
    calc
      _ ≤ (4 * c * r * (‖x.1‖ + ‖x.2‖)) *
          ∑ n ∈ (irModes c L).filter (fun n => planeNorm (adaptedMode L n) < c * r),
            ‖R L (nativeReceivingModeInsertion D g w L j n)‖ :=
        norm_nativeInteractionInsertion_centeredAtom_read_le D g w hL j hn₀ hdiv x (R L) hpr
      _ ≤ (4 * c * r * (‖x.1‖ + ‖x.2‖)) * (B * ‖g‖) :=
        mul_le_mul_of_nonneg_left hLmass (by positivity)
      _ ≤ 4 * B * ‖g‖ * r * (‖x.1‖ + ‖x.2‖) := by
        convert mul_le_mul_of_nonneg_right hc₁
          (show 0 ≤ 4 * B * ‖g‖ * r * (‖x.1‖ + ‖x.2‖) by positivity) using 1 <;> ring
  refine ⟨v - u, ht, ?_⟩
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (le_of_tendsto ht.norm hbound)).trans ?_
  exact (mul_one _).symm.le.trans
    (mul_le_mul' le_rfl (one_le_continuumSourceJetWeight (by norm_num) r x))

end TiltedIsing.Impl.Reference.Packet7R1
