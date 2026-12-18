-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionQuartetSection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalReceivingPower
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionPhysicalPlaneReceiver
import TiltedIsing.Impl.RG.JetKernelOneStepRunningSlices
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2Proposal
import TiltedIsing.Impl.RG.TorusFirstStepImageMarkedWeights
import Mathlib.Tactic

/-! # Absolute coefficients of the section-dressed receiving columns -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Matrix Transfer Weak51

local notation "Q[" T "]" => Pt ⧸ torusFirstStepModePeriodLattice T

/-- The normalized terminal test of the section reciprocal costs at most
two powers of the scaled momentum radius. The forward and inverse
Fourier factors together give one inverse volume for either charge. -/
theorem uvPrincipalReceivingTest_norm_le_of_scaledRadius
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (u : Fin 4 → JetLeg × Q[T]) (j : Fin 4)
    {s M : ℝ} (hs : 0 < s) (hM : 1 ≤ M) :
    let A := physicalNativeShellChart (movingNativeChart O)
    let α := (u j).1.1
    let ω := infraredLabelFlavor α
    let q (χ : AddChar Q[T] ℂ) :=
      finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) (ω, χ)
    let keep (D : AdaptedInfraredCutoffData) :=
      coefficientRgRetainedCutoffModes D 0
        (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist D) ∘ G.grid)
    (∀ χ, G.grid.symm (ω, χ) ∈ keep O → G.grid.symm (ω, χ) ∈ keep A →
      ∀ a, |jetMomentumCoordinate (q χ) a| ≤ M*s) →
    let emit := (uvQuarticSiteReadoutMap G u).comp
      ((G.projection A 0).comp (vacuumPlanarSpatial_gridEmit G O V ix))
    ∀ i, ‖((s : ℂ) ^ (ix i).1.2.order)⁻¹ *
      emit (vacuumPlanarSpatial_jetGenerator ix (ix i)) j‖ ≤ M^2 := by
  intro A α ω q keep hq emit i
  let black := decide (α.val % 2 = 0)
  let d := (ix i).1.2.order
  let x := (u j).2
  let mode (χ : AddChar Q[T] ℂ) := G.grid.symm (ω, χ)
  let w (χ : AddChar Q[T] ℂ) :=
    if mode χ ∈ keep O ∧ mode χ ∈ keep A then
      physicalT3UVForwardFourierVolume T black * physicalT3AssignedSlotSiteCoefficient G
        (colorSumEquiv G.modes (if black then .inl (mode χ) else .inr (mode χ))) x
    else 0
  have hα : (if black then jetBlackLabel ω else jetWhiteLabel ω) = α := by
    have h (a : Fin 4) : (if decide (a.val % 2 = 0) then jetBlackLabel (infraredLabelFlavor a)
        else jetWhiteLabel (infraredLabelFlavor a)) = a := by fin_cases a <;> decide
    exact h α
  have hp : (G.projection A 0).comp (G.projection O 0) = G.projection A 0 :=
    finiteVolumeActiveModeProjection_comp _ _ (vacuumPlanarSpatial_fieldNativeMask_subset_outer G O 0)
  have he := physicalT3_uvPlaneGridEmit_receiving_eq_maskedWaves G O ix (ix i) black ω x
  change physicalT3AssignedSiteReadout G (((G.projection A 0).comp (G.projection O 0))
      (vacuumPlanarSpatial_gridEmit G O V ix (vacuumPlanarSpatial_jetGenerator ix (ix i))))
      (if black then jetBlackLabel ω else jetWhiteLabel ω) x =
    ∑ χ, w χ * physicalT3UVModeWave black ω (q χ) ((ix i).1, (ix i).2.val) at he
  rw [hp, hα] at he
  change emit (vacuumPlanarSpatial_jetGenerator ix (ix i)) j = _ at he
  let N : ℝ := Fintype.card Q[T]
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hvol (χ : AddChar Q[T] ℂ) (hc : mode χ ∈ keep O ∧ mode χ ∈ keep A) :
      ‖w χ‖ = N⁻¹ := by
    rw [show w χ = _ from ite_eq_left hc]
    cases black <;>
      simp [ physicalT3UVForwardFourierVolume, physicalT3AssignedSlotSiteCoefficient,
        N, AddChar.norm_apply]
  have hsize (χ : AddChar Q[T] ℂ) (hc : mode χ ∈ keep O ∧ mode χ ∈ keep A) :
      ‖physicalT3UVModeWave black ω (q χ) ((ix i).1, (ix i).2.val)‖ ≤ (M*s)^d := by
    unfold physicalT3UVModeWave
    rw [norm_mul, show ‖finiteVolumeJetChargeCharacter (jetBlackLabel 0) (q χ)
        (if black then (ix i).2.val else -(ix i).2.val)‖ = 1 from Complex.norm_exp_I_mul_ofReal _, mul_one]
    unfold physicalT3UVModeJet
    by_cases hlabel : (ix i).1.1 = (if black then jetBlackLabel ω else jetWhiteLabel ω)
    · rw [ite_eq_left hlabel]
      exact jetLegMultiplier_norm_le_of_coordinates _ _ _ _ (hq χ hc.1 hc.2)
    · rw [ite_eq_right hlabel, norm_zero]
      exact pow_nonneg (mul_nonneg (zero_le_one.trans hM) hs.le) _
  change ‖((s : ℂ)^d)⁻¹ * emit (vacuumPlanarSpatial_jetGenerator ix (ix i)) j‖ ≤ _
  rw [he, Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : AddChar Q[T] ℂ, N⁻¹ * M^d := by
      refine Finset.sum_le_sum fun χ _ => ?_
      by_cases hc : mode χ ∈ keep O ∧ mode χ ∈ keep A
      · rw [norm_mul, norm_mul, hvol χ hc, norm_inv, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hs]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsize χ hc)
          (inv_nonneg.mpr hN.le)) (inv_nonneg.mpr (pow_nonneg hs.le _))).trans_eq ?_
        rw [mul_pow]
        field_simp
      · rw [show w χ = 0 from ite_eq_right hc, zero_mul, mul_zero, norm_zero]
        positivity
    _ = M^d := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, AddChar.card_eq]
      change N * (N⁻¹ * M^d) = M^d
      rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
    _ ≤ M^2 := pow_le_pow_right₀ hM (ix i).1.2.property

/-- The selected chart has the required scaled radius for the original
projected plane test. The outer retained mask alone pays the jets. -/
theorem uvPrincipalReceivingTest_norm_le_on_chart
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (u : Fin 4 → JetLeg × Q[T]) (j : Fin 4) :
    let P := sourceFastSetup S.family S.member
    let s := P.s0.val
    let M := 2 * max 1 ‖jetAdaptedMomentumInverse O‖
    let emit := (uvQuarticSiteReadoutMap G u).comp
      ((G.projection (physicalNativeShellChart (movingNativeChart O)) 0).comp
        (vacuumPlanarSpatial_gridEmit G O V ix))
    ∀ i, ‖((s : ℂ) ^ (ix i).1.2.order)⁻¹ *
      emit (vacuumPlanarSpatial_jetGenerator ix (ix i)) j‖ ≤ M^2 := by
  intro P s M emit
  let L := max 1 ‖jetAdaptedMomentumInverse O‖
  have hL : 1 ≤ L := le_max_left _ _
  have hM : 1 ≤ M := by change 1 ≤ 2 * L; linarith only [hL]
  have hscale : infraredScale O.shell 0 = s := by
    change infraredScale O.shell 0 = S.family.s₀.val
    simpa only [infraredScale, pow_zero, div_one] using congrArg Subtype.val hO.1
  apply uvPrincipalReceivingTest_norm_le_of_scaledRadius G O ix u j P.s0.property hM
  intro χ hmem _ a
  let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
    (G.flavorTwist O) (infraredLabelFlavor (u j).1.1, χ)
  have hactive := coefficientRgRetainedCutoffModes_subset_adaptedActiveModes O 0
    (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) ∘ G.grid) hmem
  have ha : momentumNorm (O.A q) ≤ 2*s := by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, hscale] using (Finset.mem_filter.mp hactive).2
  let z : ℂ := ⟨q.1, q.2⟩
  have hz : ‖z‖ ≤ M*s := by
    refine (jetShell_norm_le_adaptedMomentumInverse O z).trans ?_
    calc
      _ ≤ L * (2*s) := mul_le_mul (le_max_right _ _) ha (momentumNorm_nonneg _)
        (zero_le_one.trans hL)
      _ = M*s := by change L * (2*s) = (2*L)*s; ring
  fin_cases a
  · exact (Complex.abs_re_le_norm z).trans hz
  · exact (Complex.abs_im_le_norm z).trans hz

/-- At an original receiving address the absolute coefficient is bounded
by its own plane outgoing wave and one geometric factor. The test is
evaluated at its original sample, with its jets normalized before the
section reciprocal acts. -/
theorem uvTaggedPlaneReceivingColumnJet_coeff_norm_le_of_testMass
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (unit : ℂ)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (u : Fin 4 → JetLeg × Q[T]) (j : Fin 4) (c : Fin 2)
    (s : Pt) (x : V) {k n : ℕ} (hk : k ≤ n)
    {κ Ci Cg B : ℝ} (hB : 0 ≤ B) :
    let P := sourceFastSetup S.family S.member
    let black := decide (c = 1)
    let d (i : Fin m) : ℂ := (P.s0.val : ℂ) ^ (ix i).1.2.order
    let emit := (uvQuarticSiteReadoutMap G u).comp
      ((G.projection (physicalNativeShellChart (movingNativeChart O)) 0).comp
        (vacuumPlanarSpatial_gridEmit G O V ix))
    let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
    let wave := if black then unit * f (s - x.val) else unit⁻¹ * f (x.val - s)
    let q := 6 * Fintype.card JetLeg * Ci * ‖P.y‖
    JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ P.s0.val Ci Cg →
    (∀ i, ‖(d i)⁻¹ * emit (vacuumPlanarSpatial_jetGenerator ix (ix i)) j‖ ≤ B) →
    ‖(uvTaggedPlaneReceivingColumnJet G S O cut unit ix u j c s x n).coeff k‖ ≤ ‖wave‖ * (B*q^k) := by
  intro P black d emit f wave q H htest
  let α := (u j).1.1
  let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
  let J := vacuumPlanarSpatial_windowCompensator P V ix
  let D := Matrix.diagonal d
  let D' := Matrix.diagonal (fun i => (d i)⁻¹)
  let K := physicalT3NeumannInsertion C J black
  let K' := physicalT3NeumannInsertion (D' * C * D') (D * J * D) black
  let v (i : Fin m) := emit (vacuumPlanarSpatial_jetGenerator ix (ix i)) j
  let i := ix.symm ((α, JetMultiIndex.zero), x)
  have hd (a : Fin m) : d a ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr P.s0.property.ne')
  have hi : d i = 1 := by simp [d, i, JetMultiIndex.order, JetMultiIndex.zero]
  have hq : 0 ≤ q := by dsimp only [q]; positivity [H.line_pos]
  have hrows : ∀ i, ∑ l, ‖K' i l‖ ≤ q := by
    simpa only [firstIntegrationSpatialWeight, zero_mul, Real.exp_zero, one_mul] using
      uvPrincipalReceivingInsertion_rowMass_of_control P O H
        (show 0 ≤ (0 : ℝ) from le_rfl) (by simpa using mul_nonneg H.kappa_nonneg (Real.sqrt_nonneg P.s0.val))
        ix black
  have hnorm : ‖((K^k) *ᵥ v) i‖ ≤ B * q^k := by
    rw [show ((K^k) *ᵥ v) i = ((K'^k) *ᵥ (D' *ᵥ v)) i from
      uvPrincipalReceivingPower_mulVec_eq_rescaled d hd C J black v k i hi]
    exact uvPrincipalReceivingPower_norm_le_of_rowMass K' (D' *ᵥ v) hq hB hrows
      (fun l => by simpa only [D', Matrix.mulVec_diagonal, v] using htest l) k i
  by_cases ha : α = (if black then jetBlackLabel (infraredLabelFlavor α)
      else jetWhiteLabel (infraredLabelFlavor α))
  · have he : uvTaggedPlaneReceivingColumnJet G S O cut unit ix u j c s x n =
        Polynomial.C (wave * vacuumPlanarSpatial_jetPhase O.shell.p α x.val) *
          uvCompensatorJet n (fun l => ((K^l) *ᵥ v) i) := ite_eq_left ha
    rw [he, Polynomial.coeff_C_mul, uvCompensatorJet_coeff _ _ hk, norm_mul, norm_mul]
    rw [show ‖vacuumPlanarSpatial_jetPhase O.shell.p α x.val‖ = 1 from Complex.norm_exp_I_mul_ofReal _,
      mul_one]
    exact mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
  · rw [show uvTaggedPlaneReceivingColumnJet G S O cut unit ix u j c s x n = 0 from
      ite_eq_right ha, Polynomial.coeff_zero, norm_zero]
    positivity

/-- The sum of absolute coefficient norms on the original section
columns is uniform in the section, the compensator truncation order
and the retained positions. The exterior wave spends the plane-distance
reserve. The ratio on the compensator disc spends a separate reserve. -/
theorem uvTaggedPlaneReceivingColumnJet_windowMass_le_on_chart
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) (cut : TorusFirstStepCutoff) (unit : ℂ)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (u : Fin 4 → JetLeg × Q[T]) (j : Fin 4) (c : Fin 2) (s : Pt)
    (W : Finset V) (n : ℕ) {a R κ Ci Cg M : ℝ} (hR : 0 ≤ R) :
    let P := sourceFastSetup S.family S.member
    let black := decide (c = 1)
    let B := (2 * max 1 ‖jetAdaptedMomentumInverse O‖)^2
    let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
    let g (z : Pt) := firstIntegrationSpatialWeight a z * ‖f z‖
    let q := 6 * Fintype.card JetLeg * Ci * ‖P.y‖
    JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ P.s0.val Ci Cg →
    R*q < 1 →
    Summable g → (∑' z, g z) ≤ M →
    (∑ x ∈ W, firstIntegrationSpatialWeight a (s-x.val) *
      ∑ k ∈ Finset.range (n+1), R^k * ‖(uvTaggedPlaneReceivingColumnJet G S O cut unit ix u j c s x n).coeff k‖) ≤
      ‖if black then unit else unit⁻¹‖ * M * (B * (1-R*q)⁻¹) := by
  intro P black B f g q H hsmall hg hM
  have hB : 0 ≤ B := sq_nonneg _
  have hv := uvPrincipalReceivingTest_norm_le_on_chart G S O hO ix u j
  let z (x : V) := if black then s-x.val else x.val-s
  let U := if black then unit else unit⁻¹
  have hq : 0 ≤ q := by dsimp only [q]; positivity [H.line_pos]
  have hgeo : (∑ k ∈ Finset.range (n+1), (R*q)^k) ≤ (1-R*q)⁻¹ := by
    rw [← tsum_geometric_of_lt_one (mul_nonneg hR hq) hsmall]
    exact (summable_geometric_of_lt_one (mul_nonneg hR hq) hsmall).sum_le_tsum _
      (fun _ _ => pow_nonneg (mul_nonneg hR hq) _)
  have hcoeff (x : V) (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
      ‖(uvTaggedPlaneReceivingColumnJet G S O cut unit ix u j c s x n).coeff k‖ ≤
        ‖U‖ * ‖f (z x)‖ * (B * q^k) := by
    have h := uvTaggedPlaneReceivingColumnJet_coeff_norm_le_of_testMass G S O cut unit ix u j c s x
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hB H hv
    cases hb : black <;> simpa only [hb, ite_true, Bool.false_eq_true, ite_false, norm_mul, U, z, black] using h
  have hinj : Function.Injective z := by
    intro x y he
    apply Subtype.ext
    by_cases hb : black
    · exact sub_right_inj.mp (by simpa only [z, ite_eq_left hb] using he)
    · exact sub_left_inj.mp (by simpa only [z, ite_eq_right hb] using he)
  have hweight (x : V) : firstIntegrationSpatialWeight a (s-x.val) =
      firstIntegrationSpatialWeight a (z x) := by
    by_cases hb : black
    · simp only [z, ite_eq_left hb]
    · rw [show z x = x.val-s from ite_eq_right hb, ← neg_sub (s : Pt) x.val,
        firstIntegrationSpatialWeight_neg]
  have hsum : (∑ x ∈ W, g (z x)) ≤ M := by
    rw [← Finset.sum_image (fun _ _ _ _ h => hinj h)]
    exact (hg.sum_le_tsum _ (fun _ _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))).trans hM
  calc
    _ ≤ ∑ x ∈ W, ‖U‖ * g (z x) * (B * (1-R*q)⁻¹) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hweight]
      calc
        _ ≤ firstIntegrationSpatialWeight a (z x) *
            ∑ k ∈ Finset.range (n+1), R^k * (‖U‖ * ‖f (z x)‖ * (B*q^k)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_left (hcoeff x k hk) (pow_nonneg hR _)) (Real.exp_nonneg _)
        _ = (‖U‖ * g (z x) * B) * ∑ k ∈ Finset.range (n+1), (R*q)^k := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_pow]
          dsimp only [g]
          ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hgeo
          (mul_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))) hB)).trans_eq
          (mul_assoc _ _ _)
    _ = (‖U‖ * ∑ x ∈ W, g (z x)) * (B * (1-R*q)⁻¹) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (norm_nonneg _))
      (mul_nonneg hB (inv_nonneg.mpr (sub_nonneg.mpr hsmall.le)))

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

