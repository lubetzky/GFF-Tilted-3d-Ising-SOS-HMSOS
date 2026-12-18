-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVReceiving
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarLiftedColumns
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarLiftedColumns
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionDenominator
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldIncident
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldResolvent
import Mathlib.Tactic

/-! # The pinned deterministic planar UV residual -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped Matrix Topology

/-- The absorbed compensator at a fixed black origin tested on the
white grid wave converges to the sampled planar residual of that mode.
The black leg is pinned before exhaustion, and the retained mask is
the same one used for the cutoff-zero receiving polynomial. -/
theorem physicalT3_nativeUVPlanarPinnedResidual_tendsto_of_memberReserves
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    (m : Finset Pt → ℕ) (ix : (V : Finset Pt) → Fin (m V) ≃ JetLeg × V)
    (i : Fin G.modes) :
    let P := sourceFastSetup S.family S.member
    let D := physicalNativeShellChart (movingNativeChart O)
    let Γ := torusFirstStepModePeriodLattice T
    let q B := finiteVolumeBBFGridMomentum Γ (G.flavorTwist B) ∘ G.grid
    let w := (G.grid i).1
    let H V := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V (ix V)
    let J V := vacuumPlanarSpatial_windowCompensator P V (ix V)
    let K V := H V * (1 + (J V).transpose * H V)⁻¹
    let R V := J V - J V * (K V).transpose * J V
    let white (V : Finset Pt) (k : Fin (m V)) :=
      (vacuumPlanarSpatial_gridEmit G O V (ix V) (whiteVector k)) ⟨G.modes+i.val, by omega⟩
    Tendsto (fun V : Finset Pt =>
      if i ∈ coefficientRgRetainedCutoffModes D 0 (q D) then
        if hp : (0 : Pt) ∈ V then
          (R V *ᵥ white V) ((ix V).symm ((jetBlackLabel w, JetMultiIndex.zero), ⟨0,hp⟩))
        else 0
      else 0) atTop (𝓝 (physicalT3NativePlanarUVResidualDiagonal G O P i)) := by
  classical
  intro P D Γ q w H J K R white
  let a := vacuumPlanarSectionJet P w (q O i)
  let d := vacuumPlanarSectionDiagonal O 0 w
  let χ (x : Pt) := Complex.exp (Complex.I * (momentumPairing (q O i) (rgIntegerDisplacement x) : ℂ))
  let A (V : Finset Pt) : Matrix V V ℂ := fun x y => shellInverseFourierInterpolation
    (fun p => d p * vacuumPlanarSectionJet P w p) (rgIntegerDisplacement (x.val-y.val))
  let t (V : Finset Pt) := (1+(A V).transpose)⁻¹ *ᵥ (fun y : V => χ (-y.val))
  have hPin (V : Finset Pt) (x : V) :
      (R V *ᵥ white V) ((ix V).symm ((jetBlackLabel w, JetMultiIndex.zero),x)) = a*t V x := by
    let b (p : V × Fin 2) := (ix V).symm ((jetBlackLabel p.2, JetMultiIndex.zero),p.1)
    let z (p : V × Fin 2) (e : JetMultiIndex) := (ix V).symm ((jetWhiteLabel p.2,e),p.1)
    let L : Matrix (V × Fin 2) (Fin (m V)) ℂ := fun p u => if u = b p then 1 else 0
    let W : Matrix (Fin (m V)) (V × Fin 2) ℂ := fun u p => ∑ e : Option (Fin 2),
      if u = z p (e.elim JetMultiIndex.zero JetMultiIndex.unit) then
        lastMode_compensatingJetCoefficient P p.2 e else 0
    let F := 1 + (J V).transpose * H V
    let B := 1 + (L*H V)*W
    let block (f : Fin 2) : Matrix V V ℂ := 1 + Matrix.of (fun y z =>
      shellInverseFourierInterpolation (fun p =>
        vacuumPlanarSectionDiagonal O 0 f p * vacuumPlanarSectionJet P f p)
        (rgIntegerDisplacement (y.val-z.val)))
    have hJ : (J V).transpose = W * L := by
      ext u v
      rw [Matrix.transpose_apply]
      change vacuumPlanarSpatial_windowCompensator P V (ix V) v u = ∑ p, W u p * L p v
      simp only [vacuumPlanarSpatial_windowCompensator, Matrix.sum_apply, W, L, Finset.sum_mul]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro e _
      exact vacuumPlanarSpatial_single_eq_insert_select (b (y,f))
        (z (y,f) (e.elim JetMultiIndex.zero JetMultiIndex.unit)) u v
        (lastMode_compensatingJetCoefficient P f e)
    have hF : F.det ≠ 0 :=
      (vacuumPlanarSpatial_sectionAbsorption_of_memberInverseReserves P O M hM 0
        (vacuumPlanarSpatial_sectionDiagonal_white_integrable P O hM 0) V (ix V)).1
    have hR : R V = J V * F.transpose⁻¹ := by
      have hLeft : F.transpose⁻¹ * F.transpose = 1 :=
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by simpa only [Matrix.det_transpose] using hF))
      have hRight : F.transpose⁻¹ * ((H V).transpose * J V) = 1 - F.transpose⁻¹ := by
        have he : F.transpose = 1 + (H V).transpose * J V := by
          simp [F, Matrix.transpose_mul]
        rw [he, Matrix.mul_add, Matrix.mul_one] at hLeft
        rw [← he] at hLeft
        exact eq_sub_of_add_eq (by simpa only [add_comm] using hLeft)
      change J V - J V * (H V * F⁻¹).transpose * J V = _
      rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.mul_assoc (J V),
        Matrix.mul_assoc F.transpose⁻¹, hRight, Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel]
    have hB : B.det ≠ 0 := by
      change (1+(L*H V)*W).det ≠ 0
      rw [Matrix.det_one_add_mul_comm (L*H V) W, ← Matrix.mul_assoc, ← hJ]
      exact hF
    have hTranspose : B.transpose = 1 + W.transpose * (L * H V).transpose := by
      simp [B, Matrix.transpose_mul]
    have hMove : W.transpose *ᵥ (F.transpose⁻¹ *ᵥ white V) =
        B.transpose⁻¹ *ᵥ (W.transpose *ᵥ white V) := by
      have hFt : F.transpose = 1 + (L * H V).transpose * W.transpose := by
        simp only [F, hJ, Matrix.mul_assoc, Matrix.transpose_add, Matrix.transpose_one,
          Matrix.transpose_mul]
      rw [hFt, hTranspose]
      exact vacuumPlanarSpatial_inverseWave_select _ _ _ (by
        rw [← hTranspose, Matrix.det_transpose]
        exact hB)
    have hBlocks : B.transpose⁻¹ = Matrix.blockDiagonal (fun f => (block f)⁻¹.transpose) := by
      rw [← Matrix.transpose_nonsing_inv,
        (physicalT3_nativeUVSectionFieldReduced_eq_blocks P O hM 0 V (ix V)).2,
        Matrix.blockDiagonal_transpose]
    have hInput (p : V × Fin 2) :
        (W.transpose *ᵥ white V) p = if p.2 = w then a * χ (-p.1.val) else 0 := by
      have hv (e : JetMultiIndex) : white V (z p e) =
          if p.2 = w then jetLegMultiplier (jetWhiteLabel p.2) e (q O i) * χ (-p.1.val) else 0 :=
        vacuumPlanarSpatial_gridEmit_white_jet G O V (ix V) p.1 p.2 i e
      change (∑ u, W u p * white V u) = _
      simp only [W, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hv]
      obtain ⟨y,f⟩ := p
      by_cases h : f = w
      · subst f
        have hw : (y,w).2 = w := rfl
        simp only [ite_eq_left hw]
        exact vacuumPlanarSpatial_whiteInputJet_factor P w (q O i) (χ (-y.val))
      · simp [h]
    have hSelect (v : V × Fin 2 → ℂ) : (L.transpose *ᵥ v) (b (x,w)) = v (x,w) := by
      have hb : Function.Injective b := by
        intro p₁ p₂ h
        have he := (ix V).symm.injective h
        have hx := congrArg Prod.snd he
        have hf := congrArg (fun p : JetLeg × V => infraredLabelFlavor p.1.1) he
        have hf' (f : Fin 2) : infraredLabelFlavor (jetBlackLabel f) = f := by
          fin_cases f <;> decide
        exact Prod.ext hx (by simpa only [hf'] using hf)
      change (∑ p : V × Fin 2, (if b (x,w) = b p then 1 else 0) * v p) = v (x,w)
      simp only [hb.eq_iff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    have hJt : J V = L.transpose * W.transpose := by
      simpa only [Matrix.transpose_transpose, Matrix.transpose_mul] using
        congrArg Matrix.transpose hJ
    change (R V *ᵥ white V) (b (x,w)) = _
    rw [hR, hJt, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMove, hSelect, hBlocks,
      mulVec_blockDiagonal_at]
    simp only [hInput]
    change (((block w)⁻¹.transpose) *ᵥ (a • fun y : V => χ (-y.val))) x = _
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.transpose_nonsing_inv,
      Matrix.transpose_add, Matrix.transpose_one]
    rfl
  by_cases hi : i ∈ coefficientRgRetainedCutoffModes D 0 (q D)
  · simp only [ite_eq_left hi]
    have ht := (vacuumPlanarSpatial_fieldGridWave_tendsto_of_memberReserves G S O hO hM 0 i).2.2 0
    change Tendsto (fun V : Finset Pt => if hp : (0 : Pt) ∈ V then t V ⟨0,hp⟩ else 0)
      atTop (𝓝 ((physicalTorusUVJetFactor G S O 0 i)⁻¹ * χ (-0))) at ht
    have hf : 1+d (q O i)*a = physicalTorusUVJetFactor G S O 0 i :=
      vacuumPlanarSpatial_fieldGridDenominator_eq_jetFactor G S O hO 0 i
    have hχ : χ (-0) = 1 := by simp [χ, momentumPairing, rgIntegerDisplacement]
    have hFinal : a * ((physicalTorusUVJetFactor G S O 0 i)⁻¹ * χ (-0)) =
        physicalT3NativePlanarUVResidualDiagonal G O P i := by
      change _ = if i ∈ coefficientRgRetainedCutoffModes D 0 (q D) then a / (1+d (q O i)*a) else 0
      rw [ite_eq_left hi, hχ, hf, mul_one, div_eq_mul_inv]
    rw [← hFinal]
    refine (ht.const_mul a).congr' (Eventually.of_forall fun V => ?_)
    by_cases hp : (0 : Pt) ∈ V
    · simp only [dite_eq_left hp, hPin]
    · simp only [dite_eq_right hp, mul_zero]
  · have hz : physicalT3NativePlanarUVResidualDiagonal G O P i = 0 := by
      change (if i ∈ coefficientRgRetainedCutoffModes D 0 (q D) then a / (1+d (q O i)*a) else 0) = 0
      exact ite_eq_right hi
    simpa only [ite_eq_right hi, hz] using
      (tendsto_const_nhds : Tendsto (fun _ : Finset Pt => (0 : ℂ)) atTop (𝓝 0))

end TiltedIsing.Impl.RG.Packet3
