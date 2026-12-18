-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVReleasedPatchUnits
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVBareCorrectionImages
import TiltedIsing.Impl.RG.RenormalizedTreePhysicalKernels
import Mathlib.Tactic

/-! # The Fermi phase and the common orientation gauge of the released pair -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]

/-- The phase of the released ordered black–white pair is the same
charged character that shifts the physical grid in that flavour. -/
theorem physicalT3_releasedPair_fermiPhase_eq_charge
    (p : Fin 2 → ℝ × ℝ) (w : Fin 2) (b a : Pt) :
    infraredFermiPhase p ![jetBlackLabel w, jetWhiteLabel w] ![b, a] =
      finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) (b - a) := by
  have hb : (jetBlackLabel w).val % 2 = 0 := by simp [jetBlackLabel]
  have hw : (jetWhiteLabel w).val % 2 ≠ 0 := by simp [jetWhiteLabel]
  have hfb : infraredLabelFlavor (jetBlackLabel w) = w := by
    apply Fin.ext
    simp [infraredLabelFlavor, jetBlackLabel]
  have hfw : infraredLabelFlavor (jetWhiteLabel w) = w := by
    apply Fin.ext
    simp only [infraredLabelFlavor, jetWhiteLabel]
    omega
  simp only [infraredFermiPhase, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, hfb, hfw, infraredSignedMomentum, hb, hw, ite_true, ite_false]
  rw [← Complex.ofReal_add]
  change Complex.exp (Complex.I * ((sourceMomentumDot (p w) (rgIntegerDisplacement b) +
    sourceMomentumDot (-p w) (rgIntegerDisplacement a) : ℝ) : ℂ)) =
    Complex.exp (Complex.I * ((jetLabelSign (jetBlackLabel w) *
      momentumPairing (p w) (rgIntegerDisplacement (b-a)) : ℝ) : ℂ))
  have hs : jetLabelSign (jetBlackLabel w) = 1 := by simp only [jetLabelSign, hb, ite_true]
  have hdot : sourceMomentumDot (p w) (rgIntegerDisplacement b) +
      sourceMomentumDot (-p w) (rgIntegerDisplacement a) =
      jetLabelSign (jetBlackLabel w) * momentumPairing (p w) (rgIntegerDisplacement (b-a)) := by
    simp only [hs, one_mul, sourceMomentumDot, momentumPairing, rgIntegerDisplacement,
      Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
    ring
  rw [hdot]

/-- On lifted endpoints in Kasteleyn coordinates, the orientation
factors at the two outgoing sites cancel the inverse physical twist in
the sampled covariance. The remaining phase is the original
black–white Fermi phase, at the two absolute endpoint positions. -/
theorem physicalT3_releasedPair_orientation_mul_twist_eq_fermiPhase
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) (w : Fin 2) (b a : Pt) :
    let τ := torusFirstStepOrientationCharacter G.twist
    (τ b * (τ a)⁻¹) * G.flavorTwist O w (b-a) =
      infraredFermiPhase O.shell.p ![jetBlackLabel w, jetWhiteLabel w] ![b, a] := by
  intro τ
  rw [physicalT3_releasedPair_fermiPhase_eq_charge]
  let z := finiteVolumeJetChargeCharacter (jetBlackLabel w) (O.shell.p w) (b-a)
  have hτ : τ b * (τ a)⁻¹ = τ (b-a) := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
  rw [hτ]
  simp only [CoefficientRgSampledPhysicalGrid.flavorTwist, finiteVolumeBBFFlavorTwist,
    AddChar.mul_apply, AddChar.inv_apply']
  change τ (b-a) * (z * (τ (b-a))⁻¹) = z
  have h := (τ.val_isUnit (b-a)).ne_zero
  calc
    τ (b-a) * (z * (τ (b-a))⁻¹) = z * (τ (b-a) * (τ (b-a))⁻¹) := mul_left_comm _ _ _
    _ = z := by rw [mul_inv_cancel₀ h, mul_one]

private theorem releasedPair_gaugeFactors (g ub vb uw vw fb fw τ phase pair series : ℂ)
    (h : (vb * uw) * τ = phase) :
    (g * ((ub * vb * fb) * (uw * vw * fw))) * (τ * (pair + series)) =
      (g * (ub * vw) * (fb * fw)) * (phase * (pair + series)) := by
  rw [← h]
  ring

/-- With both patch legs in their principal images, the original
torus correction factor is the independent plane pairing and its
signed image correction on the same lifted sites. The patch
orientation of the input sites and the mode gauge are explicit.
Each nonprincipal correction image keeps its window complement. -/
theorem physicalT3_releasedPatchPair_eq_plane_add_images_of_memberReserves
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves P O M) (w : Fin 2)
    (hτ : ∀ x, ‖G.flavorTwist O w x‖ = 1)
    (cut : TorusFirstStepCutoff) {r : ℝ} (hr : r ≠ 0)
    (xb xw zb zw : HexCoord) (W : Finset Γ[T]) :
    let R := torusFirstStepModeCoordinates
    let τ := torusFirstStepOrientationCharacter G.twist
    let b := R zb
    let a := R zw
    let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
    let g := vacuumPlanarSectionDiagonal O 0
    let plane (b' a' : Pt) := (sourceRGShellPairing O g).value
      ((jetBlackLabel w, JetMultiIndex.zero), b') ((jetWhiteLabel w, JetMultiIndex.zero), a')
    let image (γ : Γ[T]) := G.flavorTwist O w γ.val * plane (b + γ.val) a
    let phase := infraredFermiPhase O.shell.p ![jetBlackLabel w, jetWhiteLabel w] ![b, a]
    (physicalT3OuterSiteLine cut G.twist r 1 xb zb (0 : Γ[T]) *
      physicalT3OuterSiteLine cut G.twist r 0 xw zw (0 : Γ[T])) *
        finiteVolumeBBFGridPairing Γ[T] (G.flavorTwist O) g
          (w, JetMultiIndex.zero, (b : Q[T])) (w, JetMultiIndex.zero, (a : Q[T])) =
      (torusFirstStepModeGauge G.twist * ((τ (R xb))⁻¹ * τ (R xw)) *
        (f (R (xb-zb)) * f (R (zw-xw)))) *
      (phase * (plane b a + ((∑ γ ∈ W.erase 0, image γ) +
        ∑' γ : {γ : Γ[T] // γ ∉ W.erase 0 ∧ γ ≠ 0}, image γ.val))) := by
  classical
  intro R τ b a f g plane image phase
  let c := G.flavorTwist O w (b-a)
  let sampled := finiteVolumeBBFGridPairing Γ[T] (G.flavorTwist O) g
    (w, JetMultiIndex.zero, (b : Q[T])) (w, JetMultiIndex.zero, (a : Q[T]))
  let series := (∑ γ ∈ W.erase 0, image γ) +
    ∑' γ : {γ : Γ[T] // γ ∉ W.erase 0 ∧ γ ≠ 0}, image γ.val
  have hd : c⁻¹ * sampled - plane b a = series :=
    physicalT3_bareCorrectionPair_sub_plane_eq_images_of_memberReserves G P O hM w hτ b a W
  have hsampled : sampled = c * (plane b a + series) := by
    have hc : c ≠ 0 := ((G.flavorTwist O w).val_isUnit (b-a)).ne_zero
    have hs : c⁻¹ * sampled = plane b a + series :=
      (sub_eq_iff_eq_add.mp hd).trans (add_comm _ _)
    have hs' := congrArg (c * ·) hs
    rwa [← mul_assoc, mul_inv_cancel₀ hc, one_mul] at hs'
  have hlegs :
      physicalT3OuterSiteLine cut G.twist r 1 xb zb (0 : Γ[T]) *
        physicalT3OuterSiteLine cut G.twist r 0 xw zw (0 : Γ[T]) =
        torusFirstStepModeGauge G.twist *
          (((τ (R xb))⁻¹ * τ b * f (R (xb-zb))) *
            ((τ a)⁻¹ * τ (R xw) * f (R (zw-xw)))) := by
    simpa only [ZeroMemClass.coe_zero, AddChar.map_zero_eq_one, one_mul, add_zero, τ, R, f, b, a]
      using physicalT3_outerSiteLine_blackWhite_mul_eq_gauge cut G.twist hr xb xw zb zw
        (0 : Γ[T]) (0 : Γ[T])
  have hphase : (τ b * (τ a)⁻¹) * c = phase :=
    physicalT3_releasedPair_orientation_mul_twist_eq_fermiPhase G O w b a
  change _ * sampled = _ * (phase * (plane b a + series))
  rw [hlegs, hsampled]
  exact releasedPair_gaugeFactors (torusFirstStepModeGauge G.twist)
    (τ (R xb))⁻¹ (τ b) (τ a)⁻¹ (τ (R xw)) (f (R (xb-zb))) (f (R (zw-xw))) c phase
      (plane b a) series hphase

/-- A plane window site and its Kasteleyn coordinate can share the
negative position convention of the raw outer kernel exactly on the
vertical axis. Away from that axis the two position maps require a
coordinate transport. -/
theorem physicalT3_releasedPatch_rawPosition_eq_mode_iff (z : HexCoord) :
    -z = torusFirstStepModeCoordinates z ↔ z.1 = 0 := by
  constructor
  · intro h
    have hx := congrArg Prod.fst h
    change -z.1 = z.1 at hx
    omega
  · intro hz
    apply Prod.ext
    · change -z.1 = z.1
      rw [hz, neg_zero]
    · rfl

end TiltedIsing.Impl.RG.Packet3
