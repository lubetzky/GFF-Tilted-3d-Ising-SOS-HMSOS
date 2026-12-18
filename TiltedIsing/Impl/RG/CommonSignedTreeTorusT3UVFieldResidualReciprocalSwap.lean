-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualRepinFourier
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualTaggedSymbol
import TiltedIsing.Impl.RG.RenormalizedTreeCutoffFourier

/-! # The pinned quadratic swap on the full conserving set -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped Classical

private theorem residual_charge_as_character (a : Fin 4) (q : ℝ × ℝ) (x : Pt) :
    finiteVolumeJetChargeCharacter a q x =
      renormalizedLatticeCharacter (infraredSignedMomentum a q) x := by
  change Complex.exp _ = Complex.exp _
  unfold infraredSignedMomentum jetLabelSign
  split_ifs <;> congr 1 <;> simp [momentumPairing, sourceMomentumDot] <;> ring

private theorem residual_character_neg (q : ℝ × ℝ) (x : Pt) :
    renormalizedLatticeCharacter q (-x) = (renormalizedLatticeCharacter q x)⁻¹ := by
  rw [renormalizedLatticeCharacter, renormalizedLatticeCharacter, ← Complex.exp_neg]
  congr 1
  simp [sourceMomentumDot, rgIntegerDisplacement]
  ring

/-- The Fermi phase from moving the pin cancels the two quasiparticle
phases together on the reciprocal set. This also covers different
flavours and different characters on that set. -/
theorem physicalT3_uvPlanarResidual_repin_phase_of_reciprocal
    (p : Fin 2 → ℝ × ℝ) (u v : JetLeg) (q₀ q₁ : ℝ × ℝ) (x : Pt)
    (h : InfraredReciprocalMomentum
      (infraredSignedMomentum u.1 (p (infraredLabelFlavor u.1) + q₀) +
       infraredSignedMomentum v.1 (p (infraredLabelFlavor v.1) + q₁))) :
    finiteVolumeJetChargeCharacter u.1 q₀ (-x) *
      renormalizedLatticeCharacter (jetWordMomentum p (![u,v] : Fin 2 → JetLeg)) (-x) =
      finiteVolumeJetChargeCharacter v.1 q₁ x := by
  have hAdd (a : Fin 4) (k l : ℝ × ℝ) :
      infraredSignedMomentum a (k+l) = infraredSignedMomentum a k + infraredSignedMomentum a l := by
    unfold infraredSignedMomentum
    split_ifs <;> simp [add_comm]
  let q := infraredSignedMomentum u.1 q₀ + jetWordMomentum p (![u,v] : Fin 2 → JetLeg)
  let r := infraredSignedMomentum v.1 q₁
  have hq : InfraredReciprocalMomentum (q + r) := by
    simpa only [hAdd, q, r, jetWordMomentum, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_assoc, add_left_comm, add_comm] using h
  have hc := renormalizedLatticeCharacter_eq_one_of_reciprocal hq (-x)
  rw [renormalizedLatticeCharacter_add_momentum, residual_character_neg r] at hc
  have hr : renormalizedLatticeCharacter r x ≠ 0 := Complex.exp_ne_zero _
  rw [mul_inv_eq_iff_eq_mul₀ hr, one_mul] at hc
  rw [residual_charge_as_character, ← renormalizedLatticeCharacter_add_momentum,
    residual_charge_as_character]
  exact hc

/-- Under the actual reciprocal test, reversing the receiving order
negates the planar pinned symbol at the same derivative labels. -/
theorem physicalT3_uvPlanarTaggedResidual_swapFourier_of_reciprocal
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (K : ℕ → Raw)
    (J : JetKernel p) (hJ : K 0 = J.value)
    (u v : JetLeg) (q₀ q₁ : ℝ × ℝ)
    (h : InfraredReciprocalMomentum
      (infraredSignedMomentum u.1 (p (infraredLabelFlavor u.1) + q₀) +
       infraredSignedMomentum v.1 (p (infraredLabelFlavor v.1) + q₁))) :
    (∑' t : (Fin 1 → Pt) × OrderedFieldRoot,
      finiteVolumeJetChargeCharacter u.1 q₀ (t.1 0) *
        physicalT3NativeUVPlanarTaggedRoot g K 0 t.2 2 ![v,u] (Fin.cons 0 t.1)) =
    -(∑' t : (Fin 1 → Pt) × OrderedFieldRoot,
      finiteVolumeJetChargeCharacter v.1 q₁ (t.1 0) *
        physicalT3NativeUVPlanarTaggedRoot g K 0 t.2 2 ![u,v] (Fin.cons 0 t.1)) := by
  rw [physicalT3_uvPlanarTaggedResidual_swap_pinnedFourier g K J hJ u v
    (fun x => finiteVolumeJetChargeCharacter u.1 q₀ (x 0))]
  congr 1
  exact tsum_congr fun t => by
    rw [Pi.neg_apply, physicalT3_uvPlanarResidual_repin_phase_of_reciprocal p u v q₀ q₁ (t.1 0) h]

end TiltedIsing.Impl.RG.Packet3
