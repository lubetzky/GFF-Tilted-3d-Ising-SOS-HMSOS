-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumImages
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneImageExhaustion
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneImageExhaustion
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedLiftIndex
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumImages
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedImagePointCap
import Mathlib.Tactic

/-! # The affine image coset of an ordered pair of plane sources -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer

/-- For an ordered word `[e,f]`, the displacement controlling the
lifted two-source weight includes the fixed offset of the second mark.
The bound uses the actual lifted diameter. -/
theorem vacuumPlanar_twoSourceImage_displacement_le_diameter
    (Γ : AddSubgroup Pt) (e f : CoefficientRgEdge) (γ : Γ) :
    let y := (repeatedSourceImageEquiv Γ f γ).val
    momentumNorm (rgIntegerDisplacement (anchor f - anchor e + γ.val)) ≤
      coefficientRgEdgeTupleDiameter (Fin.cons e (fun _ : Fin 1 => y)) := by
  intro y
  have hδ : anchor f - anchor e + γ.val = anchor y - anchor e := by
    dsimp only [y]
    rw [repeatedSourceImageEquiv_anchor]
    abel
  rw [hδ, coefficientRgEdgeTupleDiameter, dite_eq_right (by decide : (2 : ℕ) ≠ 0)]
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ ((1,0) : Fin 2 × Fin 2)))
  change momentumNorm (rgIntegerDisplacement (anchor y - anchor e)) ≤
    Real.sqrt (((y.1.1 - e.1.1 : ℤ) : ℝ) ^ 2 + ((y.1.2 - e.1.2 : ℤ) : ℝ) ^ 2)
  rw [anchor_eq, anchor_eq]
  simp only [Prod.sub_def, momentumNorm, rgIntegerDisplacement]
  rw [show (-y.1.2 - -e.1.2 : ℤ) = -(y.1.2 - e.1.2) by abel, Int.cast_neg, neg_sq]

/-- A uniform native bound with the lifted diameter retained gives the
joint signed two-source sum on the affine coset of the second mark.
At image zero the readout uses the original ordered word `[e,f]`. -/
theorem vacuumPlanar_twoSourceImages_hasSum_of_weightedMass
    {κ H lo : ℝ} (hκ : 0 < κ) (hH : 0 < H) (hlo : 0 < lo)
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (T : RGTorusShape) (hshape : rgTorusShapeNorm T ≤ H)
    (s : ℝ) (hs : 0 < s) (hsize : lo ≤ (T.scale : ℝ) * s) (e f : CoefficientRgEdge)
    (B : ℝ) (hB : 0 ≤ B) :
    let Γ := torusFirstStepModePeriodLattice T
    let lift (γ : Γ) := (repeatedSourceImageEquiv Γ f γ).val
    let word (γ : Γ) : SourceWord := [e, lift γ]
    let δ (γ : Γ) := coefficientRgEdgeTupleDiameter (Fin.cons e (fun _ : Fin 1 => lift γ))
    let row (γ : Γ) (i : BulkVacuumRowIndex 2) := bulkVacuumBBFRow g U (word γ) i
    let read (γ : Γ) := connectedScalar g U (word γ)
    (∀ γ, Summable (fun i => Real.exp (κ * Real.sqrt (s * δ γ)) * ‖row γ i‖) ∧
      (∑' i, Real.exp (κ * Real.sqrt (s * δ γ)) * ‖row γ i‖) ≤ B) →
    Summable (fun i : Γ × BulkVacuumRowIndex 2 => ‖row i.1 i.2‖) ∧
    Summable (fun γ => ‖read γ‖) ∧
    HasSum (fun i : Γ × BulkVacuumRowIndex 2 => row i.1 i.2) (∑' γ, read γ) ∧
    (∑' γ, read γ) = connectedScalar g U [e,f] +
      ∑' γ : {γ : Γ // γ ≠ 0}, read γ.val := by
  intro Γ lift word δ row read hWeighted
  obtain ⟨_, _, hEnv⟩ := hmsosSampledShell_imageEnvelope_le_one_add_winding
    κ H⁻¹ lo hκ (inv_pos.mpr hH) hlo
  have hN : 0 < (T.scale : ℝ) := by
    change 0 < ((T.scale : ℕ) : ℝ)
    exact_mod_cast T.scale.property
  let localDecay (γ : Γ) := Real.exp (-κ * Real.sqrt
    (s * momentumNorm (rgIntegerDisplacement (anchor f - anchor e + γ.val))))
  have hDecay : Summable localDecay :=
    (hEnv Γ (physicalTorusPeriodBasis T) (T.scale : ℝ) s hN hs hsize
      (physicalTorusPeriodBounds T H hH hshape).2 (anchor f - anchor e)).1
  have hRow (γ : Γ) : Summable (fun i => ‖row γ i‖) ∧
      (∑' i, ‖row γ i‖) ≤ B * localDecay γ := by
    have hd : _ ≤ δ γ := vacuumPlanar_twoSourceImage_displacement_le_diameter Γ e f γ
    have hle := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd hs.le)) hκ.le
    simpa only [localDecay, neg_mul] using strip_image_weight (row γ) hB hle (hWeighted γ)
  have hJoint : Summable (fun i : Γ × BulkVacuumRowIndex 2 => ‖row i.1 i.2‖) :=
    (summable_prod_of_nonneg (fun i : Γ × BulkVacuumRowIndex 2 => norm_nonneg (row i.1 i.2))).mpr
      ⟨fun γ => (hRow γ).1, (hDecay.mul_left B).of_nonneg_of_le
        (fun γ => tsum_nonneg fun i => norm_nonneg (row γ i)) (fun γ => (hRow γ).2)⟩
  have hRead (γ : Γ) : HasSum (row γ) (read γ) :=
    bulkVacuumBBFRows_hasSum_of_summable g U (by simp [word]) (hRow γ).1
  have h := imageRows_hasSum_of_summable row read hJoint hRead
  have hf : lift 0 = f := by
    apply Prod.ext
    · apply Prod.ext <;> simp [lift, repeatedSourceImageEquiv]
    · rfl
  have hzero : read 0 = connectedScalar g U [e,f] := by simp only [read, word, hf]
  exact ⟨hJoint, h.1, h.2.1, h.2.2.trans (congrArg (· + _) hzero)⟩

end TiltedIsing.Impl.RG.Packet3
