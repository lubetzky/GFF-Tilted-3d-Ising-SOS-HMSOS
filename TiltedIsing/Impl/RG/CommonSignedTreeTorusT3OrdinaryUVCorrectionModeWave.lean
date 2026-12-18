-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionModeJet
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! # The native UV displacement kernel on the charged plane waves -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- The bare plane test at a sampled wave number in the indicated charge. -/
@[expose] noncomputable def physicalT3UVModeWave
    (black : Bool) (w : Fin 2) (q : ℝ × ℝ) (x : JetLeg × Pt) : ℂ :=
  let χ := finiteVolumeJetChargeCharacter (jetBlackLabel 0) q
  physicalT3UVModeJet black w q x.1 * χ (if black then x.2 else -x.2)

private theorem modeCharacter_norm (q : ℝ × ℝ) (x : Pt) :
    ‖finiteVolumeJetChargeCharacter (jetBlackLabel 0) q x‖ = 1 := by
  change ‖Complex.exp (Complex.I * ((_ : ℝ) : ℂ))‖ = 1
  exact Complex.norm_exp_I_mul_ofReal _

/-- Each full block has a uniform absolute row bound at fixed chart data.
The bound is used for fixed powers, so it can exceed one. -/
theorem physicalT3_uvPlaneInsertion_rowBound
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram) (black : Bool) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i, Summable (fun j => ‖physicalT3UVPlaneInsertion P O black i j‖) ∧
      (∑' j, ‖physicalT3UVPlaneInsertion P O black i j‖) ≤ D := by
  classical
  let d (i j : JetLeg) (x : Pt) := physicalT3UVPlaneInsertionAt P O black i j x
  let C := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)
  have hc (b w : JetLeg) :
      Summable (fun x : Pt => ‖C.value (b,x) (w,0)‖) :=
    (hC.line_summable b w).of_nonneg_of_le (fun _ => norm_nonneg _) fun x => by
      apply le_mul_of_one_le_right (norm_nonneg _)
      exact Real.one_le_exp (mul_nonneg hC.kappa_nonneg (Real.sqrt_nonneg _))
  have hd (i j : JetLeg) : Summable (fun x => ‖d i j x‖) := by
    apply summable_norm_iff.mpr
    cases black
    · exact (summable_sum (fun b (_ : b ∈ Finset.univ) => (hc b i).of_norm.mul_right
        (physicalT3UVLocalMatrix P b j))).neg
    · exact (summable_sum (fun b (_ : b ∈ Finset.univ) => (hc i b).of_norm.mul_right
        (physicalT3UVLocalMatrix P j b))).neg
  let E (x : Pt) : Pt ≃ Pt :=
    if black then (Equiv.neg Pt).trans (Equiv.addLeft x) else Equiv.addRight (-x)
  have hE (x y : Pt) : E x y = if black then x-y else y-x := by
    cases black <;> simp [E, sub_eq_add_neg]
  let D := ∑ i : JetLeg, ∑ j : JetLeg, ∑' x : Pt, ‖d i j x‖
  refine ⟨D, by positivity, ?_⟩
  intro i
  have hrow (j : JetLeg × Pt) : physicalT3UVPlaneInsertion P O black i j = d i.1 j.1 (E i.2 j.2) := by
    rw [physicalT3_uvPlaneInsertion_eq_displacement,hE]
  have hs (j : JetLeg) : Summable (fun x => ‖d i.1 j (E i.2 x)‖) :=
    (E i.2).summable_iff.mpr (hd i.1 j)
  simp only [hrow]
  have hAbs : Summable (fun j : JetLeg × Pt => ‖d i.1 j.1 (E i.2 j.2)‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨hs, Summable.of_finite⟩
  refine ⟨hAbs, ?_⟩
  rw [hAbs.tsum_prod, tsum_fintype]
  have hsum (j : JetLeg) : (∑' x, ‖d i.1 j (E i.2 x)‖) = ∑' x, ‖d i.1 j x‖ :=
    (E i.2).tsum_eq (fun x : Pt => ‖d i.1 j x‖)
  simp_rw [hsum]
  exact Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => norm_nonneg _)
    (Finset.mem_univ i.1)

/-- The Fourier eigenvalue acts on the complete physical plane wave with
the black direct and white transposed displacement conventions. -/
theorem physicalT3_uvPlaneInsertion_hasSum_modeWave
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves P O M)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    (black : Bool) (w : Fin 2) (q : ℝ × ℝ) (hq : |q.1| ≤ Real.pi ∧ |q.2| ≤ Real.pi)
    (i : JetLeg × Pt) :
    let v := physicalT3UVModeWave black w q
    HasSum (fun j => physicalT3UVPlaneInsertion P O black i j * v j)
      (-(vacuumPlanarSectionDiagonal O 0 w q * vacuumPlanarSectionJet P w q) * v i) := by
  classical
  intro v
  let χ := finiteVolumeJetChargeCharacter (jetBlackLabel 0) q
  let d (j : JetLeg) := physicalT3UVModeJet black w q j
  let C := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)
  let J := physicalT3UVLocalMatrix P
  let A := physicalT3UVPairSymbol O q
  let factor := χ (if black then i.2 else -i.2)
  let S (j : JetLeg) := if black then -∑ b, A i.1 b * J j b else -∑ b, A b i.1 * J b j
  have hrow (j : JetLeg) :
      HasSum (fun y : Pt => physicalT3UVPlaneInsertion P O black i (j,y) * v (j,y))
        ((S j * d j) * factor) := by
    cases h : black
    · have ht (b : JetLeg) := (physicalT3_uvCorrectionFourier_translate
        (fun x : Pt => C.value (b,x) (i.1,0)) χ (A b i.1)
        (physicalT3_uvCorrectionPair_hasSum_fourier P O hM hC q hq b i.1).2 i.2).2
      have hs := hasSum_sum (s := Finset.univ) (fun b (_ : b ∈ Finset.univ) =>
        ((ht b).mul_right (J b j * d j)).neg)
      convert hs using 1
      · funext y
        symm
        rw [physicalT3_uvPlaneInsertion_eq_displacement]
        simp only [h, Bool.false_eq_true, ite_false, physicalT3UVPlaneInsertionAt, v,
          physicalT3UVModeWave, ← Finset.sum_neg_distrib, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b _
        simp only [C, χ, J, d, h]
        ring
      · symm
        simp only [S, factor, h, Bool.false_eq_true, ite_false, ← Finset.sum_neg_distrib, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b _
        ring
    · have ht (b : JetLeg) := (physicalT3_uvCorrectionFourier_translate
        (fun x : Pt => C.value (i.1,x) (b,0)) χ (A i.1 b)
        (physicalT3_uvCorrectionPair_hasSum_fourier P O hM hC q hq i.1 b).2 i.2).1
      have hs := hasSum_sum (s := Finset.univ) (fun b (_ : b ∈ Finset.univ) =>
        ((ht b).mul_right (J j b * d j)).neg)
      convert hs using 1
      · funext y
        symm
        rw [physicalT3_uvPlaneInsertion_eq_displacement]
        simp only [h, ite_true, physicalT3UVPlaneInsertionAt, v, physicalT3UVModeWave,
          ← Finset.sum_neg_distrib, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b _
        simp only [C, χ, J, d, h]
        ring
      · symm
        simp only [S, factor, h, ite_true, ← Finset.sum_neg_distrib, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b _
        ring
  obtain ⟨D, _, hD⟩ := physicalT3_uvPlaneInsertion_rowBound P O hC black
  let B := ∑ j : JetLeg, ‖d j‖
  have hs : Summable (fun j => physicalT3UVPlaneInsertion P O black i j * v j) :=
    ((hD i).1.mul_right B).of_norm_bounded fun j => by
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      change ‖d j.1 * χ (if black then j.2 else -j.2)‖ ≤ B
      rw [norm_mul,modeCharacter_norm,mul_one]
      exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j.1)
  apply hs.hasSum_iff.mpr
  rw [hs.tsum_prod]
  simp_rw [(hrow _).tsum_eq, tsum_fintype, ← Finset.sum_mul]
  rw [show (∑ j, S j * d j) = _ from physicalT3_uvInsertionSymbol_mul_modeJet P O black w q i.1]
  change _ = _ * (d i.1 * factor)
  ring

end TiltedIsing.Impl.RG.Packet3
