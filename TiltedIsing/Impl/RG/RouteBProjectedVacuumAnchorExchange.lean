-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumRows
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningVacuumForest
import all TiltedIsing.Impl.Transfer.HmsosSampledOneSourceWickLinearity

/-! # Absolute anchor exchanges in the signed vacuum forest -/

public section

namespace TiltedIsing.Impl.RG

open Packet3

private theorem vacuumForestRow_update_tsum
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    (d : SourceRGVacuumColorDatum r) (K : Fin r → SourceRGRawKernel) (i : Fin r)
    {I : Type*} (U : I → SourceRGRawKernel) (z : BulkVacuumOccurrences d) :
    let F (W : SourceRGRawKernel) := sourceRGVacuumForestRow g d (Function.update K i W) z
    F (fun n a x => ∑' u, U u n a x) = ∑' u, F (U u) := by
  classical
  intro F
  let y := jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
    (fun i => (Fin.cast d.vacuum i).elim0)
  let a (j : Fin r) (l : Fin (d.family.words j).length) := (y ((d.family.words j).get l)).1
  let x (j : Fin r) (l : Fin (d.family.words j).length) := (y ((d.family.words j).get l)).2
  let f (W : SourceRGRawKernel) (j : Fin r) :=
    sourceRGRawMaskedInput d.family d.mask (Function.update K i W) j (a j) (x j)
  let B := gaussianMarkedTreeCoefficient d.family id id (renormalizedExternalVectors _)
      (jetKernelOneStepCovariance g.value z) (renormalizedExternalMonomial _)
  let V : SourceRGRawKernel := fun n a x => ∑' u, U u n a x
  let C := (∏ j ∈ Finset.univ.erase i, f V j) * B
  have hFactor (W : SourceRGRawKernel) : F W = f W i * C := by
    change (∏ j, f W j) * B = _
    rw [← Finset.mul_prod_erase Finset.univ (f W) (Finset.mem_univ i), mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro j hj
    simp only [f, sourceRGRawMaskedInput, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hSlot : f V i = ∑' u, f (U u) i := by
    by_cases hi : d.mask i (a i)
    · simp only [f, sourceRGRawMaskedInput, if_pos hi, Function.update_self, V]
    · simp only [f, sourceRGRawMaskedInput, if_neg hi, tsum_zero]
  simp_rw [hFactor]
  rw [hSlot, tsum_mul_right]

/-- The profile sum of a single marked slot commutes with the signed
vacuum contraction under the joint absolute forest sum. The two anchors
of a same-child pair may both be included in the one profile index. -/
theorem sourceRGVacuumContraction_update_tsum_of_jointForestMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    (d : SourceRGVacuumColorDatum r) (K : Fin r → SourceRGRawKernel) (i : Fin r)
    {I : Type*} (U : I → SourceRGRawKernel)
    (hMass : Summable (fun z : BulkVacuumOccurrences d × I =>
      ‖sourceRGVacuumForestRow g d (Function.update K i (U z.2)) z.1‖)) :
    sourceRGVacuumContraction g r d (Function.update K i (fun n a x => ∑' u, U u n a x)) =
      ∑' u, sourceRGVacuumContraction g r d (Function.update K i (U u)) := by
  let row (z : BulkVacuumOccurrences d) (u : I) :=
    sourceRGVacuumForestRow g d (Function.update K i (U u)) z
  let C := jetKernelOneStepDatumNormalization d.family
  have hComm := sourceWick_tsum_comm row hMass
  calc
    _ = C * (∑' z, ∑' u, row z u) := by
      rw [sourceRGVacuumContraction_eq_forest]
      apply congrArg (C * ·)
      exact tsum_congr (vacuumForestRow_update_tsum g d K i U)
    _ = C * (∑' u, ∑' z, row z u) := congrArg (C * ·) hComm
    _ = _ := by
      rw [← tsum_mul_left]
      exact tsum_congr (fun u => (sourceRGVacuumContraction_eq_forest g d (Function.update K i (U u))).symm)

/-- Independently summing two distinct marked children commutes with the
signed field-free contraction when the full forest sum in both anchors
is absolute. -/
theorem sourceRGVacuumContraction_two_updates_tsum_of_jointForestMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    (d : SourceRGVacuumColorDatum r) (K : Fin r → SourceRGRawKernel) (left right : Fin r)
    (hne : left ≠ right) {I J : Type*} (U : I → SourceRGRawKernel) (V : J → SourceRGRawKernel) :
    let put (W Z : SourceRGRawKernel) := Function.update (Function.update K left W) right Z
    let SU : SourceRGRawKernel := fun n a x => ∑' u, U u n a x
    let SV : SourceRGRawKernel := fun n a x => ∑' v, V v n a x
    (Summable (fun z : BulkVacuumOccurrences d × (I × J) =>
      ‖sourceRGVacuumForestRow g d (put (U z.2.1) (V z.2.2)) z.1‖)) →
    sourceRGVacuumContraction g r d (put SU SV) =
      ∑' z : I × J, sourceRGVacuumContraction g r d (put (U z.1) (V z.2)) := by
  intro put SU SV hMass
  let row (z : BulkVacuumOccurrences d) (u : I × J) :=
    sourceRGVacuumForestRow g d (put (U u.1) (V u.2)) z
  have hSwap (W Z : SourceRGRawKernel) :
      put W Z = Function.update (Function.update K right Z) left W :=
    Function.update_comm hne W Z K
  have hOnce (z : BulkVacuumOccurrences d) :
      sourceRGVacuumForestRow g d (put SU SV) z = ∑' u, sourceRGVacuumForestRow g d (put (U u) SV) z := by
    simp only [hSwap _ SV]
    exact vacuumForestRow_update_tsum g d (Function.update K right SV) left U z
  have hTwice (z : BulkVacuumOccurrences d) (u : I) :
      sourceRGVacuumForestRow g d (put (U u) SV) z = ∑' v, row z (u,v) :=
    vacuumForestRow_update_tsum g d (Function.update K left (U u)) right V z
  have hF (z : BulkVacuumOccurrences d) :
      sourceRGVacuumForestRow g d (put SU SV) z = ∑' u : I × J, row z u := by
    simp only [hOnce, hTwice]
    exact ((hMass.prod_factor z).of_norm.tsum_prod).symm
  let C := jetKernelOneStepDatumNormalization d.family
  have hComm := sourceWick_tsum_comm row hMass
  calc
    _ = C * (∑' z, ∑' u, row z u) := by
      rw [sourceRGVacuumContraction_eq_forest]
      apply congrArg (C * ·)
      exact tsum_congr hF
    _ = C * (∑' u, ∑' z, row z u) := congrArg (C * ·) hComm
    _ = _ := by
      rw [← tsum_mul_left]
      exact tsum_congr
        (fun u => (sourceRGVacuumContraction_eq_forest g d (put (U u.1) (V u.2))).symm)

end TiltedIsing.Impl.RG
