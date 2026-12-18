-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicDensityStoppedAssembly
public import TiltedIsing.Impl.RG.DensityMarkedPath

/-! # The signed physical defect on the stopped run -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Finset Lozenge
open TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Reference.GMT17Printed

/-- Combine the stopped carry estimate with the signed physical source
rows. The row and growth constants are uniform in the stopped family and
in the edge and flavour indices. -/
theorem packet8_atomicDensityDefect_of_stoppedCarry_and_markedPath
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    {A B M : ℝ} (hA : 0 < A) (hM : 0 ≤ M)
    (hCarry : Packet8AtomicEventuallyOn P (fun {β x y} {_ hx} T J =>
      let g := J.inverse T.trajectory.quarticLimit
      let d := P.nativeScale β ⟨(x, y), hx⟩
      ∀ j, ‖(T.trajectory.prescription.normalization j)⁻¹ - nativeCarry T.trajectory.native j g‖ ≤
        A * d * decay (1 / 8)^j))
    (hRows : Packet8AtomicEventuallyOn P (fun {β x y} {_ hx} A J =>
      let T := A.trajectory
      let d := P.nativeScale β ⟨(x, y), hx⟩
      let g := J.inverse T.quarticLimit
      ∀ r : Fin 3,
        let src j := sourceRGRawOneSource
          (sourceRGSourceFieldDifference T.native T.shells T.prescription
            T.compensated T.sourceField j) (F := {(0, r)}) (fun _ => 1)
        let G t := ∑ a : Fin 2 × Fin 2, ‖sourceRGRawBilinearReadout (src t) a.1 a.2‖
        CoefficientRgPhysicalSourceReadoutInputs T.native T.shells T.prescription
          T.compensated T.sourceField (F := {(0, r)}) (fun _ => 1) ∧
        (∀ t, G t ≤ M * ((2 : ℝ) ^ (1 / 16 : ℝ)) ^ t) ∧
        (∀ j ω,
          let mark := sourceRGRawMarkedContraction (sourceRGPairing T.native T.shells j)
            (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).value (src j)
          ‖(T.prescription.normalization j)⁻¹ * sourceRGRawBilinearReadout mark ω ω -
            ∑ t ∈ range (j+1), packet8ReferenceMemory T.native g ω j t * T.density t r ω‖ ≤
            B * d * decay (1 / 4)^j +
              B * d * (∑ l ∈ range (j+1), decay (1 / 4)^(j-l) * decay (1 / 8)^l) *
                ∑ t ∈ range (j+1), decay (1 / 4)^(j-t) * G t))) :
    ∃ K : ℝ, Packet8AtomicEventuallyOn P (fun {β x y} {_ hx} A J =>
      let T := A.trajectory
      let g := J.inverse T.quarticLimit
      let d := P.nativeScale β ⟨(x, y), hx⟩
      ∀ a ω j, ‖packet8DensityDefect T g a ω j‖ ≤ K * d * decay (1 / 16)^j) := by
  let C := max A B
  have hC : 0 ≤ C := hA.le.trans (le_max_left ..)
  let E := C + C / (1 - decay (1 / 4) / decay (1 / 8))
  refine ⟨E + E * M / (1 - decay (1 / 4)), ?_⟩
  filter_upwards [hCarry, hRows] with β₀ hCarry hRows
  intro hbase β hβ hb x y hx T g d r ω
  have hCarry := hCarry hbase β hβ hb x y hx
  obtain ⟨hRead, hGrowth, hMark⟩ := hRows hbase β hβ hb x y hx r
  have hd : 0 ≤ d := by
    have h := (norm_nonneg _).trans (hCarry 0)
    rw [pow_zero, mul_one] at h
    exact nonneg_of_mul_nonneg_right h hA
  refine packet8_densityDefect_le_of_markedContractionPath T g r ω hRead hC hM hd hGrowth
    (fun j => (hCarry j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) hd) (pow_nonneg (decay_pos _).le _))) ?_
  intro j
  have hB : B * d ≤ C * d := mul_le_mul_of_nonneg_right (le_max_right ..) hd
  exact (hMark j ω).trans (add_le_add
    (mul_le_mul_of_nonneg_right hB (pow_nonneg (decay_pos _).le _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB
      (sum_nonneg fun _ _ => by positivity [(decay_pos (1 / 4)).le, (decay_pos (1 / 8)).le]))
      (sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (decay_pos _).le _)
        (sum_nonneg fun _ _ => norm_nonneg _))))

end TiltedIsing.Impl.RG.Weak51
