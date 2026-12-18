-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityMarkedPath
import TiltedIsing.Impl.Reference.SelectedInitialColumn

/-! # Signed birth columns for the physical density comparison -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Finset Lozenge Metric
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Reference.GMT17Printed
open scoped Topology

/-- The reference memory used in the density recursion is the signed
large-volume limit of the calibrated birth column, including the initial
column at birth scale zero. -/
theorem packet8_referenceMemory_tendsto_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ r > 0, ∀ i (g : ℝ), |g| < r → ∀ ω j t, t ≤ j →
        let D := packet7C3SelectedChart P i
        let w := packet7C3Chirality (referenceLatticeOrientedFlavor D ω)
        Tendsto (fun L : ℝ => nativeBirthColumn D g w L j t +
          if t = 0 then nativeInitialColumn D g w L j else 0)
          atTop (𝓝 (packet8ReferenceMemory D g ω j t)) := by
  obtain ⟨S, hS, hColumns⟩ :=
    selectedNativeColumns_tendsto_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, fun P hP => ?_⟩
  obtain ⟨r, hr, hColumns⟩ := hColumns P hP
  refine ⟨r, hr, fun i g hg ω j t ht => ?_⟩
  dsimp only
  let D := packet7C3SelectedChart P i
  let w := packet7C3Chirality (referenceLatticeOrientedFlavor D ω)
  have hgC : (g : ℂ) ∈ ball (0 : ℂ) r := by simpa [mem_ball_zero_iff] using hg
  obtain ⟨hInitial, hBirth⟩ := hColumns i w g hgC
  obtain ⟨k, hk⟩ := hBirth j t ht
  obtain ⟨u, hu⟩ := hInitial j
  have hLimit : Tendsto (fun L : ℝ => nativeBirthColumn D g w L j t +
      if t = 0 then nativeInitialColumn D g w L j else 0)
      atTop (𝓝 (k + if t = 0 then u else 0)) := by
    apply hk.add
    split_ifs
    · exact hu
    · exact tendsto_const_nhds
  rw [show packet8ReferenceMemory D g ω j t = k + if t = 0 then u else 0 from
    hLimit.limUnder_eq]
  exact hLimit

/-- A signed lattice birth expansion and a comparison of its unit columns
give the marked contraction bound after inserting the physical source
coefficients. The reference comparison has only one nonzero input channel. -/
theorem packet8_markedContraction_le_of_signedBirthColumns
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d B : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (g : ℝ) (r : Fin 3) (ω : Fin 2) (j : ℕ)
    (initial : ℂ) (column : ℕ → (Fin 2 × Fin 2) → ℂ) :
    let K := fun t => sourceRGRawOneSource
      (sourceRGSourceFieldDifference T.native T.shells T.prescription
        T.compensated T.sourceField t) (F := {(0, r)}) (fun _ => 1)
    let Γ := fun t (a : Fin 2 × Fin 2) => sourceRGRawBilinearReadout (K t) a.1 a.2
    let L := sourceRGRawMarkedContraction (sourceRGPairing T.native T.shells j)
      (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).value (K j)
    let a₀ := (ω, ω)
    let ref := fun t a => if a = a₀ then packet8ReferenceMemory T.native g ω j t else 0
    let path := ∑ l ∈ range (j+1), decay (1 / 4) ^ (j-l) * decay (1 / 8) ^ l
    (T.prescription.normalization j)⁻¹ * sourceRGRawBilinearReadout L ω ω =
        initial + ∑ t ∈ range (j+1), ∑ a, column t a * Γ t a →
    ‖initial‖ ≤ B * d * decay (1 / 4) ^ j →
    (∀ t ≤ j, ∀ a, ‖column t a - ref t a‖ ≤ B * d * path * decay (1 / 4) ^ (j-t)) →
    ‖(T.prescription.normalization j)⁻¹ * sourceRGRawBilinearReadout L ω ω -
      ∑ t ∈ range (j+1), packet8ReferenceMemory T.native g ω j t * T.density t r ω‖ ≤
      B * d * decay (1 / 4) ^ j + B * d * path *
        ∑ t ∈ range (j+1), decay (1 / 4) ^ (j-t) * ∑ a, ‖Γ t a‖ := by
  intro K Γ L a₀ ref path hSigned hInitial hColumn
  have hRef (t : ℕ) : (∑ a, ref t a * Γ t a) =
      packet8ReferenceMemory T.native g ω j t * T.density t r ω := by
    rw [Finset.sum_eq_single a₀]
    · simp only [ref, ite_eq_left rfl]
      rfl
    · intro a _ ha
      simp [ref, ha]
    · simp
  simp_rw [hSigned, ← hRef, add_sub_assoc, ← sum_sub_distrib, ← sub_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add hInitial
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  refine (norm_sum_le _ _).trans ?_
  rw [← mul_assoc, mul_sum]
  apply sum_le_sum
  intro a _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hColumn t (Nat.le_of_lt_succ (mem_range.mp ht)) a)
    (norm_nonneg _)

end TiltedIsing.Impl.RG.Weak51
