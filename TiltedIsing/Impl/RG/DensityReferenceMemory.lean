-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedVolumeLagPath
import TiltedIsing.Impl.Reference.SelectedSignedRows
public import TiltedIsing.Impl.RG.DensityReferenceCalibration

/-! # The signed reference memory in source-birth indices -/

public section

namespace TiltedIsing.Impl.RG

open Filter Finset Metric Packet3 Weak51
open scoped Topology
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Reference.GMT17Printed

/-- The reference coefficient for birth at shell `t`. The initial column
belongs to shell zero. The selected column limits below certify this readout. -/
@[expose] noncomputable def packet8ReferenceMemory (D : AdaptedInfraredCutoffData)
    (g : ℝ) (ω : Fin 2) (j t : ℕ) : ℂ :=
  let w := packet7C3Chirality (referenceLatticeOrientedFlavor D ω)
  limUnder atTop (fun L : ℝ => nativeBirthColumn D g w L j t +
    if t = 0 then nativeInitialColumn D g w L j else 0)

/-- The selected reference has the signed recursion in units and
its actual birth columns have the three-quarter path bound. -/
theorem packet8_referenceMemory_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      let D := packet7C3SelectedChart P
      ∃ r A : ℝ, 0 < r ∧ 0 < A ∧
      ∀ i (ω : Fin 2) (g : ℝ), |g| < r →
        (∀ j, packet7C3Density (D i) g (j+1)
            (packet7C3Chirality (referenceLatticeOrientedFlavor (D i) ω)) =
          nativeCarry (D i) j g * packet7C3Density (D i) g j
            (packet7C3Chirality (referenceLatticeOrientedFlavor (D i) ω)) +
          ∑ t ∈ range (j+1), packet8ReferenceMemory (D i) g ω j t *
            packet7C3Density (D i) g t
              (packet7C3Chirality (referenceLatticeOrientedFlavor (D i) ω))) ∧
        ∀ j t, t ≤ j →
          ‖packet8ReferenceMemory (D i) g ω j t‖ ≤ A * |g| * decay (3 / 4) ^ (j-t) := by
  obtain ⟨S₁, hS₁, hRows⟩ := selectedNativeSignedRows_of_proposition10 support hsupport hPrinted
  obtain ⟨S₂, hS₂, hPaths⟩ := selectedNativeLagPath_le_of_proposition10 support hsupport hPrinted
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, ?_⟩
  intro W b s P hs D
  obtain ⟨r₁, _, hr₁, _, _, k, u, hk, hu, hRec⟩ := hRows P (hs.trans (min_le_left ..))
  obtain ⟨r₂, A, hr₂, hA, hPath⟩ := hPaths P (hs.trans (min_le_right ..))
  refine ⟨min r₁ r₂, A, lt_min hr₁ hr₂, hA, ?_⟩
  intro i ω g hg
  let w := packet7C3Chirality (referenceLatticeOrientedFlavor (D i) ω)
  have hgC (r : ℝ) (hr : min r₁ r₂ ≤ r) : (g : ℂ) ∈ ball 0 r := by
    simpa only [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] using hg.trans_le hr
  have h₁ := hgC r₁ (min_le_left ..)
  have h₂ := hgC r₂ (min_le_right ..)
  refine ⟨fun j => ?_, fun j t ht => ?_⟩
  · have h := hRec i w g h₁ j
    simp only [packet7C3ComplexDensity_real] at h
    change _ = _ at h ⊢
    rw [h]
    congr 1
    have hReflect :
        (∑ t ∈ range (j+1), packet8ReferenceMemory (D i) g ω j t *
          packet7C3Density (D i) g t w) =
        ∑ t ∈ range (j+1), packet8ReferenceMemory (D i) g ω j (j-t) *
          packet7C3Density (D i) g (j-t) w := by
      simpa using (sum_range_reflect (fun t => packet8ReferenceMemory (D i) g ω j t *
        packet7C3Density (D i) g t w) (j+1)).symm
    rw [hReflect]
    apply sum_congr rfl
    intro l hl
    have hlj := Nat.lt_succ_iff.mp (mem_range.mp hl)
    change (k i w j (j-l) g + (if l = j then u i w j g else 0)) *
      packet7C3Density (D i) g (j-l) w =
      packet8ReferenceMemory (D i) g ω j (j-l) * packet7C3Density (D i) g (j-l) w
    have hz : j-l = 0 ↔ l = j := by omega
    have hLimit : Tendsto (fun L => nativeBirthColumn (D i) g w L j (j-l) +
      if j-l = 0 then nativeInitialColumn (D i) g w L j else 0)
      atTop (𝓝 (k i w j (j-l) g + if l = j then u i w j g else 0)) := by
      apply (hk i w g h₁ j (j-l) (Nat.sub_le ..)).add
      simp only [hz]
      split_ifs
      · exact hu i w g h₁ j
      · exact tendsto_const_nhds
    rw [packet8ReferenceMemory, hLimit.limUnder_eq]
  · have h := hPath i w j (j-t) (Nat.sub_le ..) g h₂
    rw [Nat.sub_sub_self ht] at h
    have hz : j-t = j ↔ t = 0 := by omega
    simpa only [packet8ReferenceMemory, w, hz, Complex.norm_real, Real.norm_eq_abs] using h

end TiltedIsing.Impl.RG
