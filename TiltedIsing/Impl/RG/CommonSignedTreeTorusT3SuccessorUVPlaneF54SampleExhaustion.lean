-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneF54HistoryMass
import Mathlib.Tactic

/-! # Absolute exhaustion of the individual plane samples -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter
open scoped ENNReal Topology

local notation "Pt" => ℤ × ℤ

/-- All tests at one original history: a local term and individual
multi-index and spatial sample addresses. -/
abbrev PlaneF54SampleAddress := Unit ⊕ (JetMultiIndex × Pt)

/-- Weight the amplitude at its actual output separation, including
the sampled separation for a nonlocal term. -/
@[expose] noncomputable def uvPlaneF54WeightedRow
    (A : AdaptedInfraredCutoffData) (k : ℕ) (κ : ℝ) {R : ℝ} {α : Fin 2 → Fin 4}
    (φ : (i : Fin 2) → JetLowFunction R (α i)) (r : ℂ) (z : Pt) (amp : ℂ) :
    PlaneF54SampleAddress → ℂ
  | .inl _ => (jetPositionWeight κ (infraredScale A.shell k) ![0,z] : ℂ) *
      (amp * uvPlaneF54Local φ r z)
  | .inr (m, y) => (jetPositionWeight κ (infraredScale A.shell k) ![0,y] : ℂ) *
      (amp * uvPlaneF54Sample A k φ r z m y)

/-- The complete absolute mass is the sum of norms on the original
history and sample addresses, with one local contribution per history. -/
theorem uvPlaneF54WeightedRow_tsum_enorm
    {H : Type*} (A : AdaptedInfraredCutoffData) (k : ℕ) (κ : ℝ)
    {R : ℝ} {α : Fin 2 → Fin 4} (φ : (i : Fin 2) → JetLowFunction R (α i))
    (r : ℂ) (sep : H → Pt) (amp : H → ℂ) :
    (∑' h : H × PlaneF54SampleAddress,
      ‖uvPlaneF54WeightedRow A k κ φ r (sep h.1) (amp h.1) h.2‖ₑ) =
      ∑' h : H, uvPlaneF54TestMass A k κ φ r (sep h) (amp h) (fun _ _ => true) := by
  rw [ENNReal.tsum_prod']
  apply tsum_congr
  intro h
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable, ENNReal.tsum_prod']
  simp only [tsum_fintype (L := SummationFilter.unconditional Unit), Fintype.sum_unique,
    tsum_fintype (L := SummationFilter.unconditional JetMultiIndex), uvPlaneF54WeightedRow,
    uvPlaneF54TestMass, ite_true, enorm_mul]
  have w (z : Pt) : ‖(jetPositionWeight κ (infraredScale A.shell k) ![0,z] : ℂ)‖ₑ =
      ENNReal.ofReal (jetPositionWeight κ (infraredScale A.shell k) ![0,z]) := by
    have hz : 0 ≤ jetPositionWeight κ (infraredScale A.shell k) ![0,z] := Real.exp_nonneg _
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz]
  simp only [w]

/-- A finite full history budget gives absolute summability on
every original history and sample address and vanishing tails on
arbitrary increasing finite sets of those addresses. -/
theorem uvPlaneF54WeightedRow_summable_and_omission_tendsto_of_fullMass
    {H : Type*} (A : AdaptedInfraredCutoffData) (k : ℕ) (κ : ℝ)
    {R : ℝ} {α : Fin 2 → Fin 4} (φ : (i : Fin 2) → JetLowFunction R (α i))
    (r : ℂ) (sep : H → Pt) (amp : H → ℂ)
    (hMass : (∑' h : H, uvPlaneF54TestMass A k κ φ r (sep h) (amp h) (fun _ _ => true)) ≠ ⊤) :
    let row (h : H × PlaneF54SampleAddress) :=
      uvPlaneF54WeightedRow A k κ φ r (sep h.1) (amp h.1) h.2
    Summable (fun h => ‖row h‖) ∧
      Tendsto (fun F : Finset (H × PlaneF54SampleAddress) => ∑' j : {j // j ∉ F}, ‖row j.val‖ₑ)
        atTop (𝓝 0) := by
  intro row
  have hfinite : (∑' h, ‖row h‖ₑ) ≠ ⊤ := by
    change (∑' h : H × PlaneF54SampleAddress,
      ‖uvPlaneF54WeightedRow A k κ φ r (sep h.1) (amp h.1) h.2‖ₑ) ≠ ⊤
    rw [uvPlaneF54WeightedRow_tsum_enorm A k κ φ r sep amp]
    exact hMass
  refine ⟨?_, ENNReal.tendsto_tsum_compl_atTop_zero (f := fun h => ‖row h‖ₑ) hfinite⟩
  exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hfinite

end TiltedIsing.Impl.RG.Packet3
