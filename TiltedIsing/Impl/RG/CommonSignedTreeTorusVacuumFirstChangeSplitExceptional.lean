-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitRows
public import TiltedIsing.Impl.RG.TemperatureIndexedFamily
import Mathlib.Tactic

/-! # Size reserve at the first exceptional torus endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical

/-- The size of the physical torus input, with one edge for a free
source input. -/
@[expose] noncomputable def vacuumTorusInputSize
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} : TorusFirstTreesInput T J → ℝ
  | .inl P => rgTorusPatternSize P
  | .inr _ => 1

/-- At a fixed allocation the named first-exceptional rows spend a
size reserve on the original torus tuple. The winding factor is
already available at this stage, before bounding the reserved sum. -/
theorem physicalVacuumTreeSplit_exceptional_allocated_mass_of_sizeReserve
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (word : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1)) {σ : ℝ} (hσ : 0 ≤ σ) :
    let A := PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (k+1) 0
    let I := Σ i : {i : A // VacuumTorusAllocationIncident word owner i.1},
      VacuumFirstExceptionalEndpoint D i.val.1 × PhysicalVacuumCovarianceChange i.val
    let row (i : I) := physicalVacuumTreeSplitRow D β ξ hT G cut S O r word
      (.exceptional i.1.val owner i.1.property i.2.1 i.2.2)
    let g := min D.cstar (18*D.shapeConstant)⁻¹
    let mass (i : I) := Real.exp (σ * ∑ a, vacuumTorusInputSize (i.1.val.1 a)) * ‖row i‖
    (∑' i, ‖row i‖) ≤ Real.exp (-σ*g*(T.scale : ℝ)) * (∑' i, mass i) := by
  intro A I row g mass
  let decay := Real.exp (-σ*g*(T.scale : ℝ))
  have hle (i : I) : ‖row i‖ ≤ decay * mass i := by
    let weight := ∑ a, vacuumTorusInputSize (i.1.val.1 a)
    obtain ⟨P, hP, hsize⟩ := i.2.1.property.1
    have hlarge : g * (T.scale : ℝ) ≤ weight := by
      refine hsize.trans ?_
      have h := Finset.single_le_sum
        (s := (Finset.univ : Finset (Fin (k+1))))
        (f := fun a => vacuumTorusInputSize (i.1.val.1 a))
        (fun a _ => by cases i.1.val.1 a <;> simp [vacuumTorusInputSize])
        (Finset.mem_univ i.2.1.val)
      rw [hP] at h
      exact h
    change ‖row i‖ ≤ decay * (Real.exp (σ * weight) * ‖row i‖)
    rw [← mul_assoc, show decay = Real.exp (-σ*g*(T.scale : ℝ)) from rfl, ← Real.exp_add]
    apply le_mul_of_one_le_left (norm_nonneg _)
    exact Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left hlarge hσ])
  exact (Summable.of_finite.tsum_le_tsum hle Summable.of_finite).trans_eq tsum_mul_left

/-- The exceptional and omitted size penalties dominate the one-shell
rate with a constant fixed on the family before temperature, chart
scale, torus and twist. -/
theorem vacuumTreeSplit_endpointSizeRate_common
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ) {p : ℝ} (hp : 0 < p) :
    ∃ c > (0 : ℝ), ∀ (β : ℝ) (hβ : β ∈ (F.slice β).betaRange)
      (T : RGTorusShape), (1 : ℝ) ≤ (T.scale : ℝ) → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        let D := F.slice β
        let g := min D.cstar (18*D.shapeConstant)⁻¹
        Real.exp (-p*g*(T.scale : ℝ)) ≤ Real.exp (-c*Real.sqrt ((T.scale : ℝ)*s)) := by
  let H := max 1 F.shapeConstant
  let g₀ := min F.cstar (18*H)⁻¹
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  have hg₀ : 0 < g₀ := lt_min F.cstar_pos (inv_pos.mpr (mul_pos (by norm_num) hH))
  refine ⟨p*g₀,mul_pos hp hg₀,?_⟩
  intro β hβ T hN s hs hs₁ D g
  have hshape : D.shapeConstant ≤ H :=
    (F.shapeConstant_bound β hβ).trans (le_max_right _ _)
  have hg : g₀ ≤ g := min_le_min (F.cstar_bound β hβ)
    (inv_le_inv₀ (by positivity : 0 < 18*H) (mul_pos (by norm_num) D.shapeConstant_pos) |>.2
      (mul_le_mul_of_nonneg_left hshape (by norm_num)))
  have hN₀ : (0 : ℝ) ≤ (T.scale : ℝ) := zero_le_one.trans hN
  have hsqrt : Real.sqrt ((T.scale : ℝ)*s) ≤ (T.scale : ℝ) := by
    apply (Real.sqrt_le_iff).2
    refine ⟨hN₀,?_⟩
    calc
      _ ≤ (T.scale : ℝ) * 1 := mul_le_mul_of_nonneg_left hs₁ hN₀
      _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hN hN₀
  apply Real.exp_le_exp.mpr
  have hprod := (mul_le_mul_of_nonneg_left hsqrt (mul_pos hp hg₀).le).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hp.le) hN₀)
  linarith

end TiltedIsing.Impl.RG.Packet3

