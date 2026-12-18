-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelInitialTaylorRow
public import TiltedIsing.Impl.RG.JetKernelQuarticTaylorMass
import Mathlib.Tactic

/-! # Same-scale quartic Taylor mass

The six telescope branches retain the source squared diameter moment.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The quartic row retains the initial diameter moment. -/
theorem jetQuarticTaylorRow_initial_mass_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ κ : ℝ, 0 ≤ κ → κ ≤ c →
      ∀ (D : InfraredShellData) (h : ℕ),
        JetSamplingKernel.Valid D h →
        ∀ (z : RGAnchoredPositionTuple 3) (j : Fin 3) (e : Fin 2),
        (∑' x : RGAnchoredPositionTuple 3,
          ENNReal.ofReal (infraredScale D h *
            jetPositionWeight κ (infraredScale D h) x.val) *
          ‖(if jetQuarticTelescopeSupport j x.val z then
            jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
              jetTaylorSampling D h 1 (z.val j.succ) (x.val j.succ)
            else 0 : ℂ)‖ₑ) ≤
          ENNReal.ofReal (C * ((1 + infraredScale D h * jetPositionDiameter z.val) ^ 2 * jetPositionWeight κ (infraredScale D h) z.val)) := by
  obtain ⟨C, c, hC, hc, hb⟩ := jetTaylorSampling_initial_moment_mass_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro κ hκ hκc
  intro D h hd z j e
  have ht : 0 ≤ infraredScale D h :=
    (div_pos D.dStar.property (by positivity : (0 : ℝ) < 2 ^ h)).le
  have he : (JetMultiIndex.unit e).order = 1 := by
    fin_cases e <;> norm_num [JetMultiIndex.order, JetMultiIndex.unit]
  have hh := hb D h hd κ hκ hκc 3 z j.succ (JetMultiIndex.unit e)
  rw [he, pow_one] at hh
  calc
    _ = ∑' x : RGAnchoredPositionTuple 3,
        if jetQuarticTelescopeSupport j x.val z then
          ENNReal.ofReal (infraredScale D h *
            jetPositionWeight κ (infraredScale D h) x.val) *
          ‖jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
            jetTaylorSampling D h 1 (z.val j.succ) (x.val j.succ)‖ₑ else 0 := by
      apply tsum_congr
      intro x
      split_ifs <;> simp
    _ ≤ _ := by
      rw [jetQuarticTelescope_tsum]
      convert hh using 1
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro y
      simp only [jetQuarticTaylorOutput, jetTaylorOutput, if_pos rfl, enorm_mul,
        ENNReal.ofReal_mul ht, ofReal_norm]
      ac_rfl

theorem jetQuarticTaylorTerm_initial_mass_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ κ : ℝ, 0 ≤ κ → κ ≤ c →
      ∀ (D : InfraredShellData) (h : ℕ),
        JetSamplingKernel.Valid D h →
        ∀ (A : RGAnchoredPositionTuple 3 → ℂ) (j : Fin 3) (e : Fin 2),
        (∑' x : RGAnchoredPositionTuple 3,
          ENNReal.ofReal (infraredScale D h *
            jetPositionWeight κ (infraredScale D h) x.val) *
            ‖jetQuarticTaylorTerm A D h j e x‖ₑ) ≤
          ENNReal.ofReal C * ∑' z : RGAnchoredPositionTuple 3,
            ENNReal.ofReal (((1 + infraredScale D h * jetPositionDiameter z.val) ^ 2 * jetPositionWeight κ (infraredScale D h) z.val)) * ‖A z‖ₑ := by
  obtain ⟨C, c, hC, hc, hb⟩ := jetQuarticTaylorRow_initial_mass_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro κ hκ hκc
  intro D h hd A j e
  let B := fun z x : RGAnchoredPositionTuple 3 =>
    if jetQuarticTelescopeSupport j x.val z then
      jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
        jetTaylorSampling D h 1 (z.val j.succ) (x.val j.succ)
    else 0
  have hrow (z : RGAnchoredPositionTuple 3) :
      (∑' x : RGAnchoredPositionTuple 3,
        ENNReal.ofReal (infraredScale D h *
          jetPositionWeight κ (infraredScale D h) x.val) * ‖B z x‖ₑ) ≤
        ENNReal.ofReal C *
          ENNReal.ofReal (((1 + infraredScale D h * jetPositionDiameter z.val) ^ 2 * jetPositionWeight κ (infraredScale D h) z.val)) := by
    rw [← ENNReal.ofReal_mul hC.le]
    exact hb κ hκ hκc D h hd z j e
  have hh := jetWeightedSeriesRow_bound A B
    (fun z => ENNReal.ofReal (((1 + infraredScale D h * jetPositionDiameter z.val) ^ 2 * jetPositionWeight κ (infraredScale D h) z.val)))
    (fun x => ENNReal.ofReal (infraredScale D h *
      jetPositionWeight κ (infraredScale D h) x.val))
    (ENNReal.ofReal C) hrow
  convert hh using 1
  congr 1
  funext x
  congr 1
  congr 1
  unfold jetQuarticTaylorTerm
  apply tsum_congr
  intro z
  dsimp only [B]
  split_ifs <;> ring

end TiltedIsing.Impl.RG
