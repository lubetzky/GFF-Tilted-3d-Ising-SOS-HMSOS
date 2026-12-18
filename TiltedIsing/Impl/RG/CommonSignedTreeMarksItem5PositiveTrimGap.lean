-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimColumn

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimColumn
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceSampling
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialSampler
import Mathlib.Tactic

/-! # Singleton source trim columns across a shell gap -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5SourceTrimAddress

/-- The shell gap pays the source-to-field Taylor moment in the
absolute singleton column. Both exterior permutations keep their
original half and the dimensionless gain is the ratio of scales. -/
theorem bilinearProbe_columnMass_halfScale_le (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
    ∃ C : ℝ, 0 < C ∧
      ∀ (k : ℕ), D.sampler.Valid D.shell k →
      ∀ (s : ℝ), 0 < s → infraredScale D.shell k ≤ s / 2 →
      ∀ (e : CoefficientRgEdge) (l : Fin 2 → Fin 4) (x : Fin 2 → Pt) (i a : Fin 2),
        let t := infraredScale D.shell k
        let u := anchor e
        (∑ π : Equiv.Perm (Fin 2), ∑' y : Pt,
          let o := bilinearSampleOutput u l x i a y
          let p := bilinearProbe D k e (o.1 ∘ π.symm) (o.2 ∘ π.symm) π (.inr (x, i, a, y))
          ENNReal.ofReal (t ^ jetWordOrder (o.1 ∘ π.symm) *
            Real.exp (κ * wickSpatialLength
              (wickSpatialSites t (Fin.append (o.2 ∘ π.symm) (fun _ : Fin 1 => u))))) * ‖p.weight‖ₑ) ≤
        ENNReal.ofReal (C * (t / s) * Real.exp (κ * wickSpatialLength
          (wickSpatialSites s (Fin.append (fun j => x j + u) (fun _ : Fin 1 => u))))) := by
  obtain ⟨cap, hcap, hsamp⟩ := @wickSpatialSample_mass_le D.sampler
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, hsamp⟩ := hsamp κ hκ hκcap
  refine ⟨C, hC, ?_⟩
  intro k hv s hs hgap e l x i a t u
  have ht : 0 ≤ t := (div_pos D.shell.dStar.property (by positivity)).le
  have horder : (JetMultiIndex.unit a).order = 1 := by
    fin_cases a <;> rfl
  let B (y : Pt) := ENNReal.ofReal (t * Real.exp (κ *
      wickSpatialLength (wickSpatialSites t (jetTaylorOutput (sourceBilinearAnchor x) i.succ y)))) *
      ‖@sourceBilinearRow D.sampler D.shell k x i a y‖ₑ
  have hterm (π : Equiv.Perm (Fin 2)) (y : Pt) :
      let o := bilinearSampleOutput u l x i a y
      let p := bilinearProbe D k e (o.1 ∘ π.symm) (o.2 ∘ π.symm) π (.inr (x, i, a, y))
      ENNReal.ofReal (t ^ jetWordOrder (o.1 ∘ π.symm) *
        Real.exp (κ * wickSpatialLength
          (wickSpatialSites t (Fin.append (o.2 ∘ π.symm) (fun _ : Fin 1 => u))))) * ‖p.weight‖ₑ =
        ENNReal.ofReal (1 / 2) * B y := by
    dsimp only
    rw [bilinearProbe_sampleOutput, enorm_mul, enorm_mul]
    have hsign : ‖(Equiv.Perm.sign π : ℂ)‖ₑ = 1 := by
      rw [← ofReal_norm]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    rw [hsign, mul_one, ← ofReal_norm, norm_inv, Complex.norm_ofNat,
      bilinearColumn_permute_sites]
    have hj (β : Fin 2 → JetLeg) : jetWordOrder (β ∘ π.symm) = jetWordOrder β :=
      Equiv.sum_comp π.symm (fun k => (β k).2.order)
    rw [hj]
    simp only [bilinearSampleOutput, jetWordOrder, sourceBilinearUnit_order, pow_one,
      bilinearColumn_joined_eq κ t ht, jetPositionWeight, sourceBilinearSample_anchor,
      ← wickSpatialLength_sites_eq_of_degree_le_four (by decide : 3 ≤ 4) t ht,
      B, one_div]
    ac_rfl
  simp_rw [hterm, ENNReal.tsum_mul_left]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.factorial_two, two_nsmul, ← add_mul]
  have hhalf : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [hhalf, one_mul, bilinearColumn_joined_eq κ s hs.le]
  have hv := hsamp D.shell k hv s hs hgap 2 (by decide) (sourceBilinearAnchor x) i.succ
    (JetMultiIndex.unit a)
  simpa only [B, sourceBilinearRow, sourceBilinearAnchor, Fin.cases_succ, horder, pow_one,
    Nat.factorial_one, Nat.cast_one, mul_one, wickSpatialLength_sites_eq_of_degree_le_four
      (by decide : 3 ≤ 4) s hs.le, jetPositionWeight] using hv

end TiltedIsing.Impl.RG.Packet3.Item5SourceTrimAddress
