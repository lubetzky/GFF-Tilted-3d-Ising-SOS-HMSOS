-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesThinSpatialBound
public import TiltedIsing.Impl.RG.TemperatureIndexedFamily
import Mathlib.Tactic

/-! # Summing the negative fat-node margin on the torus

See the proof of Theorem 5.15 [`thm:torus-first-step`]. The size lower bound and the rooted count for the
nonzero fat part give the rate in the minimum fat size. The torus
entropy correction is paid from the reserved margin.
-/

@[expose] public section

open Classical Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG
open Lozenge

/-- Sum a per-pattern fat envelope with a negative size exponent, using
only the admissible family's fat root count and its minimum fat size. -/
theorem torusFirstTrees_fatRootedSum_expBound_indexed_of_sizeEnvelope
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (κ v : ℝ) (hκ : 0 < κ) (hv : 0 ≤ v) (hgap : 2 * v < κ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ hβ : β ∈ D.betaRange,
        ∃ N₀ : ℕ, ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
          ∀ (activity : RGTorusPattern T → ℝ≥0∞),
          (∀ P, C.torusFatPart T hT P = 0 → activity P = 0) →
          (∀ P, activity P ≤
            ENNReal.ofReal (Real.exp (-κ * rgTorusPatternSize P))) →
          ∀ root : QuotientHexVertex (rgPeriodLattice T.basis),
          (∑' P, if root ∈ rgTorusPatternSupport P then
            activity P * TiltedIsing.Impl.rootedTreeExpWeight
              (ENNReal.ofReal v) (rgTorusPatternSupport P) else 0) ≤
            ENNReal.ofReal (K * Real.exp (-(κ - 2 * v) / 4 * D.fatSize β)) := by
  let margin := (κ - 2 * v) / 4
  have hmargin : 0 < margin := by dsimp [margin]; linarith
  let q := Real.exp (-margin)
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hmargin)
  refine ⟨(1 - q)⁻¹, inv_pos.mpr (sub_pos.mpr hq₁), ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (F.shapeConstant / margin)
  filter_upwards [(tendsto_order.1 F.epsilon_tendsto_zero).2 margin hmargin] with β hε
  intro D hβ
  refine ⟨N, ?_⟩
  intro ξ hξ C T hT hTlarge activity hzero hactivity root
  have hs : D.shapeConstant / margin < (T.scale : ℝ) :=
    ((div_le_div_of_nonneg_right (F.shapeConstant_bound β hβ) hmargin.le).trans_lt hN).trans_le
      (by exact_mod_cast hTlarge)
  have hscale : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hentropy : D.epsilon β + D.shapeConstant / (T.scale : ℝ) ≤ 2 * margin := by
    have h := (div_lt_iff₀ hmargin).mp hs
    have h' := (div_lt_iff₀ hscale).mpr (by simpa [mul_comm] using h :
      D.shapeConstant < margin * (T.scale : ℝ))
    linarith
  let weight (P : RGTorusPattern T) := activity P *
    TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (rgTorusPatternSupport P)
  let R (m : ℕ) := rgTorusRootedPatterns T root m (fun P => C.torusFatPart T hT P ≠ 0)
  let E := fun m : ℕ => ENNReal.ofReal (Real.exp (-margin * D.fatSize β) * q ^ m)
  rw [← ENNReal.tsum_fiberwise _ (rgTorusPatternSize (T := T))]
  calc
    _ ≤ ∑' m : ℕ, E m := by
      apply ENNReal.tsum_le_tsum
      intro m
      let Fiber := (rgTorusPatternSize (T := T)) ⁻¹' ({m} : Set ℕ)
      let Good : Set Fiber := {P | root ∈ rgTorusPatternSupport P.val ∧
        C.torusFatPart T hT P.val ≠ 0}
      let e : Good ≃ R m :=
        { toFun := fun P => ⟨P.val.val, P.val.property, P.property.2, P.property.1⟩
          invFun := fun P => ⟨⟨P.val, P.property.1⟩, P.property.2.2, P.property.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hsum : (∑' P : Fiber, if root ∈ rgTorusPatternSupport P.val then
          weight P.val else 0) = ∑' P : R m, weight P.val := by
        calc
          _ = ∑' P : Good, weight P.val.val := by
            rw [tsum_subtype Good (fun P : Fiber => weight P.val)]
            apply tsum_congr
            intro P
            by_cases ht : root ∈ rgTorusPatternSupport P.val <;>
              by_cases hP : C.torusFatPart T hT P.val = 0 <;>
              simp [Good, ht, hP, weight, hzero]
          _ = _ := e.tsum_eq (fun P => weight P.val)
      change (∑' P : Fiber, if root ∈ rgTorusPatternSupport P.val then
        weight P.val else 0) ≤ E m
      rw [hsum]
      by_cases hm : D.fatSize β ≤ (m : ℝ)
      · let : Fintype (R m) := Fintype.ofFinite _
        have hsubset : R m ⊆ rgTorusRootedPatterns T root m (fun P => D.torusFat β ξ T hT P) :=
          fun P hP => ⟨hP.1, C.torus_fat_support T hT P hP.2.1, hP.2.2⟩
        have hcount := Set.ncard_le_ncard hsubset (Set.toFinite _)
        have hcast : ((R m).ncard : ℝ) ≤
            ((rgTorusRootedPatterns T root m (fun P => D.torusFat β ξ T hT P)).ncard : ℝ) :=
          by exact_mod_cast hcount
        have hcard := hcast.trans (D.torus_fat_root_count β hβ ξ hξ T hT root m)
        calc
          _ ≤ ∑' _ : R m, ENNReal.ofReal (Real.exp ((-κ + 2 * v) * m)) := by
            apply ENNReal.tsum_le_tsum
            intro P
            unfold weight
            rw [firstTreeExpWeight_ofReal v hv, rgTorusPatternSupport_card, P.property.1]
            apply (mul_le_mul_of_nonneg_right (hactivity P.val) bot_le).trans_eq
            rw [P.property.1, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 2
            push_cast
            ring
          _ = ((R m).ncard : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((-κ + 2 * v) * m)) := by
            simp [tsum_fintype, nsmul_eq_mul, Set.fintypeCard_eq_ncard]
          _ ≤ E m := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            apply ENNReal.ofReal_le_ofReal
            apply (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le).trans
            dsimp only [E, q]
            rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hn : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
            dsimp [margin] at hentropy ⊢
            nlinarith [mul_le_mul_of_nonneg_right hentropy hn, mul_le_mul_of_nonneg_left hm hmargin.le]
      · have : IsEmpty (R m) := ⟨fun P => hm (P.property.1 ▸
          C.torus_fat_size T hT P.val P.property.2.1)⟩
        simp
    _ = ENNReal.ofReal ((1 - q)⁻¹ * Real.exp (-margin * D.fatSize β)) := by
      have hqabs : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq] using hq₁
      have hseries : Summable (fun m : ℕ => Real.exp (-margin * D.fatSize β) * q ^ m) :=
        (summable_geometric_of_norm_lt_one hqabs).mul_left _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hseries,
        tsum_mul_left, tsum_geometric_of_lt_one hq.le hq₁, mul_comm]
    _ = _ := by
      have hsign : -margin = -(κ - 2 * v) / 4 := by dsimp [margin]; ring
      rw [hsign]

/-- The same bound for a constant admissible family. -/
theorem torusFirstTrees_fatRootedSum_expBound_of_sizeEnvelope
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (κ v : ℝ) (hκ : 0 < κ) (hv : 0 ≤ v) (hgap : 2 * v < κ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange,
        ∃ N₀ : ℕ, ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
          ∀ (activity : RGTorusPattern T → ℝ≥0∞),
          (∀ P, C.torusFatPart T hT P = 0 → activity P = 0) →
          (∀ P, activity P ≤
            ENNReal.ofReal (Real.exp (-κ * rgTorusPatternSize P))) →
          ∀ root : QuotientHexVertex (rgPeriodLattice T.basis),
          (∑' P, if root ∈ rgTorusPatternSupport P then
            activity P * TiltedIsing.Impl.rootedTreeExpWeight
              (ENNReal.ofReal v) (rgTorusPatternSupport P) else 0) ≤
            ENNReal.ofReal (K * Real.exp (-(κ - 2 * v) / 4 * D.fatSize β)) :=
  torusFirstTrees_fatRootedSum_expBound_indexed_of_sizeEnvelope
    (TemperatureIndexedFamily.constant D) κ v hκ hv hgap

end TiltedIsing.Impl.RG
