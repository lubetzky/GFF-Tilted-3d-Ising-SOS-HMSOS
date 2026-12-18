-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesSourceTaylor
public import TiltedIsing.Impl.RG.TorusFirstTreesOrdinaryChartEnvelope
import Mathlib.Tactic

/-! # Actual Taylor masses and the saturated finite-torus source values -/

public section
open Classical

namespace TiltedIsing.Impl.RG

open Lozenge Dimers

/-- The pattern behind an interaction or free-source label. The input
label itself retains which of the two produced the scalar. -/
@[expose] noncomputable def torusFirstTreesInputPattern {T : RGTorusShape}
    {F : Finset (RGTorusEdgeOrbit T)} : TorusFirstTreesInput T F → RGTorusPattern T
  | .inl P => P
  | .inr e => torusFirstTreesFreeSourcePattern e.val

@[simp] theorem torusFirstTrees_inputPattern_support {T : RGTorusShape}
    {F : Finset (RGTorusEdgeOrbit T)} (p : TorusFirstTreesInput T F) :
    rgTorusPatternSupport (torusFirstTreesInputPattern p) = torusFirstTreesInputSupport p := by
  cases p <;> simp [torusFirstTreesInputPattern, torusFirstTreesInputSupport]

/-- The exact source factor of an interaction or free-source vertex. -/
@[expose] noncomputable def torusFirstTreesInputSourceFactor {T : RGTorusShape}
    {F : Finset (RGTorusEdgeOrbit T)} (A : RGTorusEdgeOrbit T → ℂ) :
    TorusFirstTreesInput T F → ℂ
  | .inl P => rgTorusPatternSourceMultiplier P A
  | .inr e => Complex.exp (A e.val)-1

/-- The source-free scalar before extracting powers of the source. The
free-source branch retains the original quadratic edge coefficient. -/
@[expose] noncomputable def torusFirstTreesInputBaseScalar {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) : TorusFirstTreesInput T F → ℂ
  | .inl P => rgTorusLabelledCoefficient D β ξ hT w y P
  | .inr e => rgBerezinEdgeCoefficient T w y e.val

/-- The allocation factors are nonnegative, even when some Taylor
orders are excluded at free-source inputs. -/
theorem torusFirstTrees_sourceCoefficient_nonneg {T : RGTorusShape}
    {F : Finset (RGTorusEdgeOrbit T)} {r : ℕ} (p : Fin r → TorusFirstTreesInput T F)
    (m : RGTorusEdgeOrbit T →₀ ℕ) : 0 ≤ torusFirstTreesSourceCoefficient p m := by
  unfold torusFirstTreesSourceCoefficient torusFirstTreesSourceAllocationScalar
  exact tsum_nonneg fun a => Finset.prod_nonneg fun s _ =>
    firstSource_expMajorant_nonneg _ zero_le_one (a.val s)

/-- Nonzero regrouped coefficients have all their source locations
inside the original tuple support. -/
theorem torusFirstTrees_regroupedSource_marks_on_input {T : RGTorusShape}
    {F : Finset (RGTorusEdgeOrbit T)} {r : ℕ} (p : Fin r → TorusFirstTreesInput T F)
    (m : RGTorusEdgeOrbit T →₀ ℕ) (hm : torusFirstTreesSourceCoefficient p m ≠ 0)
    (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (hx : x ∈ rgTorusEdgeFamilySupport m.support) :
    ∃ j, x ∈ torusFirstTreesInputSupport (p j) := by
  have hne : Nonempty {a : TorusFirstTreesSourceOccurrence p → ℕ //
      torusFirstTreesSourceAllocationIndex p a = m} := by
    by_contra h
    letI : IsEmpty {a : TorusFirstTreesSourceOccurrence p → ℕ //
      torusFirstTreesSourceAllocationIndex p a = m} := not_nonempty_iff.mp h
    exact hm (by simp [torusFirstTreesSourceCoefficient])
  obtain ⟨a, ha⟩ := hne
  rw [← ha] at hx
  exact torusFirstTrees_sourceAllocation_marks_on_input p a x hx

/-- Saturating every source variable at a nonnegative real radius pays
exactly the total absolute scalar Taylor mass on the tuple. -/
theorem torusFirstTrees_sourceCoefficient_sat_hasSum {T : RGTorusShape}
    {F : Finset (RGTorusEdgeOrbit T)} {r : ℕ} (p : Fin r → TorusFirstTreesInput T F)
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    HasSum (fun m : RGTorusEdgeOrbit T →₀ ℕ =>
      torusFirstTreesSourceCoefficient p m * ρ^(m.sum (fun _ k => k)))
      (∏ i, ‖torusFirstTreesInputSourceFactor (fun _ => (ρ : ℂ)) (p i)‖) := by
  have he : 0 ≤ Real.exp ρ - 1 := sub_nonneg.mpr (Real.one_le_exp hρ)
  have hn : ‖Complex.exp (ρ : ℂ) - 1‖ = Real.exp ρ - 1 := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he]
  have h := torusFirstTrees_sourceCoefficient_hasSum p ρ hρ
  unfold TorusFirstTreesSourceOccurrence at h
  rw [Fintype.prod_sigma] at h
  convert h using 1
  apply Finset.prod_congr rfl
  intro i _
  have hfactor (x : TorusFirstTreesInput T F) :
      ‖torusFirstTreesInputSourceFactor (fun _ => (ρ : ℂ)) x‖ =
        ∏ _ : {e // e ∈ torusFirstTreesInputSourceEdges x},
          if torusFirstTreesPureSource x then Real.exp ρ - 1 else Real.exp ρ := by
    cases x with
    | inl P =>
      simp only [torusFirstTreesPureSource, Bool.false_eq_true, ite_false,
        torusFirstTreesInputSourceFactor, torusFirstTreesInputSourceEdges, Finset.prod_const,
        rgTorusPatternSourceMultiplier, norm_pow,
        Complex.norm_exp, Complex.ofReal_re]
      congr 1
      exact (Fintype.card_coe P.val).symm
    | inr e =>
      simp only [torusFirstTreesPureSource, ite_true, torusFirstTreesInputSourceFactor, hn, Finset.prod_const]
      have hcard : Fintype.card {z // z ∈ torusFirstTreesInputSourceEdges
          (Sum.inr e : TorusFirstTreesInput T F)} = 1 :=
        (Fintype.card_coe {e.val}).trans (Finset.card_singleton _)
      change Real.exp ρ - 1 = (Real.exp ρ - 1) ^ Fintype.card
        {z // z ∈ torusFirstTreesInputSourceEdges (Sum.inr e : TorusFirstTreesInput T F)}
      rw [hcard, pow_one]
  exact hfactor (p i)

end TiltedIsing.Impl.RG
