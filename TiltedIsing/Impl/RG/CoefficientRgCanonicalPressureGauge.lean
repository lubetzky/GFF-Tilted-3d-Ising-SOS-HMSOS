-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsTuning
import Mathlib.Tactic

/-! # The canonical torus partition in the source's logarithmic gauge -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped Classical

/-- The number of edges in a quotient perfect matching is the number of
coordinate sites. The black endpoint gives the bijection even when
distinct edge labels have the same white endpoint (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem rgTorusPerfectMatching_card_eq_sites {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) :
    M.1.card = Nat.card (HexCoord ⧸ rgPeriodLattice T.basis) := by
  let Γ := rgPeriodLattice T.basis
  let black (q : HexCoord ⧸ Γ) : QuotientHexVertex Γ := (q, true)
  let site (e : RGTorusEdgeOrbit T) : HexCoord ⧸ Γ := e.1.1.1
  letI : Finite (QuotientHexVertex Γ) := T.quotient_finite
  letI : Finite (HexCoord ⧸ Γ) := Finite.of_injective black (fun _ _ h => congrArg Prod.fst h)
  letI : Fintype (HexCoord ⧸ Γ) := Fintype.ofFinite _
  have he (e : RGTorusEdgeOrbit T) : black (site e) = e.1.1 :=
    Prod.ext rfl e.1.property.symm
  have hinj : Set.InjOn site (M.1 : Set (RGTorusEdgeOrbit T)) := by
    intro e hem f hfm h
    by_contra hne
    have hd := Finset.disjoint_left.mp (M.property.1 e hem f hfm hne)
    refine hd (a := black (site e)) ?_ ?_
    · rw [he e]
      simp [rgTorusEdgeOrbitSupport]
    · rw [h, he f]
      simp [rgTorusEdgeOrbitSupport]
  have hall : M.1.image site = Finset.univ := by
    ext q
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨e, hem, hq⟩ := Finset.mem_biUnion.mp (M.property.2 (black q))
    have hc : black q ≠ rgTorusEdgeWhiteEndpoint e := by
      intro heq
      have hind := congrArg Prod.snd heq
      simp [black, rgTorusEdgeWhiteEndpoint, quotientNeighbor, e.1.property] at hind
    have hblack : black q = e.1.1 := by
      simpa [rgTorusEdgeOrbitSupport, hc] using hq
    exact Finset.mem_image.mpr ⟨e, hem, (congrArg Prod.fst hblack).symm⟩
  rw [← Finset.card_image_of_injOn hinj, hall, Finset.card_univ, Nat.card_eq_fintype_card]

private theorem canonicalEdgeWeight_pos (w : LiquidHoneycombWeights) (i : Fin 3) :
    0 < coefficientRgLiquidEdgeWeight w i := by
  unfold coefficientRgLiquidEdgeWeight
  split_ifs <;> first | exact w.c_pos | exact w.b_pos | exact w.a_pos

noncomputable local instance canonicalMatchingFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

/-- The pressure carrier's gauged logarithm is exactly the logarithm of
the finite canonical partition with each edge weight divided by (a).
The RG completion coefficients are left inside the same matching
sum (Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem coefficientRgCanonicalLogPartitionAGauge_eq_log_sum
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (hne : Nonempty (RGTorusPerfectEdgeMatching T)) :
    coefficientRgCanonicalLogPartitionAGauge F hβ hξ T hT w =
      Real.log (∑ M : RGTorusPerfectEdgeMatching T,
        rgTorusPatternCompletion (F.torusCoefficient β ξ T hT) M.1 *
          ∏ e ∈ M.1, coefficientRgLiquidEdgeWeight w e.2 / w.a) := by
  let N := Nat.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let W (M : RGTorusPerfectEdgeMatching T) :=
    rgTorusPatternCompletion (F.torusCoefficient β ξ T hT) M.1 *
      ∏ e ∈ M.1, coefficientRgLiquidEdgeWeight w e.2
  have hW (M : RGTorusPerfectEdgeMatching T) : 0 < W M :=
    mul_pos (F.torusWeight_positive β hβ ξ hξ T hT M)
      (Finset.prod_pos fun e _ => canonicalEdgeWeight_pos w e.2)
  have hactual (M : RGTorusPerfectEdgeMatching T) :
      (coefficientRgCanonicalWeight F hβ hξ T hT w M).toReal = W M := by
    rw [coefficientRgCanonicalWeight, ENNReal.toReal_mul, ENNReal.toReal_prod,
      ENNReal.toReal_ofReal (F.torusWeight_positive β hβ ξ hξ T hT M).le]
    unfold W
    congr 1
    exact Finset.prod_congr rfl fun e _ => ENNReal.toReal_ofReal (canonicalEdgeWeight_pos w e.2).le
  have hZ : coefficientRgCanonicalPartitionSum F hβ hξ T hT w = ∑ M, W M := by
    unfold coefficientRgCanonicalPartitionSum
    exact Finset.sum_congr rfl fun M _ => hactual M
  have hsum :
      (∑ M : RGTorusPerfectEdgeMatching T,
        rgTorusPatternCompletion (F.torusCoefficient β ξ T hT) M.1 *
          ∏ e ∈ M.1, coefficientRgLiquidEdgeWeight w e.2 / w.a) =
        (∑ M, W M) / w.a ^ N := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro M _
    rw [Finset.prod_div_distrib, Finset.prod_const, rgTorusPerfectMatching_card_eq_sites,
      mul_div_assoc]
  have hZpos : 0 < ∑ M, W M :=
    Finset.sum_pos (fun M _ => hW M) ⟨hne.some, Finset.mem_univ _⟩
  rw [coefficientRgCanonicalLogPartitionAGauge, hZ, hsum,
    Real.log_div hZpos.ne' (pow_ne_zero _ w.a_pos.ne'), Real.log_pow]
  rfl

/-! ## Statement

The same exact completion and matching family enter the two gauges.
Each black site contributes one edge. Dividing all edge weights by the
constant-type weight divides the positive finite partition by its power
at the site count. Taking its logarithm gives the volume term used in
the pressure carrier.
-/

end TiltedIsing.Impl.RG
