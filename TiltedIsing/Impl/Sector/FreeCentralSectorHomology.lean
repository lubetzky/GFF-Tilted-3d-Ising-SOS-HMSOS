-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorInputs
import TiltedIsing.Impl.RG.TorusFatTransformationLocality
import TiltedIsing.External.Defs.TorusMatchingPerm
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-! # Homology and count fibers of the free torus law -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
open scoped BigOperators Classical

noncomputable section

private abbrev CellQuotient (T : RGTorusShape) := HexCoord ⧸ rgPeriodLattice T.basis

/-- Each quotient cell has one labelled matching edge incident to its black
triangle, and each matching edge arises exactly once this way. -/
def freeSectorEdgeEquiv {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T) :
    RGTorusBlackVertex T ≃ ↥(M.1) where
  toFun v := ⟨rgTorusPerfectMatchingIncidentEdge M v.1,
    (rgTorusPerfectMatchingIncidentEdge_mem M v.1).1⟩
  invFun e := e.1.1
  left_inv := by
    intro v
    apply Subtype.ext
    let e := rgTorusPerfectMatchingIncidentEdge M v.1
    have hv := (rgTorusPerfectMatchingIncidentEdge_mem M v.1).2
    change v.1 ∈ rgTorusEdgeOrbitSupport e at hv
    rcases (Finset.mem_insert.mp hv) with h | h
    · exact h.symm
    · have hw : (rgTorusEdgeWhiteEndpoint e).2 = false := by
        simp [rgTorusEdgeWhiteEndpoint, quotientNeighbor, e.1.2]
      have hc := congrArg Prod.snd (Finset.mem_singleton.mp h)
      rw [hw, v.2] at hc
      cases hc
  right_inv := by
    intro e
    apply Subtype.ext
    exact rgTorusPerfectMatching_incident_edge_unique M
      (rgTorusPerfectMatchingIncidentEdge_mem M e.1.1.1).1 e.2
      (rgTorusPerfectMatchingIncidentEdge_mem M e.1.1.1).2
      (Finset.mem_insert_self _ _)

private def blackVertexEquiv (T : RGTorusShape) :
    CellQuotient T ≃ RGTorusBlackVertex T where
  toFun q := ⟨(q, true), rfl⟩
  invFun q := q.1.1
  left_inv _ := rfl
  right_inv q := Subtype.ext (Prod.ext rfl q.2.symm)

/-- The three count fibers partition the matching, whose edges are in
bijection with quotient black vertices (Lemma 5.41 [`lem:free-central-sector`]). -/
theorem freeSectorCounts_sum {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T) :
    (∑ i, rgTorusPerfectMatchingOrientationCounts M i : ℕ) =
      Fintype.card (RGTorusBlackVertex T) := by
  have hpart : M.1.card = ∑ i : Fin 3, rgTorusPerfectMatchingOrientationCounts M i :=
    Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ) fun e _ =>
      Finset.mem_univ e.2
  exact hpart.symm.trans ((Fintype.card_coe M.1).symm.trans
    (Fintype.card_congr (freeSectorEdgeEquiv M)).symm)

/-- The count displacement is the sum of the labelled black-to-white edge offsets. -/
theorem freeSectorDisplacement_eq_sum {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T) :
    freeSectorDisplacement (rgTorusPerfectMatchingOrientationCounts M) =
      ∑ e ∈ M.1, honeycombOffset e.2 := by
  classical
  calc
    _ = ∑ i : Fin 3, (rgTorusPerfectMatchingOrientationCounts M i : ℤ) • honeycombOffset i := by
      rw [Fin.sum_univ_three]
      apply Prod.ext
      · simp [freeSectorDisplacement, honeycombOffset, HexCoord]
      · simp [freeSectorDisplacement, honeycombOffset, HexCoord]
    _ = ∑ i : Fin 3, ∑ e ∈ M.1.filter (fun e => e.2 = i), honeycombOffset e.2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [rgTorusPerfectMatchingOrientationCounts, natCast_zsmul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun e he =>
        congrArg honeycombOffset (Finset.mem_filter.mp he).2.symm
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun e _ => Finset.mem_univ e.2) _

/-- The lifted black-to-white displacements sum to a period. In the quotient,
the sum vanishes because the white coordinates are a permutation of the black
coordinates (the proof of Lemma 5.41 [`lem:free-central-sector`]). -/
theorem freeSectorDisplacement_mem_periodLattice {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) :
    freeSectorDisplacement (rgTorusPerfectMatchingOrientationCounts M) ∈
      rgPeriodLattice T.basis := by
  classical
  let L := rgPeriodLattice T.basis
  let qmap : HexCoord →+ CellQuotient T := QuotientAddGroup.mk' L
  let : Fintype (CellQuotient T) := Fintype.ofEquiv _ (blackVertexEquiv T).symm
  let P : Equiv.Perm (CellQuotient T) := torusMatchingPerm (rgTorusPerfectMatchingToHoneycomb M)
  let i (q : CellQuotient T) := rgTorusPerfectMatchingOrientationAt M (q, true)
  have hP (q : CellQuotient T) : P q = q + qmap (honeycombOffset (i q)) := by
    change (quotientNeighbor L (q, true) (i q)).1 = _
    simp [quotientNeighbor, qmap]
  have hperm : (∑ q, (q : CellQuotient T)) + ∑ q, qmap (honeycombOffset (i q)) = ∑ q, q := by
    rw [← Finset.sum_add_distrib]
    simpa only [hP] using Equiv.sum_comp P (fun q => q)
  have hz : ∑ q, qmap (honeycombOffset (i q)) = 0 := by
    exact add_left_cancel (hperm.trans (add_zero _).symm)
  have hsum : (∑ q, qmap (honeycombOffset (i q))) =
      ∑ e ∈ M.1, qmap (honeycombOffset e.2) := by
    let E := (blackVertexEquiv T).trans (freeSectorEdgeEquiv M)
    let term (e : ↥(M.1)) := qmap (honeycombOffset e.1.2)
    calc
      _ = ∑ q, term (E q) := rfl
      _ = ∑ e, term e := E.sum_comp term
      _ = _ := Finset.sum_coe_sort M.1 (fun e => qmap (honeycombOffset e.2))
  have hq : qmap (freeSectorDisplacement (rgTorusPerfectMatchingOrientationCounts M)) = 0 := by
    rw [freeSectorDisplacement_eq_sum, map_sum, ← hsum, hz]
  exact (QuotientAddGroup.eq_zero_iff _).mp hq

private theorem torusCutCoordinates_injective (B : RGPeriodBasis) :
    Function.Injective (torusCutCoordinates B) := by
  intro x y h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [torusCutCoordinates] at h₁ h₂
  apply Prod.ext
  · linear_combination (B.a : ℝ) * h₁ + (B.b : ℝ) * h₂ -
      (x.1 - y.1) * B.left₁₁ - (x.2 - y.2) * B.left₁₂
  · linear_combination (B.c : ℝ) * h₁ + (B.d : ℝ) * h₂ -
      (x.1 - y.1) * B.left₂₁ - (x.2 - y.2) * B.left₂₂

private theorem freeSectorVolume_pos (T : RGTorusShape) : 0 < freeSectorVolume T := by
  let : Nonempty (RGTorusBlackVertex T) := ⟨blackVertexEquiv T 0⟩
  unfold freeSectorVolume
  exact_mod_cast Fintype.card_pos (α := RGTorusBlackVertex T)

/-- The quotient volume is the absolute period determinant, also for a
negatively ordered basis (the proof of Lemma 5.41 [`lem:free-central-sector`]). -/
theorem freeSectorVolume_eq_abs_det (T : RGTorusShape) :
    freeSectorVolume T =
      |(T.basis.a : ℝ) * T.basis.d - (T.basis.b : ℝ) * T.basis.c| := by
  let B := T.basis
  let L := rgPeriodLattice B
  let f : HexCoord →+ HexCoord :=
    { toFun := fun x => (x.1 * B.a + x.2 * B.b, x.1 * B.c + x.2 * B.d)
      map_zero' := by ext <;> simp
      map_add' := by
        intro x y
        apply Prod.ext <;> dsimp [HexCoord] <;> ring }
  have h₁ : (B.a, B.c) ∈ L := AddSubgroup.subset_closure ⟨(0 : Fin 2), by simp⟩
  have h₂ : (B.b, B.d) ∈ L := AddSubgroup.subset_closure ⟨(1 : Fin 2), by simp⟩
  have hf₁ : f (1, 0) = (B.a, B.c) := by simp [f]
  have hf₂ : f (0, 1) = (B.b, B.d) := by simp [f]
  have hrange : f.range = L := by
    apply le_antisymm
    · rintro v ⟨x, rfl⟩
      exact L.add_mem (L.zsmul_mem h₁ x.1) (L.zsmul_mem h₂ x.2)
    · apply (AddSubgroup.closure_le f.range).mpr
      rintro v ⟨i, rfl⟩
      fin_cases i
      · simpa using (show (B.a, B.c) ∈ f.range from ⟨(1, 0), hf₁⟩)
      · simpa using (show (B.b, B.d) ∈ f.range from ⟨(0, 1), hf₂⟩)
  have hcoord (x : HexCoord) : torusCutCoordinates B (realHex (f x)) = realHex x := by
    apply Prod.ext
    · simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, torusCutCoordinates, realHex]
      push_cast
      linear_combination (x.1 : ℝ) * B.right₁₁ + (x.2 : ℝ) * B.right₁₂
    · simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, torusCutCoordinates, realHex]
      push_cast
      linear_combination (x.1 : ℝ) * B.right₂₁ + (x.2 : ℝ) * B.right₂₂
  have hinj : Function.Injective f := by
    intro x y h
    have hxy : torusCutCoordinates B (realHex (f x)) = torusCutCoordinates B (realHex (f y)) :=
      congrArg (torusCutCoordinates B ∘ realHex) h
    rw [hcoord, hcoord] at hxy
    have hfst : (x.1 : ℝ) = (y.1 : ℝ) := congrArg Prod.fst hxy
    have hsnd : (x.2 : ℝ) = (y.2 : ℝ) := congrArg Prod.snd hxy
    exact Prod.ext (by exact_mod_cast hfst) (by exact_mod_cast hsnd)
  let e := (AddMonoidHom.ofInjective hinj).trans (AddEquiv.addSubgroupCongr hrange)
  let b : Module.Basis (Fin 2) ℤ HexCoord := Module.Basis.finTwoProd ℤ
  have hmatrix : b.toMatrix (fun i => (b.map e.toIntLinearEquiv i : HexCoord)) =
      !![B.a, B.b; B.c, B.d] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Module.Basis.toMatrix_apply, b, e, AddMonoidHom.ofInjective_apply, hf₁, hf₂]
  have hidx := AddSubgroup.index_eq_natAbs_det b L (b.map e.toIntLinearEquiv)
  rw [Module.Basis.det_apply, hmatrix, Matrix.det_fin_two_of] at hidx
  let : Fintype (CellQuotient T) := Fintype.ofEquiv _ (blackVertexEquiv T).symm
  have hcard : L.index = Fintype.card (RGTorusBlackVertex T) :=
    Nat.card_eq_fintype_card.trans (Fintype.card_congr (blackVertexEquiv T))
  rw [hcard] at hidx
  rw [freeSectorVolume, hidx]
  simp [B]

/-- Source root angles in KSW Eq. (57), the proof of Lemma 5.41 [`lem:free-central-sector`]. -/
theorem freeSectorKswRootAngles (ρ : OpenDensitySimplex) :
    let b := freeWeights ρ 1
    let c := freeWeights ρ 2
    Real.arccos ((1 + b ^ 2 - c ^ 2) / (2 * b)) / Real.pi = ρ.1 2 ∧
      -(Real.arccos ((1 + c ^ 2 - b ^ 2) / (2 * c)) / Real.pi) = -ρ.1 1 := by
  dsimp only
  let w := Transfer.densityLiquidWeights ρ
  let b := freeWeights ρ 1
  let c := freeWeights ρ 2
  have hb : w.b = w.a * b := by
    simp only [w, b, Transfer.densityLiquidWeights, freeWeights, freeWeightsAtNonzero,
      Transfer.densitySineWeight]
    field_simp [freeWeightDenominator_ne_zero ρ, (Transfer.densitySineMaximum_pos ρ).ne']
  have hc : w.c = w.a * c := by
    simp only [w, c, Transfer.densityLiquidWeights, freeWeights, freeWeightsAtNonzero,
      Transfer.densitySineWeight]
    field_simp [freeWeightDenominator_ne_zero ρ, (Transfer.densitySineMaximum_pos ρ).ne']
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, mul_zero] at hb
    exact w.b_pos.ne' hb
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, mul_zero] at hc
    exact w.c_pos.ne' hc
  have h₁ : (1 + b ^ 2 - c ^ 2) / (2 * b) =
      -((w.c ^ 2 - w.a ^ 2 - w.b ^ 2) / (2 * w.a * w.b)) := by
    rw [hb, hc]
    field_simp [w.a_pos.ne', hb0]; ring
  have h₂ : (1 + c ^ 2 - b ^ 2) / (2 * c) =
      -((w.b ^ 2 - w.a ^ 2 - w.c ^ 2) / (2 * w.a * w.c)) := by
    rw [hb, hc]
    field_simp [w.a_pos.ne', hc0]; ring
  have hp₁ := congrArg Prod.fst (Transfer.densityLiquid_roots ρ).1
  have hp₂ := congrArg Prod.snd (Transfer.densityLiquid_roots ρ).1
  change Real.arccos ((w.c ^ 2 - w.a ^ 2 - w.b ^ 2) / (2 * w.a * w.b)) =
    Real.pi * (1 - ρ.1 2) at hp₁
  change -Real.arccos ((w.b ^ 2 - w.a ^ 2 - w.c ^ 2) / (2 * w.a * w.c)) =
    -Real.pi * (1 - ρ.1 1) at hp₂
  rw [neg_mul] at hp₂
  change Real.arccos ((1 + b ^ 2 - c ^ 2) / (2 * b)) / Real.pi = ρ.1 2 ∧
    -(Real.arccos ((1 + c ^ 2 - b ^ 2) / (2 * c)) / Real.pi) = -ρ.1 1
  constructor
  · rw [h₁, Real.arccos_neg, hp₁]
    field_simp [Real.pi_ne_zero]; ring
  · rw [h₂, Real.arccos_neg, neg_injective hp₂]
    field_simp [Real.pi_ne_zero]; ring

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. Reflect the second cell coordinate,
so KSW uses the row periods `(a,-c),(b,-d)`. Insert the root angles
`(ρ₃,-ρ₂)` into Cor. 4.4. In that positive-determinant order the KSW
center is the negative of the manuscript's center. -/
theorem freeSectorKswCenter_eq_neg (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (horder : (T.basis.a : ℝ) * T.basis.d - (T.basis.b : ℝ) * T.basis.c < 0) :
    -freeSectorCenter T ρ =
      ((T.basis.b : ℝ) * ρ.1 2 + (T.basis.d : ℝ) * ρ.1 1,
        -(T.basis.a : ℝ) * ρ.1 2 - (T.basis.c : ℝ) * ρ.1 1) := by
  let B := T.basis
  have h₁₁ : ((B.a : ℝ) * B.d - (B.b : ℝ) * B.c) * B.i₁₁ = B.d := by
    linear_combination (B.d : ℝ) * B.right₁₁ - (B.c : ℝ) * B.right₁₂
  have h₁₂ : ((B.a : ℝ) * B.d - (B.b : ℝ) * B.c) * B.i₁₂ = -B.b := by
    linear_combination (B.a : ℝ) * B.right₁₂ - (B.b : ℝ) * B.right₁₁
  have h₂₁ : ((B.a : ℝ) * B.d - (B.b : ℝ) * B.c) * B.i₂₁ = -B.c := by
    linear_combination (B.d : ℝ) * B.right₂₁ - (B.c : ℝ) * B.right₂₂
  have h₂₂ : ((B.a : ℝ) * B.d - (B.b : ℝ) * B.c) * B.i₂₂ = B.a := by
    linear_combination (B.a : ℝ) * B.right₂₂ - (B.b : ℝ) * B.right₂₁
  rw [freeSectorCenter, freeSectorVolume_eq_abs_det, abs_of_neg horder]
  apply Prod.ext
  · dsimp [torusCutCoordinates]
    linear_combination ρ.1 1 * h₁₁ - ρ.1 2 * h₁₂
  · dsimp [torusCutCoordinates]
    linear_combination ρ.1 1 * h₂₁ - ρ.1 2 * h₂₂

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`].
The total period displacement is integral in period coordinates, its
fiber is the exact three-count event, and the density-matched target is
at the center in those coordinates. -/
theorem freeSectorHomologyStatement : FreeSectorHomologyStatement := by
  refine ⟨?_, ?_, ?_⟩
  · intro T M
    obtain ⟨m, n, h⟩ := rgPeriodCoordinates_integer T.basis _
      (freeSectorDisplacement_mem_periodLattice M)
    exact ⟨(m, n), h⟩
  · intro T M M'
    constructor
    · intro h
      have heq := torusCutCoordinates_injective _ h
      have h1 := congrArg Prod.fst heq
      have h0 := congrArg Prod.snd heq
      simp only [realHex, freeSectorDisplacement, Int.cast_natCast, Int.cast_neg] at h0 h1
      have h1' : rgTorusPerfectMatchingOrientationCounts M 1 =
          rgTorusPerfectMatchingOrientationCounts M' 1 := by exact_mod_cast h1
      have h0' : rgTorusPerfectMatchingOrientationCounts M 0 =
          rgTorusPerfectMatchingOrientationCounts M' 0 := by
        exact_mod_cast (neg_injective h0)
      have hs := (freeSectorCounts_sum M).trans (freeSectorCounts_sum M').symm
      rw [Fin.sum_univ_three, Fin.sum_univ_three, h0', h1'] at hs
      have h2' : rgTorusPerfectMatchingOrientationCounts M 2 =
          rgTorusPerfectMatchingOrientationCounts M' 2 := by omega
      funext i
      fin_cases i
      · exact h0'
      · exact h1'
      · exact h2'
    · intro h
      rw [h]
  · intro T counts ρ hρ
    have hv := (freeSectorVolume_pos T).ne'
    unfold freeSectorCenter freeSectorHomology
    congr 1
    apply Prod.ext
    · change freeSectorVolume T * ρ.1 1 = (counts 1 : ℝ)
      rw [hρ]
      change freeSectorVolume T * ((counts 1 : ℝ) / freeSectorVolume T) = (counts 1 : ℝ)
      field_simp
    · simp only [realHex, freeSectorDisplacement, Int.cast_neg, Int.cast_natCast]
      rw [hρ]
      change -(freeSectorVolume T * ((counts 0 : ℝ) / freeSectorVolume T)) = -(counts 0 : ℝ)
      field_simp

private theorem int_eq_of_abs_sub_lt_half {a b : ℤ}
    (h : |(a : ℝ) - (b : ℝ)| < 1 / 2) : a = b := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hab' : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show a + 1 ≤ b by omega)
    linarith
  · have hba' : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (show b + 1 ≤ a by omega)
    linarith

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. For a matching and an attainable
target at its density-matched center, the open square around zero cuts out
exactly the target count fiber. -/
theorem freeSectorCounts_eq_iff_centeredSquare {T : RGTorusShape}
    (M target : RGTorusPerfectEdgeMatching T) (ρ : OpenDensitySimplex)
    (hρ : ∀ i, ρ.1 i = (rgTorusPerfectMatchingOrientationCounts target i.rev : ℝ) /
      freeSectorVolume T) :
    let H := freeSectorHomology T (rgTorusPerfectMatchingOrientationCounts M)
    let m := freeSectorCenter T ρ
    rgTorusPerfectMatchingOrientationCounts M = rgTorusPerfectMatchingOrientationCounts target ↔
      |H.1 - m.1| < 1 / 2 ∧ |H.2 - m.2| < 1 / 2 := by
  dsimp only
  rw [freeSectorHomologyStatement.2.2 T _ ρ hρ]
  rw [← freeSectorHomologyStatement.2.1 T M target]
  obtain ⟨p, hp⟩ := freeSectorHomologyStatement.1 T M
  obtain ⟨q, hq⟩ := freeSectorHomologyStatement.1 T target
  rw [hp, hq]
  constructor
  · intro h
    rw [h]
    norm_num
  · rintro ⟨h₁, h₂⟩
    have h : p = q := Prod.ext (int_eq_of_abs_sub_lt_half h₁) (int_eq_of_abs_sub_lt_half h₂)
    rw [h]

end

end TiltedIsing.Impl.RG

end
