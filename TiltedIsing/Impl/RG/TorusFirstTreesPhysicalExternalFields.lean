-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalExternalCosts
public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalPatchSupport
import Mathlib.Tactic

/-! # Spatial external generators for each original and selected torus slot -/

public section
namespace TiltedIsing.Impl.RG

open Lozenge Dimers Grassmann

/-- Ordinary external vectors in physical coordinates, with one scale
per colour. The patch's fast black row denotes the physical white field.
The physical black field has the sign of the signed colour exchange. -/
@[expose] noncomputable def torusFirstTreesPhysicalExternalVector
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d : ℕ}
    (ST : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (cB cW : ℝ)
    (output : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (x : FirstTreePatchLabel n) : GeneratorSpace d := fun j =>
  let m := torusFirstStepModeQuotientEquiv T
  let z := m (output j).1
  let F := torusFirstStepActualExternalQuotientValue (T := T) D y 0
  if x.2 then
    if (output j).2 = false then
      (cW : ℂ) * F (m ((ST x.1.1).white x.1.2).val.1 - z)
    else 0
  else
    if (output j).2 = true then
      -(cB : ℂ) * F (z - m ((ST x.1.1).black x.1.2).val.1)
    else 0

private theorem sum_coloured {Q : Type*} [Fintype Q] [inst : Fintype (Q × Bool)]
    (f : Q → ℝ) (b : Bool) :
    (∑ z : Q × Bool, if z.2 = b then f z.1 else 0) = ∑ z : Q, f z := by
  have h : @Finset.univ _ inst = @Finset.univ _ (instFintypeProd Q Bool) := by
    ext z
    simp
  rw [h]
  cases b <;> simp [Fintype.sum_prod_type, Fintype.sum_bool]

/-- Opposite Fourier characters use opposite displacements. Both give
the same centred row with the full square-root distance. -/
private theorem sum_modeDisplacement {T : RGTorusShape}
    (s : ℝ) (c : HexCoord ⧸ rgPeriodLattice T.basis)
    (f : (HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ) (rev : Bool) :
    let m := torusFirstStepModeQuotientEquiv T
    (∑ z, ‖f (if rev then m c - m z else m z - m c)‖ *
      Real.exp (s * torusFirstTreesQuotientEdgeCost (rgPeriodLattice T.basis) c z)) =
      ∑ q, Real.exp (s * Real.sqrt (1 + infraredTorusDistance
        (torusFirstStepModePeriodLattice T) q)) * ‖f q‖ := by
  intro m
  cases rev
  · apply Fintype.sum_equiv (m.toEquiv.trans (Equiv.subRight (m c)))
    intro z
    change ‖f (m z - m c)‖ *
      Real.exp (s * torusFirstTreesQuotientEdgeCost (rgPeriodLattice T.basis) c z) =
      Real.exp (s * Real.sqrt (1 + infraredTorusDistance _ (m z - m c))) * ‖f (m z - m c)‖
    rw [torusFirstTrees_quotientEdgeCost_comm _ c z, ← torusFirstStep_modeEdgeCost_eq T z c]
    unfold torusFirstTreesQuotientEdgeCost
    exact mul_comm _ _
  · apply Fintype.sum_equiv (m.toEquiv.trans (Equiv.subLeft (m c)))
    intro z
    change ‖f (m c - m z)‖ *
      Real.exp (s * torusFirstTreesQuotientEdgeCost (rgPeriodLattice T.basis) c z) =
      Real.exp (s * Real.sqrt (1 + infraredTorusDistance _ (m c - m z))) * ‖f (m c - m z)‖
    rw [← torusFirstStep_modeEdgeCost_eq T c z]
    unfold torusFirstTreesQuotientEdgeCost
    exact mul_comm _ _

private theorem fullDistance_row_le {Γ : AddSubgroup HexCoord} [Fintype (HexCoord ⧸ Γ)]
    (s : ℝ) (hs : 0 ≤ s) (f : (HexCoord ⧸ Γ) → ℂ) :
    (∑ q, Real.exp (s * Real.sqrt (1 + infraredTorusDistance Γ q)) * ‖f q‖) ≤
      Real.exp s * firstStepTorusWeightedNorm Γ s f := by
  unfold firstStepTorusWeightedNorm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  rw [← mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hd : 0 ≤ infraredTorusDistance Γ q := infraredTorusDistance_nonneg Γ q
  have h : Real.sqrt (1 + infraredTorusDistance Γ q) ≤ 1 + Real.sqrt (infraredTorusDistance Γ q) := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hd, Real.sqrt_nonneg (infraredTorusDistance Γ q)]
  simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left h hs

/-- The physical white-leg row is bounded by the ordinary chart cost
times the constant from the unit in the stretched distance. -/
theorem torusFirstTrees_actualWhiteExternalRow
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d : ℕ}
    (ST : ∀ v, RGTorusPatchSupport T (n v) (t v)) (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (rB rW : ℝ) (hrW : 0 ≤ rW)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (x : FirstTreePatchLabel n) (hx : x.2 = true) (s : ℝ) (hs : 0 ≤ s) :
    let Γ := rgPeriodLattice T.basis
    let Γm := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    let e := torusFirstTreesPhysicalExternalVector ST D y rB rW out
    let centre := ((ST x.1.1).white x.1.2).val.1
    (∑ j, ‖torusFirstTreesTransformExternal K e x j‖ *
      Real.exp (s * torusFirstTreesQuotientEdgeCost Γ centre (out j).1)) ≤
    rW * Real.exp s * firstStepTorusWeightedNorm Γm s
      (infraredTwistedPeriodization Γm (τ.compAddMonoidHom Γm.subtype)
        (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) 0)) := by
  intro Γ Γm τ e centre
  let m := torusFirstStepModeQuotientEquiv T
  let f := torusFirstStepActualExternalQuotientValue (T := T) D y 0
  let v (z : HexCoord ⧸ Γ) := ‖f (m centre - m z)‖ *
    Real.exp (s * torusFirstTreesQuotientEdgeCost Γ centre z)
  calc
    _ = ∑ z : QuotientHexVertex Γ, if z.2 = false then rW * v z.1 else 0 := by
      apply Fintype.sum_equiv out
      intro j
      unfold torusFirstTreesTransformExternal
      rw [if_pos hx]
      by_cases hj : (out j).2 = false
      · simp only [hj, hx, ite_true, e, torusFirstTreesPhysicalExternalVector, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hrW, v, f, m, centre, mul_assoc]
      · simp [e, torusFirstTreesPhysicalExternalVector, hx, hj]
    _ ≤ rW * (Real.exp s * firstStepTorusWeightedNorm Γm s f) := by
      rw [show (∑ z : QuotientHexVertex Γ, if z.2 = false then rW * v z.1 else 0) =
        ∑ z : HexCoord ⧸ Γ, rW * v z from sum_coloured (fun z => rW * v z) false,
        ← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hrW
      change (∑ z : HexCoord ⧸ Γ, ‖f (m centre - m z)‖ *
        Real.exp (s * torusFirstTreesQuotientEdgeCost Γ centre z)) ≤ _
      rw [show (∑ z : HexCoord ⧸ Γ, ‖f (m centre - m z)‖ *
        Real.exp (s * torusFirstTreesQuotientEdgeCost Γ centre z)) = _ from
          sum_modeDisplacement s centre f true]
      exact fullDistance_row_le s hs f
    _ = _ := by
      rw [← mul_assoc]
      apply congrArg (fun q : ℝ => (rW * Real.exp s) * q)
      unfold firstStepTorusWeightedNorm
      apply Finset.sum_congr rfl
      intro q _
      rw [show ‖f q‖ = _ from torusFirstStep_actualExternalQuotient_norm_eq (T := T) D y 0 q]

/-- The physical black-leg row is bounded by the balanced chart
cost of the full transformed stencil with the same distance factor. -/
theorem torusFirstTrees_actualBlackExternalRow
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d : ℕ}
    (D : TorusFirstStepCutoff) (a b : V → ℝ) (P : V → RGTorusPattern T)
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hB : ∀ v, Set.range (S v).black =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).black : Set HexCoord))
    (hW : ∀ v, Set.range (S v).white =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).white : Set HexCoord))
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (rB rW : ℝ) (hrB : 0 ≤ rB)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (x : FirstTreePatchLabel n) (hx : x.2 = false) (s : ℝ) (hs : 0 ≤ s) (V₀ : Finset HexCoord)
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((V₀ : Set HexCoord) ∪ (V₀.biUnion (fun x => Finset.univ.image
        (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)))
    (hmem : ∀ p, (S x.1.1).patch x.1.2 = some p → ∀ i, (S x.1.1).patch i = some p →
      (S x.1.1).black i ∈ V₀ ∧ (S x.1.1).white i ∈ V₀) :
    let Γ := rgPeriodLattice T.basis
    let Γm := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    let ST v := torusEntropyPatches_quotientPatchSupport T (a v) (b v) (P v) (S v) (hB v) (hW v)
    let K v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let e := torusFirstTreesPhysicalExternalVector ST D y rB rW out
    let centre := (torusFirstTreesSelectedSite Γ S x).1
    (∑ j, ‖torusFirstTreesTransformExternal K e x j‖ *
      Real.exp (s * torusFirstTreesQuotientEdgeCost Γ centre (out j).1)) ≤
    rB * Real.exp s * firstStepTorusWeightedNorm Γm s
      (infraredTwistedPeriodization Γm (τ.compAddMonoidHom Γm.subtype)
        (firstBalanceBlackKernel (S x.1.1) D.cutoff.weights D.profile.toFun
          (2 * D.cutoff.d.1) x.1.2)) := by
  intro Γ Γm τ ST K e centre
  let v := x.1.1
  let i := x.1.2
  let R := torusFirstStepModeCoordinates
  let m := torusFirstStepModeQuotientEquiv T
  let π := QuotientAddGroup.mk' Γm
  let p := π (firstBalanceBlackCentre (S v) i)
  let f := torusFirstStepActualExternalQuotientValue (T := T) D y 0
  let g (q : HexCoord ⧸ Γm) := ∑ j, K v j i * f (q - (p + π (R ((S v).black j))))
  have hcentre : p = -(m centre) := by
    let c := if (S v).patch i = none then (S v).black i else (S v).white i
    have hc : firstBalanceBlackCentre (S v) i = R (-c) := by
      unfold firstBalanceBlackCentre c
      split <;> rfl
    have hc' : centre = (c : HexCoord ⧸ Γ) := by
      dsimp only [centre, torusFirstTreesSelectedSite, firstTreePatchLabelPosition]
      rw [if_neg (by simp [hx])]
      dsimp only [firstTreePatchBlackPosition, c, v, i]
      split <;> simp [firstTreePatchWhitePosition, firstTreePatchVertexEquiv,
        selectedPatchFourierCoord, quotientHex, *]
    dsimp only [p]
    rw [hc, hc', show m (c : HexCoord ⧸ Γ) = π (R c) from
      torusFirstStepModeQuotientEquiv_mk T c, map_neg, map_neg]
  have hmemB (j : Fin (n v)) : m ((ST v).black j).val.1 = π (R ((S v).black j)) :=
    torusFirstStepModeQuotientEquiv_mk T _
  let row (z : HexCoord ⧸ Γ) := ‖g (m z - m centre)‖ *
    Real.exp (s * torusFirstTreesQuotientEdgeCost Γ centre z)
  calc
    _ = ∑ z : QuotientHexVertex Γ, if z.2 = true then rB * row z.1 else 0 := by
      apply Fintype.sum_equiv out
      intro j
      unfold torusFirstTreesTransformExternal
      rw [if_neg (by simp [hx])]
      by_cases hj : (out j).2 = true
      · simp only [hj, e, torusFirstTreesPhysicalExternalVector, ite_true,
          Bool.false_eq_true, ite_false, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have heq :
            (∑ l, K v l i * (-(rB : ℂ) * f (m (out j).1 - m ((ST v).black l).val.1))) =
              -(rB : ℂ) * g (m (out j).1 - m centre) := by
          unfold g
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          rw [hmemB, hcentre, show m (out j).1 - m centre - (-m centre + π (R ((S v).black l))) =
              m (out j).1 - π (R ((S v).black l)) by abel]
          ring
        change ‖(∑ l, K v l i * (-(rB : ℂ) * f (m (out j).1 - m ((ST v).black l).val.1)))‖ * _ = _
        rw [heq]
        simp [row, norm_mul, abs_of_nonneg hrB, mul_assoc]
      · simp [e, torusFirstTreesPhysicalExternalVector, hj]
    _ ≤ rB * (Real.exp s * firstStepTorusWeightedNorm Γm s g) := by
      rw [show (∑ z : QuotientHexVertex Γ, if z.2 = true then rB * row z.1 else 0) =
        ∑ z : HexCoord ⧸ Γ, rB * row z from sum_coloured (fun z => rB * row z) true,
        ← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hrB
      change (∑ z : HexCoord ⧸ Γ, ‖g (m z - m centre)‖ *
        Real.exp (s * torusFirstTreesQuotientEdgeCost Γ centre z)) ≤ _
      rw [show (∑ z : HexCoord ⧸ Γ, ‖g (m z - m centre)‖ *
        Real.exp (s * torusFirstTreesQuotientEdgeCost Γ centre z)) = _ from
          sum_modeDisplacement s centre g false]
      exact fullDistance_row_le s hs g
    _ = _ := by
      rw [← mul_assoc, show firstStepTorusWeightedNorm Γm s g = _ from
        torusFirstTrees_actualExternalColumn_weightedNorm T D (a v) (b v) (P v) (S v)
          (hB v) (hW v) y hy0 hy1 hy2 i s V₀ hchart hmem]

end TiltedIsing.Impl.RG
