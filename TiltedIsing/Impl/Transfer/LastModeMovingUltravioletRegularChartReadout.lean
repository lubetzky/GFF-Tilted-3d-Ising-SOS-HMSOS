-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularOrderedRow
import Mathlib.Tactic

/-! # The planar regular contribution in the ordered moving chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- Every translating origin in the ordered ultraviolet chart gives the
same signed regular bulk row in relative coordinates. The equality
sums over the actual regular tuple carrier and retains the physical
vertex phases (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingRegularBulkSupport_eq_orderedRow_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ A.tori) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (y : Fin 3 → ℂ) {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι) (r : ℝ) (sites : ℕ ≃ HexCoord)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (t : HexCoord ⧸ rgPeriodLattice T.basis)
    (hbal : (Finset.univ.filter fun j => q.1 j = true).card =
      (Finset.univ.filter fun j => q.1 j = false).card) :
    let Γ := rgPeriodLattice T.basis
    let z : Fin (n + 2) → HexCoord ⧸ Γ := Fin.cons 0 q.2
    let v j := out.symm (z j + t, q.1 j)
    let U := Finset.univ.image v
    let mark := (monomialBasis d).coord U
      (ExteriorAlgebra.ιMulti ℂ (n + 2) (fun j => Pi.single (v j) 1))
    let gauge := ∏ j, torusFirstStepImageVertexPhase y (torusFirstStepImageLift Γ n q j, q.1 j)
    let Regular (m : ℕ) := {P : Fin (m + 1) → TorusFirstTreesSmallPattern A T //
      ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)}
    let p {m : ℕ} (P : Regular m) (j : Fin (m + 1)) :=
      A.planarLift T hT (P.val j).val (P.val j).property
    let hi {m : ℕ} (P : Regular m) (j : Fin (m + 1)) :=
      torusFirstTrees_canonicalLift_injective A T hT (P.val j)
    let f := lastMode_movingBulkRowTerm Q L M D member r sites T y n q
    Function.Injective v →
    (∀ q' : TorusFirstStepImageRow Γ n,
      Summable (fun z => ‖lastMode_movingBulkRowTerm Q L M D member r sites T y n q' z‖)) →
    gauge * mark * (∑' m : ℕ, ∑' P : Regular m,
      lastMode_regularBulkFibreCoordinate Q L M (p P) (hi P) y D member r out sites U /
        ((m + 1).factorial : ℂ)) =
    ∑' z, if torusFirstStepImageBulkLarge T (min A.cstar (18 * A.shapeConstant)⁻¹) z then 0 else f z := by
  intro Γ z v U mark gauge Regular p hi f hv hs
  have hU : U.card = n + 2 := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  let e : Fin (n + 2) ≃ U :=
    (Equiv.ofInjective v hv).trans (Set.equivOfEq Fintype.coe_image_univ).symm
  have he (j : Fin (n + 2)) : (e j).val = v j := rfl
  have hout (j : Fin (n + 2)) : out (e j).val = (z j + t, q.1 j) := by
    rw [he]
    exact out.apply_symm_apply _
  have hb : (fun j => (out (e j).val).2) = q.1 :=
    funext fun j => congrArg Prod.snd (hout j)
  have hroot : (out (e 0).val).1 = t := by simp [hout, z]
  have hrow : (fun j : Fin (n + 1) => (out (e j.succ).val).1 - (out (e 0).val).1) = q.2 := by
    funext j
    simp [hout, z]
  have hbal' : (Finset.univ.filter fun j => (out (e j).val).2 = true).card =
      (Finset.univ.filter fun j => (out (e j).val).2 = false).card := by
    simpa only [hout] using hbal
  have hq : ((fun j => (out (e j).val).2),
      fun j => (out (e j.succ).val).1 - (out (e 0).val).1) = q := Prod.ext hb hrow
  rw [lastMode_movingRegularBulkRow_eq_tsum_labelled_of_summable Q hT L M y D member r sites n q t (hs q),
    ← tsum_mul_left]
  apply tsum_congr
  intro m
  rw [← tsum_mul_left]
  apply tsum_congr
  intro P
  have hsmall (j : Fin (m + 1)) :
      (rgPlanarPatternSize (p P j) : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ) := by
    dsimp only [p]
    rw [← A.planarLift_size T hT]
    exact P.property j
  have h := lastMode_regularBulkFibreCoordinate_eq_orderedFibre Q hT L M (p P) (hi P) hsmall
    y D member r sites out U n hU e hbal' (hs _)
  dsimp only at h
  have hmark : (monomialBasis d).coord U
      (ExteriorAlgebra.ιMulti ℂ (n + 2) (fun j => Pi.single (e j).val 1)) = mark := by
    simp only [he, mark]
  rw [hq, hroot, hmark] at h
  simp only [fun j => congrFun hb j] at h
  rw [div_eq_mul_inv] at h ⊢
  simpa only [gauge, f, mul_assoc] using h

end TiltedIsing.Impl.Transfer
