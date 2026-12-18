-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularChartReadout
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChartReadout
import Mathlib.Tactic

/-! # The regular planar row in the translated-origin ultraviolet chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- The normalized origin average in the alternating chart reads the
actual regular physical bulk row, with the inverse leg and vertex gauges
shown explicitly. The origin average allows the reflected coordinate
chart, the colour exchange, and the leg weights of its convention (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingRegularBulk_alternatingChart_eq_orderedRow_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ A.tori) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (y : Fin 3 → ℂ) {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι) (r : ℝ) (sites : ℕ ≃ HexCoord)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (Λ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Λ)]
    (η : (HexCoord ⧸ rgPeriodLattice T.basis) ≃+ (HexCoord ⧸ Λ))
    (exchange : Equiv.Perm Bool) (weight : Bool → ℂ)
    (τ : Fin 2 → AddChar HexCoord ℂ)
    (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (w : Fin (n + 2) → Fin 2)
    (hbal : (Finset.univ.filter fun j => q.1 j = true).card =
      (Finset.univ.filter fun j => q.1 j = false).card) :
    let Γ := rgPeriodLattice T.basis
    let z : Fin (n + 2) → HexCoord ⧸ Γ := Fin.cons 0 q.2
    let gauge := ∏ j, torusFirstStepImageVertexPhase y (torusFirstStepImageLift Γ n q j, q.1 j)
    let chartOut := out.trans (η.toEquiv.prodCongr exchange)
    let b := exchange ∘ q.1
    let x := η ∘ q.2
    let a := ultravioletWordLabels id b w
    let G := ∏ j, finiteVolumeBBFLegGauge Λ τ (a j.succ).1 (x j)
    let Regular (m : ℕ) := {P : Fin (m + 1) → TorusFirstTreesSmallPattern A T //
      ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)}
    let p {m : ℕ} (P : Regular m) (j : Fin (m + 1)) :=
      A.planarLift T hT (P.val j).val (P.val j).property
    let hi {m : ℕ} (P : Regular m) (j : Fin (m + 1)) :=
      torusFirstTrees_canonicalLift_injective A T hT (P.val j)
    let c U := ∑' m : ℕ, ∑' P : Regular m,
      lastMode_regularBulkFibreCoordinate Q L M (p P) (hi P) y D member r out sites U /
        ((m + 1).factorial : ℂ)
    let c' U := (∏ j ∈ U, weight (out j).2) * c U
    let K := lastMode_ultravioletGroupedSiteRows (fun i => (chartOut i).2) (fun i => (chartOut i).1) c'
    let f := lastMode_movingBulkRowTerm Q L M D member r sites T y n q
    Function.Injective (fun j => (z j, q.1 j)) →
    (∀ q' : TorusFirstStepImageRow Γ n,
      Summable (fun z => ‖lastMode_movingBulkRowTerm Q L M D member r sites T y n q' z‖)) →
    finiteVolumeBBFAlternatingRow Λ τ
      (lastModeUltravioletRelativeRows Λ τ (lastModeUltravioletMeanRows Λ K) n) a x =
    G⁻¹ * (∏ j, weight (q.1 j)) * gauge⁻¹ *
      ∑' u, if torusFirstStepImageBulkLarge T (min A.cstar (18 * A.shapeConstant)⁻¹) u then 0 else f u := by
  intro Γ z gauge chartOut b x a G Regular p hi c c' K f hword hs
  let v (t : HexCoord ⧸ Γ) j := out.symm (z j + t, q.1 j)
  let U t := Finset.univ.image (v t)
  let mark t := (monomialBasis d).coord (U t)
    (ExteriorAlgebra.ιMulti ℂ (n + 2) (fun j => Pi.single (v t j) 1))
  let bulk := ∑' u, if torusFirstStepImageBulkLarge T (min A.cstar (18 * A.shapeConstant)⁻¹) u then 0 else f u
  have hg : gauge ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    unfold torusFirstStepImageVertexPhase
    apply mul_ne_zero
    · cases q.1 j <;> simp [torusFirstStepImageColourSign]
    · exact torusFirstStepLocalGauge_ne_zero _ _
  have hv (t : HexCoord ⧸ Γ) : Function.Injective (v t) := by
    intro i j hij
    have hh : (z i + t, q.1 i) = (z j + t, q.1 j) := out.symm.injective hij
    have hfst : z i + t = z j + t := congrArg Prod.fst hh
    have hsnd : q.1 i = q.1 j := congrArg Prod.snd hh
    exact hword (Prod.ext (add_right_cancel hfst) hsnd)
  have hread (t : HexCoord ⧸ Γ) : mark t * c (U t) = gauge⁻¹ * bulk := by
    have hh : gauge * mark t * c (U t) = bulk :=
      lastMode_movingRegularBulkSupport_eq_orderedRow_of_summable
        Q hT L M y D member r sites out n q t hbal (hv t) hs
    rw [mul_assoc, ← eq_inv_mul_iff_mul_eq₀ hg] at hh
    exact hh
  let z' : Fin (n + 2) → HexCoord ⧸ Λ := Fin.cons 0 x
  let v' (t : HexCoord ⧸ Λ) j := chartOut.symm (z' j + t, b j)
  have hz (j : Fin (n + 2)) : z' j = η (z j) := by
    refine Fin.cases ?_ (fun _ => rfl) j
    simp [z', z]
  have hwordEq (t : HexCoord ⧸ Λ) : v' t = v (η.symm t) := by
    funext j
    apply chartOut.injective
    rw [show chartOut (v' t j) = (z' j + t, b j) from chartOut.apply_symm_apply _]
    have hsite : out (v (η.symm t) j) = (z j + η.symm t, q.1 j) := out.apply_symm_apply _
    change (z' j + t, b j) =
      (η (out (v (η.symm t) j)).1, exchange (out (v (η.symm t) j)).2)
    rw [hsite, hz, map_add, η.apply_symm_apply]
    rfl
  let W := ∏ j, weight (q.1 j)
  have hweight (t : HexCoord ⧸ Γ) : (∏ j ∈ U t, weight (out j).2) = W := by
    rw [Finset.prod_image (fun a _ b _ h => hv t h)]
    apply Finset.prod_congr rfl
    intro j _
    exact congrArg (fun a : (HexCoord ⧸ Γ) × Bool => weight a.2) (out.apply_symm_apply _)
  have hpoint (t : HexCoord ⧸ Λ) :
      let V := Finset.univ.image (v' t)
      (monomialBasis d).coord V
        (ExteriorAlgebra.ιMulti ℂ (n + 2) (fun j => Pi.single (v' t j) 1)) * c' V =
        W * (gauge⁻¹ * bulk) := by
    rw [hwordEq]
    change mark (η.symm t) * ((∏ j ∈ U (η.symm t), weight (out j).2) * c (U (η.symm t))) = _
    rw [hweight, mul_left_comm, hread]
  have hchart := lastMode_ultravioletAlternatingRow_eq_orderedSupport Λ τ chartOut c' b w x
  change _ = G⁻¹ * (Fintype.card (HexCoord ⧸ Λ) : ℂ)⁻¹ *
    ∑ t : HexCoord ⧸ Λ, (monomialBasis d).coord (Finset.univ.image (v' t))
      (ExteriorAlgebra.ιMulti ℂ (n + 2) (fun j => Pi.single (v' t j) 1)) *
        c' (Finset.univ.image (v' t)) at hchart
  have hV : (Fintype.card (HexCoord ⧸ Λ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hchart, Finset.sum_congr rfl (fun t _ => hpoint t), Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, mul_assoc (G⁻¹), ← mul_assoc ((Fintype.card (HexCoord ⧸ Λ) : ℂ)⁻¹),
    inv_mul_cancel₀ hV, one_mul]
  dsimp only [W]
  ring

end TiltedIsing.Impl.Transfer
