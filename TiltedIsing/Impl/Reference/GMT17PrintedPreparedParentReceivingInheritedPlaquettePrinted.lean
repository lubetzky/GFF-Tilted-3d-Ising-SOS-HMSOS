-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryFastResponse
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquette
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryFastResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedTopWordSum
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquettePrintedTwoLeg
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredWords
import Mathlib.Tactic

/-! # Printed anchors of the inherited plaquette's fast pair -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- In the quadratic fast test of the unary inherited plaquette, the
top-generated two-leg words cannot leave a positive degree after a further
pairing. The four-leg word keeps a single incoming field divisor. -/
theorem secondTreeFast_unary_plaquette_quadratic_eq_bareResponse (a w z : ℝ)
    (hz : ‖(z : ℂ)‖ < 1)
    (p : ShellTree.Positions 0 (GN.bareEndpoint 1 .plaquette))
    (c : Fin 2 → Fin 4) (k : Fin 2 → Momentum) :
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    (secondTreeFastWords a s (.inl (GN.bareEndpoint 1 .plaquette)) 0 p).symbol 0 c k =
      rescaleEven z 1 * BareEndpoint.plaquette.activity a *
        secondUnaryFastResponse z 1 (d := 0) c k (fun i => bareFieldAt (plaquetteOffset i)) := by
  intro s
  let τ : ShellTree 0 := GN.bareEndpoint 1 .plaquette
  let P := ShellTree.words a 0 (s ∘ Fin.castSucc) τ 0 p
  change (contractFastChildren 1 z (s := 0) (fun _ => P.flatMap (prepareWord z))).symbol 0 c k = _
  rw [secondUnaryFast_symbol_eq_unprojected z hz]
  let f (M : WeightedWord) :=
    rescaleEven z M.1 * M.2.weight * secondUnaryFastResponse z M.1 (d := 0) c k M.2.field
  have hs : (s ∘ Fin.castSucc) = fun _ : Fin 1 => (bareCoordinate a, 0) := by
    funext j
    rw [Fin.eq_zero j]
    rfl
  have hP : P = BareEndpoint.plaquette.words a 0 ++ topFastChildWords a τ.2 p := by
    unfold P
    rw [hs]
    simpa only [τ, GN.bareEndpoint, ite_eq_left rfl, ite_true] using
      topChild_words_eq_carry_append_fast a (bareCoordinate a)
        (fun _ : Fin 1 => BareEndpoint.plaquette) p
  change (P.map f).sum = _
  rw [hP, List.map_append, List.sum_append]
  have hf : ((topFastChildWords a τ.2 p).map f).sum = 0 := by
    apply List.sum_eq_zero
    intro b hb
    obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hb
    unfold topFastChildWords at hM
    have hm := contractFastWord_unary_degree_lt 0 0 _ hM
    have hzero : M.1 = 0 := by change M.1 < 1 at hm; omega
    obtain ⟨m, M⟩ := M
    change m = 0 at hzero
    subst m
    simp only [f, secondUnaryFastResponse_of_le z (d := 0) (Nat.le_refl 0) c k, mul_zero]
  rw [hf, add_zero]
  simp only [BareEndpoint.words, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change rescaleEven z 1 * BareEndpoint.plaquette.activity a *
    secondUnaryFastResponse z 1 (d := 0) c k (fun i => bareFieldAt (0 + plaquetteOffset i)) = _
  simp only [zero_add]

/-- The ordered retained embeddings of the bare plaquette for a two-leg test. -/
abbrev PrintedPlaquetteRetained := Fin 2 ↪ PlaneSlot (fun _ : Fin 1 => 1)

/-- The sign and connected Pfaffian of the original fast complement. -/
@[expose] noncomputable def printedPlaquetteFastPairWeight (z : ℝ)
    (e : PrintedPlaquetteRetained) : ℂ :=
  let A : PlaneWickDatum 1 0 := ⟨fun _ => 1, e, fun _ => (0, 0)⟩
  planeExternalSign A * planeGroupedConnectedPfaffian (dressedLine 1 z) Sigma.fst
    (planeInternalSlots A) (fun u => bareFieldAt (plaquetteOffset u.2))

private theorem printedPlaquette_fast_length (e : PrintedPlaquetteRetained) :
    (planeInternalSlots (⟨fun _ => 1, e, fun _ => (0, 0)⟩ : PlaneWickDatum 1 0)).length = 2 := by
  have h := selection_fast_length (d := 0) e
  change (planeInternalSlots (⟨fun _ => 1, e, fun _ => (0, 0)⟩ : PlaneWickDatum 1 0)).length + 2 =
    2 * (∑ _i : Fin 1, 2) at h
  rw [Fin.sum_univ_one] at h
  omega

private theorem bareResponse_ordered (z : ℝ) (γ : Fin 2 → Fin 4) (k : Fin 2 → Momentum) :
    secondUnaryFastResponse z 1 (d := 0) γ k (fun i => bareFieldAt (plaquetteOffset i)) =
      ∑ e : PrintedPlaquetteRetained, printedPlaquetteFastPairWeight z e *
        ∏ i, fieldSymbol (γ i) (k i) (bareFieldAt (plaquetteOffset (e i).2)) := by
  rw [secondUnaryFastResponse_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp (printedPlaquette_fast_length e)
  have hne : (planeInternalSlots (⟨fun _ => 1, e, fun _ => (0, 0)⟩ : PlaneWickDatum 1 0)).isEmpty =
       false := by rw [hxy]; rfl
  simp only [parentOrderedSymbol, printedPlaquetteFastPairWeight, hne, Bool.false_eq_true, ite_false]

/-- The printed bare response has a signed physical anchor sum with the
retained test slots in their prescribed order. -/
theorem printedPlaquette_bareResponse_hasSum_anchors (D : InfraredShellData)
    (z : ℝ) (q : Probe 2 2) :
    HasSum (fun t : Position => ∑ e : PrintedPlaquetteRetained,
      printedPlaquetteFastPairWeight z e * ∏ i,
        let x := plaquetteOffset (e i).2 + t
        chartConstantSiteVector x (q.color i) *
          packetAt (q.packet i) (x - chartCellSite (q.color i) 0))
      (∑ γ : Fin 2 → Fin 4, torusPairing (preparedParentChargeProbe q γ)
        (fun k => secondUnaryFastResponse z 1 (d := 0) γ k (fun i => bareFieldAt (plaquetteOffset i)))) := by
  classical
  let V (e : PrintedPlaquetteRetained) (i : Fin 2) := bareFieldAt (plaquetteOffset (e i).2)
  let A := printedPlaquetteFastPairWeight z
  let Q (γ : Fin 2 → Fin 4) := preparedParentChargeProbe q γ
  have h (γ : Fin 2 → Fin 4) : HasSum
      (fun t => ∑ e : PrintedPlaquetteRetained, A e * preparedParentOrderedAnchorTest (Q γ) (V e) t)
      (torusPairing (Q γ)
        (fun k => secondUnaryFastResponse z 1 (d := 0) γ k (fun i => bareFieldAt (plaquetteOffset i)))) := by
    simp_rw [bareResponse_ordered]
    let f (e : PrintedPlaquetteRetained) (k : Fin 2 → Momentum) :=
      A e * ∏ i, fieldSymbol (γ i) (k i) (V e i)
    have hf (e : PrintedPlaquetteRetained) : Continuous (f e) :=
      (continuous_finsetProd _ fun i _ => (continuous_fieldSymbol _ _).comp (continuous_apply i)).const_mul _
    change HasSum _ (torusPairing (Q γ) (fun k => ∑ e, f e k))
    rw [torusPairing_finset_sum (Q γ) Finset.univ f (fun e _ => hf e)]
    refine hasSum_sum fun e _ => ?_
    exact (torusPairing_const_mul (Q γ) (A e) _).symm ▸
      (preparedParent_orderedAnchorTest_hasSum (Q γ) (V e)).mul_left (A e)
  refine (hasSum_sum (s := Finset.univ) fun γ _ => h γ).congr_fun fun t => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.mul_sum]
  apply congrArg (A e * ·)
  rw [preparedParent_orderedAnchor_chargeSum D (by decide)]
  exact Finset.prod_congr rfl fun i _ => (printedPreparedBareField_chargePacket D (by decide) q i _ t).symm

end TiltedIsing.Impl.Reference.GMT17Printed
