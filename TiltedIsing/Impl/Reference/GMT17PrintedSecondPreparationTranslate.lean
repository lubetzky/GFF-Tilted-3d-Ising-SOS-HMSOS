-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedChildTranslation
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTopChildTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedChildTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondEndpointResponse
import TiltedIsing.Impl.Reference.GMT17PrintedSecondProjectionTranslate
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Tactic

/-! # Commuting the phased endpoint translation with the printed remainder -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private noncomputable def remainderMultilinear (m : ℕ)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ) :
    MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ :=
  ((MultilinearMap.fromDFinsuppEquiv (fun _ : Fin (2 * (m + 1)) => Leg) ℂ)
    (fun u => MultilinearMap.mkPiRing ℂ _ (∑ j : Fin (secondRemainderTermCount m),
      secondRemainderTermWeight m u j * R (fun b => planeFieldAt (secondRemainderTermWord m u j b))))).compLinearMap
        (fun _ => (finsuppLequivDFinsupp ℂ).toLinearMap)

private theorem remainderMultilinear_at (m : ℕ)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ)
    (u : Fin (2 * (m + 1)) → Leg) :
    remainderMultilinear m R (fun i => planeFieldAt (u i)) =
      ∑ j : Fin (secondRemainderTermCount m),
        secondRemainderTermWeight m u j * R (fun b => planeFieldAt (secondRemainderTermWord m u j b)) := by
  change MultilinearMap.fromDFinsuppEquiv (fun _ : Fin (2 * (m + 1)) => Leg) ℂ
    (fun v => MultilinearMap.mkPiRing ℂ _ (∑ j : Fin (secondRemainderTermCount m),
      secondRemainderTermWeight m v j * R (fun b => planeFieldAt (secondRemainderTermWord m v j b))))
    (fun i => (Finsupp.single (u i) (1 : ℂ)).toDFinsupp) = _
  simp only [Finsupp.toDFinsupp_single, MultilinearMap.fromDFinsuppEquiv_single,
    MultilinearMap.mkPiRing_apply, Finset.prod_const_one, one_smul]

private theorem prepareWord_response_eq_remainderMultilinear (z : ℝ) {m : ℕ}
    (M : PlaneGroupedMonomial m)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ) :
    (prepareWord z ⟨m, M⟩).response m R = (rescaleEven z m * M.weight) * remainderMultilinear m R M.field := by
  rw [prepareWord_response_eq_resolved_points, fieldMultilinear_eq_sum_at (remainderMultilinear m R)]
  simp only [remainderMultilinear_at]

private theorem secondRemainderTermWeight_zero_translate
    (u : Fin 2 → Leg) (j : Fin 6) (x : Position) :
    secondRemainderTermWeight 0 (translateResolvedWord u x) j =
      secondRemainderTermWeight 0 u j := by
  simp only [secondRemainderTermWeight, secondStencilWeight_translate]

private theorem secondRemainderTermWeight_translate (m : ℕ)
    (u : Fin (2 * (m + 1)) → Leg) (j : Fin (secondRemainderTermCount m)) (x : Position) :
    secondRemainderTermWeight m (translateResolvedWord u x) j =
      secondRemainderTermWeight m u j := by
  rcases m with _ | _ | m
  · exact secondRemainderTermWeight_zero_translate u j x
  · rfl
  · rfl

private theorem remainderMultilinear_translate (m : ℕ)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ) (x : Position) :
    (remainderMultilinear m R).compLinearMap (fun _ => printedFieldTranslate x) =
      remainderMultilinear m (R.compLinearMap (fun _ => printedFieldTranslate x)) := by
  apply Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne)
  intro u
  let T := printedFieldTranslate x
  let Φ := ∏ i, fermiPhase (u i).2 x
  let W (j : Fin (secondRemainderTermCount m)) := secondRemainderTermWord m u j
  let R' := R.compLinearMap (fun _ => T)
  change remainderMultilinear m R (fun i => T (planeFieldAt (u i))) =
    remainderMultilinear m R' (fun i => planeFieldAt (u i))
  have hT (v : Fin (2 * (m + 1)) → Leg) :
      (fun i => T (planeFieldAt (v i))) =
        fun i => fermiPhase (v i).2 x • planeFieldAt (translateResolvedWord v x i) := by
    funext i
    exact printedFieldTranslate_at x (v i)
  rw [hT u, (remainderMultilinear m R).map_smul_univ, smul_eq_mul,
    remainderMultilinear_at, remainderMultilinear_at, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hR : R' (fun i => planeFieldAt (W j i)) =
      Φ * R (fun i => planeFieldAt (translateResolvedWord (W j) x i)) := by
    change R (fun i => T (planeFieldAt (W j i))) = _
    rw [hT, R.map_smul_univ, smul_eq_mul]
    rw [show (∏ i, fermiPhase (W j i).2 x) = Φ from secondRemainderTerm_translationPhase m u j x]
  rw [secondRemainderTermWeight_translate, secondRemainderTermWord_translate]
  change Φ * (_ * R (fun i => planeFieldAt (translateResolvedWord (W j) x i))) = _ * R' _
  rw [hR]
  ring

/-- At any fixed parent placement, translating a printed incoming word
before preparing it is equivalent to translating every resulting field
with its Fermi phase inside the signed parent response. -/
theorem prepareWord_translate_response (z : ℝ) {m : ℕ} (M : PlaneGroupedMonomial m)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ) (x : Position) :
    (prepareWord z (translatePrintedWord x ⟨m, M⟩)).response m R =
      (prepareWord z ⟨m, M⟩).response m (R.compLinearMap (fun _ => printedFieldTranslate x)) := by
  let T := printedFieldTranslate x
  let N : PlaneGroupedMonomial m := ⟨M.weight, fun i => T (M.field i)⟩
  let A := rescaleEven z m * M.weight
  change (prepareWord z ⟨m, N⟩).response m R =
    (prepareWord z ⟨m, M⟩).response m (R.compLinearMap (fun _ => T))
  rw [prepareWord_response_eq_remainderMultilinear, prepareWord_response_eq_remainderMultilinear]
  change A * ((remainderMultilinear m R).compLinearMap (fun _ => T)) M.field = _
  rw [remainderMultilinear_translate]

end TiltedIsing.Impl.Reference.GMT17Printed
