-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondJointPointExpansion
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondJointPrintedChildren
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedChildTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparationTranslate
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondInheritedChildSum
import Mathlib.Tactic

/-! # The bare carry and local endpoint as printed source terms -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem secondChildPointTestLinear_indicator (m : ℕ) (u : SecondChildPointWord m)
    (A : SecondChildPointWords m) :
    secondChildPointTestLinear (fun v => if v = u then (1 : ℂ) else 0) A = A u := by
  classical
  have h : secondChildPointTestLinear (fun v => if v = u then (1 : ℂ) else 0) =
      Finsupp.lapply u := by
    apply (Finsupp.basisSingleOne (R := ℂ) (ι := SecondChildPointWord m)).ext
    intro v
    change secondChildPointTestLinear (fun v => if v = u then (1 : ℂ) else 0)
      (Finsupp.single v 1) = Finsupp.single v (1 : ℂ) u
    simp only [secondChildPointTestLinear_single, one_mul, Finsupp.single_apply, eq_comm]
  exact DFunLike.congr_fun h A

private theorem secondBareCarryWord_site (m : ℕ) (t : Fin (secondBareEndpointCount m))
    (c : Fin (2 * (m + 1)) → Fin 4) (j : Fin (2 * (m + 1))) :
    secondBareCarryWord m t c j =
      (((secondBareEndpoint m t).property ▸ (secondBareEndpoint m t).val.sites) j, c j) := by
  rcases m with _ | _ | m
  · exact Fin.elim0 t
  · rfl
  · rfl

/-- The bare all-slow carry, once prepared, is exactly the sum of the
resolved bare source words with the same endpoint and all Majorana
color and remainder choices. -/
theorem secondPreparedBarePointCoefficients_eq (a w z : ℝ) (m : ℕ)
    (t : Fin (secondBareEndpointCount m)) :
    secondTreeWordsPointCoefficients m
      (((secondBareEndpoint m t).val.words a 0).flatMap (prepareWord z)) =
      ∑ c : Fin (2 * (m + 1)) → Fin 4,
        ∑ j : Fin (secondRemainderTermCount m),
          let src : SecondCompleteChildIndex m := .inl ((t, c), j)
          Finsupp.single (secondCompletePrintedChildWord m src)
            (secondCompletePrintedChildCoefficient a w z m src) := by
  classical
  let E := (secondBareEndpoint m t).val
  have hE : E.degree = m := (secondBareEndpoint m t).property
  let site : Fin (2 * (m + 1)) → Position := hE ▸ E.sites
  let M : PlaneGroupedMonomial m := ⟨E.activity a, fun i => bareFieldAt (site i)⟩
  have hW : E.words a 0 = [⟨m, M⟩] := by
    unfold BareEndpoint.words
    simp only [zero_add]
    have hh (K : BareEndpoint) (j : ℕ) (h : K.degree = j) :
        ([⟨K.degree, ⟨K.activity a, fun i => bareFieldAt (K.sites i)⟩⟩] : TreeWords) =
          [⟨j, ⟨K.activity a, fun i => bareFieldAt ((h ▸ K.sites) i)⟩⟩] := by
      subst j
      rfl
    exact hh E m hE
  rw [hW]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  change secondTreeWordsPointCoefficients m (prepareWord z ⟨m, M⟩) = _
  apply Finsupp.ext
  intro u
  let f : SecondChildPointWord m → ℂ := fun v => if v = u then 1 else 0
  let R := secondChildTranslationMultilinear m f 0
  have hR (v : SecondChildPointWord m) : R (fun j => planeFieldAt (v j)) = f v := by
    rw [show R (fun j => planeFieldAt (v j)) = translatedChildTerm f v 0 from
      secondChildTranslationMultilinear_at m f v 0]
    have hzero (i : Fin (2 * (m + 1))) : fermiPhase (v i).2 (0 : Position) = 1 := by
      simp [fermiPhase, positionCharacter]
    simp only [translatedChildTerm, hzero, Finset.prod_const_one, one_mul]
    congr 1
    funext i
    exact Prod.ext (add_zero _) rfl
  rw [← secondChildPointTestLinear_indicator m u, ← secondChildPointTestLinear_indicator m u]
  change secondChildPointTestLinear f _ = secondChildPointTestLinear f _
  rw [secondTreeWordsPointCoefficients_response m _ f R hR,
    prepareWord_response_eq_remainderMultilinear z M R]
  have hfields : M.field = fun i => ∑ c : Fin 4,
      (fermiPrefactor c * fermiPhase c (site i)) • planeFieldAt (site i, c) := rfl
  simp only [hfields, MultilinearMap.map_sum, MultilinearMap.map_smul_univ, smul_eq_mul,
    remainderMultilinear_at, hR, map_sum, secondChildPointTestLinear_single, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  have hsite : (fun i => (site i, c i)) = secondBareCarryWord m t c :=
    (funext (secondBareCarryWord_site m t c)).symm
  rw [hsite]
  apply Finset.sum_congr rfl
  intro j _
  let src : SecondCompleteChildIndex m := .inl ((t, c), j)
  have hword (v : SecondChildPointWord m) : translateResolvedWord v 0 = v := by
    funext i
    exact Prod.ext (add_zero _) rfl
  have hpt : secondCompletePrintedChildWord m src =
      secondRemainderTermWord m (secondBareCarryWord m t c) j :=
    hword _
  have hp : (∏ i, fermiPhase (secondCompleteChildWord m src i).2
      (secondCompletePrintedChildOffset m src)) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    change fermiPhase _ (0 : Position) = 1
    simp [fermiPhase, positionCharacter]
  rw [hpt, secondCompletePrintedChildCoefficient, hp, mul_one]
  have hs (i : Fin (2 * (m + 1))) : site i = (secondBareCarryWord m t c i).1 :=
    (congrArg Prod.fst (congrFun hsite i))
  simp only [M, hs, secondCompleteChildCoefficient, Sum.elim_inl, secondBareRemainderCoefficient,
    secondBareCarryCoefficient]
  ring

/-- The finite bare endpoint list enumerates each endpoint exactly once
at its own positive even degree. -/
theorem secondBareEndpoint_bijective (m : ℕ) : Function.Bijective (secondBareEndpoint m) := by
  constructor
  · rcases m with _ | _ | m
    · intro i
      exact Fin.elim0 i
    · intro i j _
      exact (Fin.eq_zero (i : Fin 1)).trans (Fin.eq_zero (j : Fin 1)).symm
    · intro i j h
      have hb := congrArg Subtype.val h
      fin_cases i <;> fin_cases j <;> first | rfl | cases hb
  · intro ⟨e, he⟩
    cases e with
    | plaquette =>
      change 1 = m at he
      subst m
      exact ⟨⟨0, by simp [secondBareEndpointCount]⟩, rfl⟩
    | contour b k =>
      change k + 2 = m at he
      subst m
      cases b
      · exact ⟨⟨0, by simp [secondBareEndpointCount]⟩, rfl⟩
      · exact ⟨⟨1, by simp [secondBareEndpointCount]⟩, rfl⟩

/-- The already normalized local quartic is a single point word in
degree four. No normalization factor is applied at this endpoint. -/
theorem secondLocalPointCoefficients_eq (a w z : ℝ) (m : ℕ) :
    secondTreeWordsPointCoefficients m (localWord w 0) =
      ∑ t : PLift (m = 1),
        let src : SecondCompleteChildIndex m := .inr (.inr t)
        Finsupp.single (secondCompletePrintedChildWord m src)
          (secondCompletePrintedChildCoefficient a w z m src) := by
  classical
  by_cases hm : m = 1
  · subst m
    let t : PLift (1 = 1) := ⟨rfl⟩
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _) (fun j _ hj => (hj (Subsingleton.elim j t)).elim)]
    let U : Fin 4 → Leg := fun i => (0, i)
    change (∑ u ∈ Fintype.piFinset (fun j => (planeFieldAt (U j)).support),
      Finsupp.single u ((w : ℂ) * ∏ j, planeFieldAt (U j) (u j))) + 0 =
      Finsupp.single (secondCompletePrintedChildWord 1 (.inr (.inr t)))
        (secondCompletePrintedChildCoefficient a w z 1 (.inr (.inr t)))
    have hs (j : Fin 4) : (planeFieldAt (U j)).support = {U j} :=
      Finsupp.support_single _ one_ne_zero
    simp only [hs, Fintype.piFinset_singleton, Finset.sum_singleton, add_zero]
    have hu : secondCompletePrintedChildWord 1 (.inr (.inr t)) = U := by
      funext j
      exact Prod.ext (zero_add _) rfl
    have hw : secondCompletePrintedChildCoefficient a w z 1 (.inr (.inr t)) = (w : ℂ) := by
      change (w : ℂ) * (∏ j : Fin 4, fermiPhase j (0 : Position)) = w
      rw [fermiPhase_product, mul_one]
    have ha (j : Fin 4) : planeFieldAt (U j) (U j) = 1 := by
      exact Finsupp.single_eq_same
    have hprod : (∏ j : Fin 4, planeFieldAt (U j) (U j)) = 1 :=
      Finset.prod_eq_one fun j _ => ha j
    rw [hprod, mul_one, hu, hw]
  · have h : IsEmpty (PLift (m = 1)) := ⟨fun t => hm t.down⟩
    letI hEmpty : IsEmpty (PLift (m = 1)) := h
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    simp only [secondTreeWordsPointCoefficients, localWord, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, dite_eq_right (Ne.symm hm), add_zero]

end TiltedIsing.Impl.Reference.GMT17Printed
