-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTranslatedRemainder
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondEndpointResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTranslatedRemainder
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Tactic

/-! # Integrating one inherited printed child before averaging its retained slots -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem secondTranslatedRemainderResponse_permute_of_slices (m : ℕ)
    (F : (Fin (2 * (m + 1)) → Leg) → ℂ)
    (hF : ∀ u (σ : Equiv.Perm (Fin (2 * (m + 1)))),
      F (u ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * F u)
    (hS : ∀ u j, Summable (translatedChildTerm F (secondRemainderTermWord m u j)))
    (hMixed : m = 0 → ∀ u, (u 0).2 ≠ (u 1).2 → HasSum (translatedChildTerm F u) 0)
    (u : Fin (2 * (m + 1)) → Leg) (σ : Equiv.Perm (Fin (2 * (m + 1)))) :
    secondTranslatedRemainderResponse m F (u ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * secondTranslatedRemainderResponse m F u := by
  rcases m with _ | _ | m
  · have hcase : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
    rcases hcase σ with rfl | rfl
    · simp
    by_cases hc : (u 0).2 = (u 1).2
    · have h := secondTranslatedQuadraticRemainderResponse_swap_of_diagonal_of_summable F hF u hc
        (fun j => hS u j.succ) (fun j => hS (u ∘ Equiv.swap (0 : Fin 2) 1) j.succ)
      simpa using h
    · have hc' : ((u ∘ Equiv.swap (0 : Fin 2) 1) 0).2 ≠
          ((u ∘ Equiv.swap (0 : Fin 2) 1) 1).2 := by
        simpa using (Ne.symm hc)
      rw [secondTranslatedQuadraticRemainderResponse_eq_zero_of_mixed F (hMixed rfl) _ hc',
        secondTranslatedQuadraticRemainderResponse_eq_zero_of_mixed F (hMixed rfl) _ hc, mul_zero]
  · exact secondTranslatedQuarticRemainderResponse_permute F hF u σ
  · unfold secondTranslatedRemainderResponse
    change (∑ _j : Fin 1, 1 * ∑' x, translatedChildTerm F (u ∘ σ) x) =
      _ * ∑ _j : Fin 1, 1 * ∑' x, translatedChildTerm F u x
    simpa only [Fin.sum_univ_one, one_mul] using translatedChildResponse_permute F hF u σ

/-- Extend the integrated signed response from point legs to the
finitely supported field slots of one printed child. -/
noncomputable def secondTranslatedRemainderMultilinear (m : ℕ)
    (F : (Fin (2 * (m + 1)) → Leg) → ℂ) :
    MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ :=
  ((MultilinearMap.fromDFinsuppEquiv (fun _ : Fin (2 * (m + 1)) => Leg) ℂ)
    (fun u => MultilinearMap.mkPiRing ℂ _ (secondTranslatedRemainderResponse m F u))).compLinearMap
      (fun _ => (finsuppLequivDFinsupp ℂ).toLinearMap)

/-- On point fields this extension gives the finite signed projection
sum with each term's relative translations already integrated. -/
theorem secondTranslatedRemainderMultilinear_at (m : ℕ) (F : (Fin (2 * (m + 1)) → Leg) → ℂ)
    (u : Fin (2 * (m + 1)) → Leg) :
    secondTranslatedRemainderMultilinear m F (fun i => planeFieldAt (u i)) =
      secondTranslatedRemainderResponse m F u := by
  change MultilinearMap.fromDFinsuppEquiv (fun _ : Fin (2 * (m + 1)) => Leg) ℂ
    (fun v => MultilinearMap.mkPiRing ℂ _ (secondTranslatedRemainderResponse m F v))
    (fun i => (Finsupp.single (u i) (1 : ℂ)).toDFinsupp) = _
  simp only [Finsupp.toDFinsupp_single, MultilinearMap.fromDFinsuppEquiv_single,
    MultilinearMap.mkPiRing_apply, Finset.prod_const_one, one_smul]

private theorem secondTranslatedRemainderMultilinear_permute_of_slices (m : ℕ)
    (F : (Fin (2 * (m + 1)) → Leg) → ℂ)
    (hF : ∀ u (σ : Equiv.Perm (Fin (2 * (m + 1)))),
      F (u ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * F u)
    (hS : ∀ u j, Summable (translatedChildTerm F (secondRemainderTermWord m u j)))
    (hMixed : m = 0 → ∀ u, (u 0).2 ≠ (u 1).2 → HasSum (translatedChildTerm F u) 0)
    (W : Fin (2 * (m + 1)) → PlaneField) (σ : Equiv.Perm (Fin (2 * (m + 1)))) :
    secondTranslatedRemainderMultilinear m F (W ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * secondTranslatedRemainderMultilinear m F W := by
  let L := secondTranslatedRemainderMultilinear m F
  let sign : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have h : L.domDomCongr σ = sign • L := by
    apply Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne)
    intro u
    change L (fun i => planeFieldAt (u (σ i))) = sign * L (fun i => planeFieldAt (u i))
    rw [show (fun i => planeFieldAt (u (σ i))) = (fun i => planeFieldAt ((u ∘ σ) i)) from rfl]
    exact (secondTranslatedRemainderMultilinear_at m F (u ∘ σ)).trans
      ((secondTranslatedRemainderResponse_permute_of_slices m F hF hS hMixed u σ).trans
        (congrArg (sign * ·) (secondTranslatedRemainderMultilinear_at m F u).symm))
  exact congrArg (fun M : MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ => M W) h

/-- Once the signed translation sums of the prepared child are available,
averaging the inherited top child's retained permutations gives the
coefficient with the original offset restored for each ordered selection.
Both top-shell factorials are those of the printed response. -/
theorem topFastChild_translatedRemainder_response_eq_of_slices (a : ℝ) {s m : ℕ}
    (endpoints : Fin (s + 1) → BareEndpoint) (p : ShellTree.Positions 0 ⟨s, endpoints⟩)
    (F : (Fin (2 * (m + 1)) → Leg) → ℂ)
    (hF : ∀ u (σ : Equiv.Perm (Fin (2 * (m + 1)))),
      F (u ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * F u)
    (hS : ∀ u j, Summable (translatedChildTerm F (secondRemainderTermWord m u j)))
    (hMixed : m = 0 → ∀ u, (u 0).2 ≠ (u 1).2 → HasSum (translatedChildTerm F u) 0) :
    let t := topPlacementEquiv endpoints p
    (topFastChildWords a endpoints p).response m (secondTranslatedRemainderMultilinear m F) =
      ∑ e : Fin (2 * (m + 1)) ↪ PlaneSlot (fun i => (endpoints i).degree),
        ∑ c : PlaneSlot (fun i => (endpoints i).degree) → Fin 4,
          let U : TopCanonicalPlacement m := ⟨⟨s, endpoints⟩, e, c, t⟩
          let word := (topContourPlacementDatum endpoints U.2).1.val
          let x := Fin.cases 0 t (e 0).1 + (endpoints (e 0).1).sites (e 0).2
          topPlacedCoefficient a U * (∏ i, fermiPhase (word i).2 x) *
            secondTranslatedRemainderResponse m F (translateResolvedWord word x) := by
  intro t
  have h := topFastChild_response_eq_endpointCoords a endpoints p
    (secondTranslatedRemainderMultilinear m F)
    (secondTranslatedRemainderMultilinear_permute_of_slices m F hF hS hMixed)
  simpa only [secondTranslatedRemainderMultilinear_at] using h

end TiltedIsing.Impl.Reference.GMT17Printed
