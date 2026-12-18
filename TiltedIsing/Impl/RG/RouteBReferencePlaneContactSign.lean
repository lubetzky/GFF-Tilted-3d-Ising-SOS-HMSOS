-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneDatumAlternated
public import TiltedIsing.Impl.Reference.PositionShellContacts
public import TiltedIsing.Impl.Reference.W4MarkedMarginal
import all TiltedIsing.Impl.Reference.PlaneQuarticLocalSum

/-! # The retained ordered pair in the Route B contact comparison -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The black-then-white lattice pair reverses the native contact colours.
At zero momentum its plane symbol therefore reads the negative of the
native contact, for either chirality. The source marginal keeps the mass. -/
theorem routeB_planeOutputTerm_diagonal_zero_eq_neg_contact
    (D : AdaptedInfraredCutoffData) (i : Fin 2)
    (β : Fin 2 → Bool × Bool) (dirs : Fin 2 → List (Fin 2))
    (U : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure (U.map (fermionRestrict 2 1)).variation]
    (trim : NativePositionTrim 2 1 dirs) :
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    planeOutputTerm D β (U.map (fermionRestrict 2 1)) dirs ![jetBlackLabel i, jetWhiteLabel i] 0 =
      -nativePositionContactAmplitude (m := 1) trim nativePositionTrimGeometryP β 1 U
        (nativePositionLocalPairColors (decide (w = 1))) := by
  classical
  intro w
  let pair := nativePositionLocalPairColors (decide (w = 1))
  let a : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel i]
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hcol (k : Fin 2) : planeColourOfLabel D (a k) = pair (τ k) := by
    fin_cases k <;>
      simp [a, pair, τ, w, nativePositionLocalPairColors, planeColourOfLabel_black, planeColourOfLabel_white]
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ τ := by decide
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, τ} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hne, Fintype.card_perm, Fintype.card_fin, Nat.factorial_two]
  have hMass : (U.map (fermionRestrict 2 1)) Set.univ = U Set.univ := by
    rw [VectorMeasure.map_apply _ (measurable_fermionRestrict 2 1) MeasurableSet.univ, Set.preimage_univ]
  have hId : (∀ k, pair (τ k) = β k) ↔ β ∘ τ = pair := by
    constructor
    · intro h
      funext k
      simpa [τ] using (h (τ k)).symm
    · intro h k
      simpa [τ, Function.comp_def] using (congrFun h (τ k)).symm
  have hSwap : (∀ k, pair (τ (τ k)) = β k) ↔ β = pair := by
    have ht (k : Fin 2) : τ (τ k) = k := by fin_cases k <;> decide
    simp only [ht]
    exact ⟨fun h => (funext h).symm, fun h k => (congrFun h k).symm⟩
  have hRead :
      planeOutputTerm D β (U.map (fermionRestrict 2 1)) dirs a 0 =
        (if β ∘ τ = pair then (if ordinaryJetOrder dirs = 0 then U Set.univ else 0) else 0) -
        (if β = pair then (if ordinaryJetOrder dirs = 0 then U Set.univ else 0) else 0) := by
    unfold planeOutputTerm
    rw [huniv, Finset.sum_pair hne]
    simp only [planeColourLeaf, hcol, Pi.zero_apply, Equiv.Perm.one_apply, hId, hSwap]
    simp_rw [planeLatticeLeaf_at_zero]
    rw [Equiv.Perm.sign_one, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    simp [hMass, τ, sub_eq_add_neg, mul_ite]
    split <;> (try split) <;> simp_all
  change planeOutputTerm D β (U.map (fermionRestrict 2 1)) dirs a 0 = _
  rw [hRead]
  cases trim with
  | keep h =>
    have hn : ordinaryJetOrder dirs ≠ 0 := by omega
    simp [hn, nativePositionContactAmplitude, NativePositionTrim.contactAmplitudes]
  | quadratic _ h _ => contradiction
  | slope _ h _ => contradiction
  | quartic _ h _ => contradiction
  | marked _ _ h =>
    have hOrdered : ¬ (nativePositionLocalColorIndex (pair 1) < nativePositionLocalColorIndex (pair 0)
        ∨ ([] : List (Fin 2)) ≠ [] ∨ (pair 0 = pair 1 ∧ ([] : List (Fin 2)) = [])) := by
      cases hχ : decide (w = 1) <;>
        simp [pair, hχ, nativePositionLocalColorIndex, nativePositionLocalPairColors]
    have hExcl : ¬ (β = pair ∧ β ∘ τ = pair) := by
      rintro ⟨rfl,he⟩
      have hh := congrArg Prod.snd (congrFun he (0 : Fin 2))
      simp [pair, τ, nativePositionLocalPairColors] at hh
    change _ = -nativePositionContactAmplitude (m := 1) (.marked _ _ h)
      nativePositionTrimGeometryP β 1 U pair
    simp only [h, ite_true, nativePositionContactAmplitude]
    rw [dite_eq_left (show 2 = nativePositionLocalWordLabels.degree 1 pair from rfl)]
    simp only [inv_one, one_pow, one_mul, NativePositionTrim.contactAmplitudes,
      nativePositionTrimFirstContact, nativePositionTrimGeometryP, AddMonoidHom.id_apply,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    change _ = -(nativePositionQuadraticContactSign β pair (fun _ => []) (fun _ => []) * U Set.univ)
    unfold nativePositionQuadraticContactSign
    rw [ite_eq_right hOrdered]
    change _ = -((if β = pair then 1 else if β ∘ τ = pair then -1 else 0) * U Set.univ)
    by_cases hβ : β = pair
    · have hs : ¬ β ∘ τ = pair := fun hs => hExcl ⟨hβ,hs⟩
      subst β
      simp [hs]
    · by_cases hs : β ∘ τ = pair <;> simp [hβ,hs]

end TiltedIsing.Impl.Reference.Packet7R1
