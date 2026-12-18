-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceQuadraticContactTests
public import TiltedIsing.Impl.RG.RouteBReferenceConservedLocalCarry
import all TiltedIsing.Impl.Reference.PositionPlaneOrdinaryContactCharge
import all TiltedIsing.Impl.Reference.PositionQuadraticTaylorContact

/-! # Signed quadratic contacts of the ordinary pairless carry -/

public section

open MeasureTheory Set
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

local notation "QuadLabel" => (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2)
local notation "pair" => nativePositionLocalPairColors

private theorem quadraticContact_zero_off_canonical {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (D : AdaptedInfraredCutoffData) (trim : NativePositionTrim f 0 dirs)
    (β : Fin f → Bool × Bool) (A : VM f 0) (l : QuadLabel)
    (h : PlaneFlavourNeutral D β ∨ A = 0)
    (hoff : ¬ ∃ (χ : Bool) (a : Option (Fin 2)), l = (pair χ,a.map fun b => (1,b))) :
    nativePositionContactAmplitude (m := 0) trim nativePositionTrimGeometryP β 1 A (.inl l) = 0 := by
  obtain ⟨γ,s⟩ := l
  by_cases hNeutral : PlaneFlavourNeutral D γ
  · obtain hc | hr := nativePositionNeutralQuadraticColors_canonical_or_reversed D γ hNeutral
    · cases s with
      | none => exact (hoff ⟨_,none,Prod.ext hc rfl⟩).elim
      | some fa =>
        obtain ⟨f,a⟩ := fa
        fin_cases f
        · apply quadraticContactAmplitude_eq_zero_of_noncanonical
          exact Or.inr (Or.inl (by simp [nativePositionQuadraticContactDirs]))
        · exact (hoff ⟨_,some a,Prod.ext hc rfl⟩).elim
    · exact quadraticContactAmplitude_eq_zero_of_noncanonical _ _ _ _ _ γ s (Or.inl hr)
  · exact quadraticContactAmplitudeP_eq_zero_of_charge trim D β 1 A γ s h hNeutral

/-- The pairless grouped and native carry series have identical signed
sums on each quadratic label. Conserved tests recover the bare and both
slope contacts before any outgoing normalization. -/
theorem packet9RouteB_quadraticCarry_have_common_contact_sums
    {I : Fin 2 → Type} [Countable (I 0)] (L : NativePositionWordLabels I)
    (Y : NativePositionWords L) (hd : ∀ t k, (L.directions 0 t k).length ≤ 2)
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    (R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ) :
    let Q := Σ r, FiniteWindowGroupedCutIndex r
    let K (q : Q) := finiteWindowGroupedCut q.2.1 q.2.2
    let A (q : Q) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryP D g j) U q.2
    let B := {q : Q // ¬ 0 < (K q).pairs}
    let tag := nativePositionGroupedWordIndex L hd
    let x (q : SelectedScalarInputWord) (t : {t // tag t = q}) : VM q.1.val 0 :=
      cast (congrArg (fun q : SelectedScalarInputWord => VM q.1.val 0) t.property) (Y 0 t.val)
    (∀ q, PlaneFlavourNeutral D (K q).colors ∨ A q = 0) →
    (∀ q k l, Integrable (fun x : Pos (K q).degree 0 => ‖x k - x l‖) (A q).variation) →
    (∀ t, PlaneFlavourNeutral D (L.colors 0 t) ∨ Y 0 t = 0) →
    (∀ t k l, Integrable (fun x : Pos (L.degree 0 t) 0 => ‖x k - x l‖) (Y 0 t).variation) →
    (∀ q, (∑' t, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(x q t).variation) < ⊤) →
    (∀ q E, MeasurableSet E → HasSum (fun t => x q t E) (U q.1.val 0 q.2 Fin.elim0 E)) →
    (∀ (β : ReceiverLegs 2) a b, Integrable (fun x => ‖x a - x b‖) (U 2 0 β Fin.elim0).variation) →
    ∀ l : QuadLabel, ∃ z,
      HasSum (fun q : B => finiteWindowGroupedPlaneOrdinaryContact D (nativeStepRatio D g j)
        1 j U (.inl l) q.val) z ∧
      HasSum (fun t : I 0 => nativePositionContactAmplitude (nativePositionCarryTrim L t)
        nativePositionTrimGeometryP (L.colors 0 t) 1 (Y 0 t) (.inl l)) z := by
  classical
  intro Q K A B tag x hNeutral hm hYN hYM hMass hSet hU l
  let z := nativeStepRatio D g j
  let c (q : B) (l : QuadLabel) := finiteWindowGroupedPlaneOrdinaryContact D z 1 j U (.inl l) q.val
  let e (t : I 0) (l : QuadLabel) := nativePositionContactAmplitude (nativePositionCarryTrim L t)
    nativePositionTrimGeometryP (L.colors 0 t) 1 (Y 0 t) (.inl l)
  have hTrim (q : B) (l : QuadLabel) :
      c q l = nativePositionContactAmplitude (m := 0)
        ((K q.val).trim (fun k => selectedPlaneDirections ∘ (q.val.2.1 k).2)
          (nativePositionSourceDegree_le 0)) nativePositionTrimGeometryP
        (K q.val).colors 1 (A q.val) (.inl l) := rfl
  have hOff (q : B) (h : (K q.val).degree ≠ 2) (l : QuadLabel) : c q l = 0 := by
    rw [hTrim]
    unfold nativePositionContactAmplitude
    exact dite_eq_right h
  have hGroupTest (α : Fin 2 → Bool × Bool) (μ : Slots 2 0 → Plane) (hμ : ∑ k, μ k = 0) :
      HasSum (fun q : B => ∑ l, c q l * packet9RouteB_quadraticContactTest D α μ l)
        (receiverLocalAction D U Fin.elim0 α μ) := by
    let A₂ := {q : Q // (K q).degree = 2}
    let incl : {q : A₂ // ¬ 0 < (K q.val).pairs} → B := fun q => ⟨q.val.val,q.property⟩
    have hi : Function.Injective incl := by
      intro a b h
      exact Subtype.ext (Subtype.ext (congrArg (fun q : B => q.val) h))
    refine (Function.Injective.hasSum_iff hi (fun q hq => ?_)).mp ?_
    · have hn : (K q.val).degree ≠ 2 := fun h => hq ⟨⟨⟨q.val,h⟩,q.property⟩,Subtype.ext rfl⟩
      exact Finset.sum_eq_zero fun l _ => by rw [hOff q hn l, zero_mul]
    · refine (packet9RouteB_generatedPairlessLocal_hasSum D g j U (f := 2)
          even_two (by decide) α μ hμ hU).congr_fun fun q => ?_
      exact (packet9RouteB_ordinaryCutLocal_eq_quadraticContacts D g j U q.val.val q.val.property
        α μ hμ (hNeutral q.val.val) (hm q.val.val)).symm
  have hNativeTest (α : Fin 2 → Bool × Bool) (μ : Slots 2 0 → Plane) (hμ : ∑ k, μ k = 0) :
      HasSum (fun t : I 0 => ∑ l, e t l * packet9RouteB_quadraticContactTest D α μ l)
        (receiverLocalAction D U Fin.elim0 α μ) := by
    refine (packet9RouteB_nativeCarryLocal_hasSum L Y hd D U (f := 2)
      even_two (by decide) α μ R κ hR hκ hMass hSet).congr_fun fun t => ?_
    exact (packet9RouteB_retainedCutLocal_eq_quadraticContacts D α μ hμ (tag t).2 (Y 0 t)
      (nativePositionCarryTrim L t) (hYN t) (hYM t)).symm
  by_cases hl : ∃ (χ : Bool) (a : Option (Fin 2)), l = (pair χ,a.map fun b => (1,b))
  · obtain ⟨χ,a,rfl⟩ := hl
    have hRev : nativePositionLocalColorIndex ((pair χ ∘ Equiv.swap 0 1) 1) <
        nativePositionLocalColorIndex ((pair χ ∘ Equiv.swap 0 1) 0) := by
      cases χ <;> decide
    have hFirst (a : Fin 2) : nativePositionQuadraticContactDirs (some (0,a)) 0 ≠ [] := by
      simp [nativePositionQuadraticContactDirs]
    refine packet9RouteB_quadraticContacts_have_common_sums_of_tests D χ c e
      (receiverLocalAction D U Fin.elim0 (pair χ)) ?_ ?_ ?_ ?_ (hGroupTest (pair χ)) (hNativeTest (pair χ)) a
    · intro q s
      rw [hTrim]
      exact quadraticContactAmplitude_eq_zero_of_noncanonical _ _ _ _ _ _ _ (Or.inl hRev)
    · intro q a
      rw [hTrim]
      exact quadraticContactAmplitude_eq_zero_of_noncanonical _ _ _ _ _ _ _ (Or.inr (Or.inl (hFirst a)))
    · intro t s
      exact quadraticContactAmplitude_eq_zero_of_noncanonical _ _ _ _ _ _ _ (Or.inl hRev)
    · intro t a
      exact quadraticContactAmplitude_eq_zero_of_noncanonical _ _ _ _ _ _ _ (Or.inr (Or.inl (hFirst a)))
  · refine ⟨0, ?_, ?_⟩
    · refine hasSum_zero.congr_fun fun q => ?_
      change c q l = 0
      rw [hTrim]
      exact quadraticContact_zero_off_canonical D _ _ _ l (hNeutral q.val) hl
    · exact hasSum_zero.congr_fun fun t =>
        quadraticContact_zero_off_canonical D _ _ _ l (hYN t) hl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
