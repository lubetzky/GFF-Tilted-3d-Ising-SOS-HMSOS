-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMarkedReceivingContacts
import TiltedIsing.Impl.Reference.PositionShellWithContacts
import TiltedIsing.Impl.Reference.W4MarkedUntrimmedParts
import TiltedIsing.Impl.RG.JetKernelClassOperations
import Mathlib.Tactic

/-! # Restoring the signed quadratic contact in the native receiving rows -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open Classical MeasureTheory TiltedIsing.Impl.RG TiltedIsing.Impl.RG

private theorem hasSum_insert_finite_contacts {A B C : Type*} [Fintype B]
    (E : A ⊕ B ≃ C) (f₀ f : C → ℂ) (S : ℂ)
    (hZero : HasSum f₀ S) (hOff : ∀ b, f₀ (E (.inr b)) = 0)
    (hOn : ∀ a, f₀ (E (.inl a)) = f (E (.inl a))) :
    HasSum f (S + ∑ b, f (E (.inr b))) := by
  let e := fun a => E (.inl a)
  have he : Function.Injective e := E.injective.comp Sum.inl_injective
  have hNoContact : ∀ c ∉ Set.range e, f₀ c = 0 := by
    intro c hc
    obtain ⟨z, rfl⟩ := E.surjective c
    rcases z with z | z
    · exact (hc ⟨z, rfl⟩).elim
    · exact hOff z
  have hCore := (Function.Injective.hasSum_iff he hNoContact).mpr hZero
  have hLocal := hasSum_fintype (fun b => f (E (.inr b)))
  exact E.hasSum_iff.mp (HasSum.sum (hCore.congr_fun (fun a => (hOn a).symm)) hLocal)

private theorem markedShellRows_hasSum_insert_contacts
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
    (pc : ∀ m, NativePositionLocalLabel m → ℂ) (c : ℂ)
    (N : ℕ) (β : Fin N → Fin 4) (p : Fin N → ℝ × ℝ) (S : ℂ) :
    let next := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let read (ampl : ∀ m, NativePositionLocalLabel m → ℂ) (l : NativePositionShellLabel labels
        (C := NativePositionLocalLabel) 1) :=
      c * planeLabelTerm D (next.degree 1) (next.colors 1) (next.directions 1)
        (markedPush (next.degree 1) (nativePositionShellRowsP labels nativePositionLocalWordLabels
          D g j U ampl 1)) N l β p
    HasSum (read (fun _ _ => 0)) S →
    HasSum (read pc) (S + ∑ l : NativePositionLocalLabel 1, read pc (.contact l)) := by
  classical
  intro next read hZero
  let E := nativePositionMarkedShellEquiv labels (C := NativePositionLocalLabel)
  have hOff (l : NativePositionLocalLabel 1) : read (fun _ _ => 0) (E (.inr l)) = 0 := by
    have h := planeLabelTerm_marked_contact labels nativePositionLocalWordLabels D g j U
      (fun _ _ => 0) (fun _ => rfl) N β p l
    exact (congrArg (c * ·) h).trans (mul_zero c)
  have hOn (l : MarkedTrimLabel (nativePositionMarkedUntrimmedDegree labels)
      (nativePositionMarkedUntrimmedDirections labels) (nativePositionMarkedUntrimmedTrim labels)) :
      read (fun _ _ => 0) (E (.inl l)) = read pc (E (.inl l)) := by
    rcases l with ⟨(l | ⟨⟨r,t⟩, ⟨K,h⟩⟩), b⟩
    · exact congrArg (c * ·) ((planeLabelTerm_marked_carry labels nativePositionLocalWordLabels
        D g j U (fun _ _ => 0) N β p l b).trans
        (planeLabelTerm_marked_carry labels nativePositionLocalWordLabels D g j U pc N β p l b).symm)
    · exact congrArg (c * ·) ((planeLabelTerm_marked_wick labels nativePositionLocalWordLabels
        D g j U (fun _ _ => 0) N β p r t K h b).trans
        (planeLabelTerm_marked_wick labels nativePositionLocalWordLabels D g j U pc N β p r t K h b).symm)
  exact hasSum_insert_finite_contacts E (read (fun _ _ => 0)) (read pc) S hZero hOff hOn

/-- Reinsert the actual signed marked contacts into the native row
sum on conserving tests. The result recovers the untrimmed symbol. -/
theorem routeB_markedShellRows_hasSum_of_trimmed_and_nativeContacts
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
    (K : JetKernel D.shell.p) (q : ℤˣ → ℂ) (pc : ∀ m, NativePositionLocalLabel m → ℂ)
    (hpc : ∀ l, (packet7C3SeedPhysicalFactor D 2 : ℂ) * pc 1 l =
      (if l = nativePositionLocalPairColors true then q 1 else 0) +
      (if l = nativePositionLocalPairColors false then q (-1) else 0))
    (hQ : ∀ w, K.symbol 1 (fun l : Fin 2 => packet7C3SeedJetLabel D w (decide (l = 1))) 0 = q w)
    (n : ℕ) (β : Fin (n+2) → Fin 4) (p : Fin (n+2) → ℝ × ℝ)
    (hβ : n = 0 → ∑ l, referenceFlavorCharge (β l) = 0) :
    let next := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let c := (packet7C3SeedPhysicalFactor D (n+2) : ℂ)
    let read (ampl : ∀ m, NativePositionLocalLabel m → ℂ) (l : NativePositionShellLabel labels
        (C := NativePositionLocalLabel) 1) :=
      c * planeLabelTerm D (next.degree 1) (next.colors 1) (next.directions 1)
        (markedPush (next.degree 1) (nativePositionShellRowsP labels nativePositionLocalWordLabels
          D g j U ampl 1)) (n+2) l β p
    HasSum (read (fun _ _ => 0))
      (K.symbol (n+1) β p - if n = 0 then K.symbol (n+1) β 0 else 0) →
    HasSum (read pc) (K.symbol (n+1) β p) := by
  classical
  intro next c read hZero
  have hSum := markedShellRows_hasSum_insert_contacts D g j labels U pc c (n+2) β p _ hZero
  have hLocal : (∑ l : NativePositionLocalLabel 1, read pc (.contact l)) =
      if n = 0 then K.symbol (n+1) β 0 else 0 := by
    by_cases hn : n = 0
    · subst n
      rw [if_pos rfl]
      have hp := routeB_planeMarkedContact_sum_two_of_nativeUnits D K q pc hpc hQ β (hβ rfl) p
      rw [Finset.mul_sum] at hp
      exact hp
    · rw [if_neg hn]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hDegree : next.degree 1 (.contact l) ≠ n+2 := by
        change 2 ≠ n+2
        omega
      unfold read planeLabelTerm
      rw [dite_eq_right hDegree, mul_zero]
  rw [hLocal, sub_add_cancel] at hSum
  exact hSum

/-- The two native prescribed atoms carry the actual outgoing
divisor and density in the same calibrated plane units. -/
theorem routeB_prescribedMarkedContacts_calibrated
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (a : ℤˣ → ℂ)
    (l : NativePositionLocalLabel 1) :
    let q (w : ℤˣ) := a w * (nativeDivisor D g j * packet7C3ComplexOutgoingDensity D g j w)
    (packet7C3SeedPhysicalFactor D 2 : ℂ) *
      (a 1 * nativePositionPrescribedMarkedContacts D g 1 j l +
        a (-1) * nativePositionPrescribedMarkedContacts D g (-1) j l) =
      (if l = nativePositionLocalPairColors true then q 1 else 0) +
      (if l = nativePositionLocalPairColors false then q (-1) else 0) := by
  classical
  intro q
  have hReal : 0 < (packet7InitialRadius D / 2) * (packet7C3Parameters D).sqrtDisc :=
    mul_pos (packet7InitialRadius_half_pos D) (packet7C3Parameters D).sqrtDisc_pos
  have h : ((((packet7InitialRadius D / 2) * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hReal.ne'
  let d : ℂ := (((packet7InitialRadius D / 2) * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)
  have hCalc (x y : ℂ) : d * (x * (y / d)) = x * y := by
    rw [mul_left_comm, mul_div_cancel₀ _ h]
  dsimp only [d] at hCalc
  rw [packet7C3SeedPhysicalFactor_two, mul_add]
  simp only [nativePositionPrescribedMarkedContacts, decide_true,
    show decide ((-1 : ℤˣ) = 1) = false by decide, mul_ite, mul_zero, hCalc, q]

/-- A field divisor scales every individual plane leaf by the same
degree factor as the full kernel symbol. -/
theorem PlaneLeafSymbolInv.normalize
    (D : AdaptedInfraredCutoffData) {I : Type*}
    (deg : I → ℕ) (col : ∀ l, Fin (deg l) → Bool × Bool) (dirs : ∀ l, Fin (deg l) → List (Fin 2))
    (V : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (j : ℕ) (c : ℕ → ℂ) (K : JetKernel D.shell.p) (ζ : ℂ)
    (h : PlaneLeafSymbolInv D deg col dirs V j c K) :
    PlaneLeafSymbolInv D deg col dirs
      (fun l => ζ⁻¹ ^ (deg l / 2) • V l) j c (K.normalize ζ) := by
  classical
  intro n β q hq hcons
  rw [JetKernel.symbol_normalize]
  refine ((h n β q hq hcons).mul_left (ζ⁻¹ ^ ((n+1+1)/2))).congr_fun fun l => ?_
  letI instFinite := complexMeasure_isFiniteMeasure_variation (V l)
  rw [planeLabelTerm_smul_label]
  by_cases hl : deg l = n+2
  · rw [show deg l / 2 = (n+1+1)/2 from congrArg (fun x : ℕ => x / 2) hl]
    exact mul_left_comm _ _ _
  · have hz : planeLabelTerm D deg col dirs V (n+2) l β q = 0 := dite_eq_right hl
    simp only [hz, mul_zero]

end TiltedIsing.Impl.Reference.Packet7R1
