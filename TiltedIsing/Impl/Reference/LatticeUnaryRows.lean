-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LatticeRetainedContraction
public import TiltedIsing.Impl.RG.JetKernelOneStepTreeAssignments
import Mathlib.Tactic

/-! # Lattice unary rows with retained sources -/

public section

open MeasureTheory Set TiltedIsing.Impl.RG
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- A proper even subset of retained occurrences in a unary shell. -/
abbrev NativeUnarySubset (f : ℕ) := {K : Finset (Fin f) // K.card < f ∧ Even K.card}

/-- The field-divided unary coefficient on the retained lattice addresses.
Source positions are unchanged and the contraction density is signed.
Zero-field outputs go to the scalar functional. -/
@[expose] noncomputable def nativeJetLatticeUnaryRow {f m : ℕ} (K : NativeUnarySubset f)
    (keep : Fin K.val.card → Fin f) (ζ : ℂ)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (D : ((Fin f ⊕ Fin m) → ℝ × ℝ) → ℂ) :
    VectorMeasure ((Fin K.val.card ⊕ Fin m) → ℝ × ℝ) ℂ :=
  ζ^(K.val.card/2) • (if K.val.card = 0 then 0 else nativeJetRetainedContraction keep U D)

/-- The unary rows retain the common lattice support, and the same
rows act on the signed input difference before taking variation. -/
theorem nativeJetLatticeUnaryRow_sub_support {f m : ℕ} (K : NativeUnarySubset f)
    (keep : Fin K.val.card → Fin f) (site : ℤ × ℤ → ℝ × ℝ) (ζ : ℂ)
    (U V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (D : ((Fin f ⊕ Fin m) → ℝ × ℝ) → ℂ)
    (hU : U.Integrable D) (hV : V.Integrable D)
    (hs : ∀ E, MeasurableSet E →
      Disjoint E (range (fun z : (Fin f ⊕ Fin m) → ℤ × ℤ => site ∘ z)) → (U - V) E = 0) :
    let R (W : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) := nativeJetLatticeUnaryRow K keep ζ W D
    R (U - V) = R U - R V ∧
    ∀ E, MeasurableSet E →
      Disjoint E (range (fun z : (Fin K.val.card ⊕ Fin m) → ℤ × ℤ => site ∘ z)) →
      (R U - R V) E = 0 := by
  intro R
  by_cases hK : K.val.card = 0
  · simp [R, nativeJetLatticeUnaryRow, hK]
  have hsub : R (U - V) = R U - R V := by
    unfold R nativeJetLatticeUnaryRow
    rw [if_neg hK, if_neg hK, if_neg hK, nativeJetRetainedContraction_sub keep U V D hU hV, smul_sub]
  refine ⟨hsub, fun E hE hdisj => ?_⟩
  rw [← hsub]
  unfold R nativeJetLatticeUnaryRow
  rw [if_neg hK, smul_apply, nativeJetRetainedContraction_lattice_support keep site _ D
    (hU.sub_vectorMeasure hV) hs E hE hdisj, smul_zero]

/-- The signed lattice unary shell has the pretrim factor `64Γ/ρ²`.
The bound uses the pointwise Wick density, which includes the total
contracted derivative order; no assumption is made on the outgoing
norms. Because the rows are additive this also applies to differences. -/
theorem nativeJetLatticeUnaryRows_pretrim_le_of_density {f m : ℕ}
    [Nonempty (Fin f ⊕ Fin m)]
    (hf : Even f) (T κ ρ r Γ : ℝ) [Fact (0 < r*T)]
    (hκ : 0 ≤ κ) (hr : 0 < r) (hρ : 0 < ρ) (hΓ : 0 ≤ Γ) (ζ : ℂ)
    (hReserve : ρ * Real.sqrt (‖ζ‖/2) + ρ/4 ≤ ρ) (hGram : Γ ≤ (ρ/4)^2)
    (dirs : Fin f → List (Fin 2)) (d : ∀ K : NativeUnarySubset f, Fin K.val.card → List (Fin 2))
    (keep : ∀ K : NativeUnarySubset f, Fin K.val.card → Fin f)
    (lost : NativeUnarySubset f → ℕ)
    (hlost : ∀ K, ordinaryJetOrder (d K) + lost K = ordinaryJetOrder dirs)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (D : NativeUnarySubset f → ((Fin f ⊕ Fin m) → ℝ × ℝ) → ℂ)
    (hD : ∀ K, U.Integrable (D K))
    (hbound : ∀ K, ∀ᵐ x ∂U.variation, ‖D K x‖ₑ ≤ ENNReal.ofReal
      ((Nat.card (JetKernelOneStepAssignedWickTrees (fun _ : Fin 1 => f-K.val.card)) : ℝ) *
        Γ^((f-K.val.card)/2) * r^((f-K.val.card)/2 + lost K))) :
    (∑ K, nativeJetMass T κ ρ (r/2) r (d K) (nativeJetLatticeUnaryRow K (keep K) ζ U (D K))) ≤
      ENNReal.ofReal (64*Γ/ρ^2) * nativeJetMass T κ ρ r r dirs U := by
  classical
  refine nativeJetUnary_pretrim_sum_le_of_subsetBounds f hf T κ ρ r Γ hr hρ hΓ ζ hReserve hGram
    dirs U d (fun K => if K.val.card = 0 then 0 else nativeJetRetainedContraction (keep K) U (D K)) ?_
  intro K
  by_cases hK : K.val.card = 0
  · simp [hK]
  simp only [if_neg hK]
  letI : Nonempty (Fin K.val.card ⊕ Fin m) := ⟨.inl ⟨0, Nat.pos_of_ne_zero hK⟩⟩
  let q := (f-K.val.card)/2
  let N := Nat.card (JetKernelOneStepAssignedWickTrees (fun _ : Fin 1 => f-K.val.card))
  let a := ρ * Real.sqrt (‖ζ‖/2)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hdeg : K.val.card + 2*q = f := by
    obtain ⟨v, hv⟩ := hf
    obtain ⟨w, hw⟩ := K.property.2
    have hk := K.property.1
    dsimp [q]
    omega
  have h := nativeJetRetainedContraction_subset_le (q := q) (t := lost K)
    T κ r a ((N : ℝ) * Γ^q) hκ hr ha (by positivity) (keep K)
    dirs (d K) hdeg (hlost K) U (D K) (hD K) (hbound K)
  refine h.trans_eq ?_
  rw [ENNReal.ofReal_mul (pow_nonneg ha _),
    ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
  dsimp only [N, a, q]
  ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
