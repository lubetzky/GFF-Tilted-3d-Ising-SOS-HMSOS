-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondCompleteParentReindex
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondProjectedParentCoordinates
import Mathlib.Tactic

/-! # The signed resolved parent in the original relative coordinates -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Restore the complete resolved parent fields in the relative positions
of the individual child anchors. -/
def secondCompleteRelativeLegs {s d : ℕ} (A : SecondCompleteRelativeIndex s d) :
    PlaneSlot A.1 → Leg :=
  secondParentPlacedLegs
    (fun b => secondCompleteChildWord (A.1 b.1) (A.2.2.2 b.1) b.2) A.2.2.1

/-- The second fast parent summand with its original relative placements,
child weights, and insertion factorial. -/
noncomputable def secondCompleteRelativeSymbol (a w z : ℝ) {s d : ℕ}
    (A : SecondCompleteRelativeIndex s d) (c : Fin (2 * (d + 1)) → Fin 4)
    (k : Fin (2 * (d + 1)) → Momentum) : ℂ :=
  ((s + 1).factorial : ℂ)⁻¹ *
    (∏ i, secondCompleteChildCoefficient a w z (A.1 i) (A.2.2.2 i) *
      ∏ j : Fin (2 * (A.1 i + 1)), fermiPhase
        (secondCompleteChildWord (A.1 i) (A.2.2.2 i) j).2 (Fin.cases 0 A.2.2.1 i)) *
    parentOrderedSymbol (dressedLine 1 z)
      (fun b => planeFieldAt (secondCompleteRelativeLegs A b)) A.2.1 c k

private noncomputable def secondCompleteRelativeWickFiber {s d : ℕ} (A : SecondCompleteRelativeIndex s d) :
    let p := secondParentWickIndex (secondCompleteRelativeLegs A) A.2.1
    ∀ i : Fin (s + 1), SecondCompletePointFiber (A.1 i) (secondParentInputWord p i) := by
  intro p i
  let v := secondCompleteRelativeLegs A
  let y := (v (A.2.1 0)).1
  refine ⟨(A.2.2.2 i, Fin.cases 0 A.2.2.1 i - y), ?_⟩
  rw [secondParentWickIndex_inputWord]
  funext j
  refine Prod.ext ?_ rfl
  change (secondCompleteChildWord (A.1 i) (A.2.2.2 i) j).1 + (Fin.cases 0 A.2.2.1 i - y) =
    (secondCompleteChildWord (A.1 i) (A.2.2.2 i) j).1 + Fin.cases 0 A.2.2.1 i - y
  abel

private theorem secondCompleteParentReindex_apply {s d : ℕ} (A : SecondCompleteRelativeIndex s d) :
    secondCompleteParentReindex s d A =
      ⟨(secondParentWickIndex (secondCompleteRelativeLegs A) A.2.1).2, secondCompleteRelativeWickFiber A⟩ := by
  rcases A with ⟨degree, e, x, source⟩
  let A : SecondCompleteRelativeIndex s d := ⟨degree, e, x, source⟩
  let v := secondCompleteRelativeLegs A
  let y := (v (e 0)).1
  let j : Fin s → Position := fun i => (Fin.cases 0 x i.succ - y) - (Fin.cases 0 x 0 - y)
  apply (secondCompleteParentReindex s d).symm.injective
  rw [Equiv.symm_apply_apply]
  change A = ⟨degree, e, j, source⟩
  have h : x = j := by
    funext i
    unfold j
    rw [Fin.cases_succ, Fin.cases_zero]
    abel
  exact congrArg (fun t => (⟨degree, e, t, source⟩ : SecondCompleteRelativeIndex s d)) h

private theorem collectRelativeWeights {n : ℕ} (B P W : ℂ)
    (Φ Ψ weight : Fin n → ℂ) (hΦ : ∀ i, Φ i ≠ 0)
    (hW : B * (∏ i, Φ i * Ψ i) * P = W) :
    B * (∏ i, weight i * Ψ i) * P = W * ∏ i, (Φ i)⁻¹ * weight i := by
  have hprod : (∏ i, Φ i * Ψ i) * (∏ i, (Φ i)⁻¹ * weight i) =
      ∏ i, weight i * Ψ i := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    calc
      _ = (Φ i * (Φ i)⁻¹) * (weight i * Ψ i) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (hΦ i), one_mul]
  rw [← hW, ← hprod]
  ring

/-- On conserving momenta, the signed complete parent term in its
original relative coordinates agrees with the phase-stripped rooted
Wick term and the same tuple of resolved child coefficients. -/
theorem secondCompleteRelativeSymbol_eq_rooted (a w z : ℝ) {s d : ℕ}
    (A : SecondCompleteRelativeIndex s d) (c : Fin (2 * (d + 1)) → Fin 4)
    (p : FreeMomenta (2 * d + 1)) :
    let k := torusConservingMomenta c p
    let T := secondCompleteParentReindex s d A
    let i : SecondParentDatum d := ⟨s, T.1⟩
    secondCompleteRelativeSymbol a w z A c k =
      secondOrderedWickSymbol (fun _ _ => 1) z c i k *
        ∏ j, secondCompletePointCoefficient a w z (i.2.2.degree j)
          (secondParentInputWord i j) (T.2 j) := by
  intro k T i
  let u (b : PlaneSlot A.1) := secondCompleteChildWord (A.1 b.1) (A.2.2.2 b.1) b.2
  let x := A.2.2.1
  let e := A.2.1
  let v := secondCompleteRelativeLegs A
  let j := secondParentWickIndex v e
  let B := ((s + 1).factorial : ℂ)⁻¹
  let P := parentOrderedSymbol (dressedLine 1 z) (fun b => planeFieldAt (v b)) e c k
  let W := secondOrderedWickSymbol (fun _ _ => 1) z c j k
  let weight (l : Fin (s + 1)) := secondCompleteChildCoefficient a w z (A.1 l) (A.2.2.2 l)
  let Φ (l : Fin (s + 1)) :=
    ∏ b : Fin (2 * (A.1 l + 1)), fermiPhase (u ⟨l, b⟩).2 (u ⟨l, b⟩).1
  let Ψ (l : Fin (s + 1)) :=
    ∏ b : Fin (2 * (A.1 l + 1)), fermiPhase (u ⟨l, b⟩).2 (Fin.cases 0 x l)
  have ht : T = ⟨j.2, secondCompleteRelativeWickFiber A⟩ :=
    secondCompleteParentReindex_apply A
  have hp : B * (∏ l, ∏ b : Fin (2 * (A.1 l + 1)),
      fermiPhase (v ⟨l, b⟩).2 (v ⟨l, b⟩).1) * P = W :=
    secondParentWickIndex_symbol_of_one v e z c p
  have hphase (l : Fin (s + 1)) : (∏ b : Fin (2 * (A.1 l + 1)),
      fermiPhase (v ⟨l, b⟩).2 (v ⟨l, b⟩).1) = Φ l * Ψ l :=
    secondProjectedParent_phase_factor A.1 u x l
  simp only [hphase] at hp
  change B * (∏ l, weight l * Ψ l) * P =
    secondOrderedWickSymbol (fun _ _ => 1) z c ⟨s, T.1⟩ k *
      ∏ l, secondCompletePointCoefficient a w z (T.1.2.degree l)
        (secondParentInputWord ⟨s, T.1⟩ l) (T.2 l)
  rw [ht]
  change B * (∏ l, weight l * Ψ l) * P = W * ∏ l, (Φ l)⁻¹ * weight l
  exact collectRelativeWeights B P W Φ Ψ weight
    (fun l => Finset.prod_ne_zero_iff.mpr (fun _ _ => Complex.exp_ne_zero _)) hp

/-- The signed resolved terms at the original relative parent
placements can all be tested and summed on the same prefix ball.
The sum is the conserving test after collecting the complete
prepared point fibers. -/
theorem secondCompleteRelativeTest_hasSum :
    ∃ r > 0, ∀ a w : ℝ, |bareCoordinate a| ≤ r → |w| ≤ r →
      ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ d ≤ 1, ∀ q : Probe 2 (2 * (d + 1)),
        HasSum (fun t : Σ s : ℕ, SecondCompleteRelativeIndex s d =>
          torusPairing q (secondCompleteRelativeSymbol a w z t.2 q.color))
          (torusPairing q (fun k => ∑' i : SecondParentDatum d,
            secondOrderedWickSymbol (secondCompleteProjectedKernel a w z) z q.color i k)) := by
  obtain ⟨r, hr, H⟩ := secondCompleteProjection_torus_hasSum
  refine ⟨r, hr, fun a w ha hw z hz d hd q => ?_⟩
  let J (i : SecondParentDatum d) := ∀ j : Fin (i.1 + 1),
    SecondCompletePointFiber (i.2.2.degree j) (secondParentInputWord i j)
  let E : (Σ s : ℕ, SecondCompleteRelativeIndex s d) ≃ Σ i, J i :=
    (Equiv.sigmaCongrRight fun s => secondCompleteParentReindex s d).trans
      (Equiv.sigmaAssoc fun s i => J ⟨s, i⟩).symm
  have h := E.hasSum_iff.mpr (H a w ha hw z hz d hd q)
  refine h.congr_fun fun t => ?_
  let T := secondCompleteParentReindex t.1 d t.2
  let i : SecondParentDatum d := ⟨t.1, T.1⟩
  change torusPairing q (secondCompleteRelativeSymbol a w z t.2 q.color) =
    torusPairing q (fun k => secondOrderedWickSymbol (fun _ _ => 1) z q.color i k *
      ∏ j, secondCompletePointCoefficient a w z (i.2.2.degree j)
        (secondParentInputWord i j) (T.2 j))
  unfold torusPairing
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with p
  exact congrArg (fun v => v * ∏ j, (q.packet j).density (torusConservingMomenta q.color p j))
    (secondCompleteRelativeSymbol_eq_rooted a w z t.2 q.color p)

end TiltedIsing.Impl.Reference.GMT17Printed
