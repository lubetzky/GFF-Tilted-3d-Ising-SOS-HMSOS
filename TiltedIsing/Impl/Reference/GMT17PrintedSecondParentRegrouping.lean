-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondCompleteRelativeTest
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondQuarticBridge
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondLocalTadpole
import Mathlib.Analysis.Normed.Module.FiniteDimension
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondCompleteRelativeTest
import all TiltedIsing.Impl.Reference.GMT17PrintedTopWordSum
import Mathlib.Tactic

/-! # Regrouping by the second parent insertion count

The target is the following identity at one fixed parent order, with the
phase-restored conserving test taken over the original printed placements.

```lean
theorem secondTreeFast_hasSum_resolved_order :
    ∃ r > 0, ∀ a w : ℝ, |bareCoordinate a| ≤ r → |w| ≤ r →
      ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ d ≤ 1, ∀ (q : Probe 2 (2 * (d + 1))) (n : ℕ),
        let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
        HasSum (fun τ : {τ : ShellTree 1 // secondParentOrder τ = n} =>
          torusPairing q (fun k => ∑' p : τ.val.Positions 1,
            (secondTreeFastWords a s τ.val 0 p).symbol d q.color k))
          (∑' t : SecondCompleteRelativeIndex n d,
            torusPairing q (secondCompleteRelativeSymbol a w z t q.color))
```

The absolute bounds used here are
`secondCompleteChildEnvelope_jointWickMass_finite` via
`secondCompleteProjection_parent_hasSum` and `secondCompleteRelativeTest_hasSum`,
and `secondTree_summable_symbolMass_parts` for the printed placement test.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The resolved relative terms are absolutely summable at each parent
order. The same radius controls summation over all parent orders. -/
theorem secondCompleteRelativeTest_summable_norm_order :
    ∃ r > 0, ∀ a w : ℝ, |bareCoordinate a| ≤ r → |w| ≤ r →
      ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ d ≤ 1, ∀ (q : Probe 2 (2 * (d + 1))) (n : ℕ),
        Summable (fun t : SecondCompleteRelativeIndex n d =>
          ‖torusPairing q (secondCompleteRelativeSymbol a w z t q.color)‖) := by
  obtain ⟨r, hr, H⟩ := secondCompleteRelativeTest_hasSum
  refine ⟨r, hr, fun a w ha hw z hz d hd q n => ?_⟩
  exact (summable_norm_iff.mpr (H a w ha hw z hz d hd q).summable).sigma_factor n

/-- The tested sums at fixed parent order sum to the conserving test of
the collected complete projected input. -/
theorem secondCompleteRelativeTest_hasSum_orders :
    ∃ r > 0, ∀ a w : ℝ, |bareCoordinate a| ≤ r → |w| ≤ r →
      ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ d ≤ 1, ∀ q : Probe 2 (2 * (d + 1)),
        HasSum (fun n : ℕ => ∑' t : SecondCompleteRelativeIndex n d,
          torusPairing q (secondCompleteRelativeSymbol a w z t q.color))
          (torusPairing q (fun k => ∑' i : SecondParentDatum d,
            secondOrderedWickSymbol (secondCompleteProjectedKernel a w z) z q.color i k)) := by
  obtain ⟨r, hr, H⟩ := secondCompleteRelativeTest_hasSum
  refine ⟨r, hr, fun a w ha hw z hz d hd q => ?_⟩
  have h := H a w ha hw z hz d hd q
  exact h.sigma (fun n => (h.summable.sigma_factor n).hasSum)

/-- The complete resolved family includes the single local child at
unary order. Its fast term vanishes on every selection. -/
theorem secondCompleteRelativeSymbol_unary_local_eq_zero (a w z : ℝ)
    (hz : ‖(z : ℂ)‖ < 1) {d : ℕ} (A : SecondCompleteRelativeIndex 0 d)
    (h : ∃ t : PLift (A.1 0 = 1), A.2.2.2 0 = Sum.inr (Sum.inr t))
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    secondCompleteRelativeSymbol a w z A c k = 0 := by
  classical
  obtain ⟨t, ht⟩ := h
  let D : PlaneWickDatum 1 d := ⟨A.1, A.2.1, fun _ => (0, 0)⟩
  have hlocal (m : ℕ) (t : PLift (m = 1)) (i : Fin (2 * (m + 1))) :
      (secondLocalChildWord m t i).1 = 0 := by
    obtain ⟨rfl⟩ := t
    rfl
  have hx (b : PlaneSlot A.1) : (secondCompleteRelativeLegs A b).1 = 0 := by
    obtain ⟨i, j⟩ := b
    have hi : i = 0 := Fin.eq_zero (i : Fin 1)
    subst i
    change (secondCompleteChildWord (A.1 0) (A.2.2.2 0) j).1 + 0 = 0
    rw [ht, add_zero]
    exact hlocal _ t j
  have hf : (fun b => planeFieldAt (secondCompleteRelativeLegs A b)) =
      fun b => planeFieldAt (0, (secondCompleteRelativeLegs A b).2) := by
    funext b
    exact congrArg planeFieldAt (Prod.ext (hx b) rfl)
  unfold secondCompleteRelativeSymbol parentOrderedSymbol
  change _ * (if (planeInternalSlots D).isEmpty then 0 else _) = 0
  split
  · exact mul_zero _
  · rename_i hfast
    have hne : planeInternalSlots D ≠ [] := by
      intro he
      exact hfast (by simp [he])
    have hpf := sameSite_connectedPfaffian_eq_zero 1 hz Sigma.fst
      (planeInternalSlots D) hne 0 (fun b => (secondCompleteRelativeLegs A b).2)
    dsimp only [D] at hpf
    rw [hf, hpf, mul_zero, zero_mul, mul_zero]

/-- The top child inherited by an individual resolved input. A bare
carry comes from the same unary top tree as that endpoint's fast terms. -/
def secondCompletePrintedChild (d : ℕ) :
    SecondCompleteChildIndex d → Unit ⊕ ShellTree 0
  | .inl t => .inr ⟨0, fun _ => (secondBareEndpoint d t.1.1).val⟩
  | .inr (.inl t) => .inr t.1.1
  | .inr (.inr _) => .inl ()

/-- The offset from the first endpoint of the printed child to the
first retained field used by its resolved projections. -/
def secondCompletePrintedChildOffset (d : ℕ) : SecondCompleteChildIndex d → Position
  | .inl _ => 0
  | .inr (.inr _) => 0
  | .inr (.inl t) =>
    let b := t.1.2.1 0
    Fin.cases 0 t.1.2.2.2 b.1 + (t.1.1.2 b.1).sites b.2

/-- Put the resolved child fields back at the printed child anchors
while retaining their projected offsets and the original ordered slots. -/
def secondCompletePrintedLegs {n d : ℕ} (A : SecondCompleteRelativeIndex n d) :
    PlaneSlot A.1 → Leg :=
  let y (i : Fin (n + 1)) := secondCompletePrintedChildOffset (A.1 i) (A.2.2.2 i)
  let u (b : PlaneSlot A.1) := secondCompleteChildWord (A.1 b.1) (A.2.2.2 b.1) b.2
  secondParentPlacedLegs (fun b => ((u b).1 + y b.1, (u b).2))
    ((secondParentChildShift y).symm A.2.2.1)

/-- Restoring the original endpoint anchors leaves the complete rooted
Wick datum unchanged, including the internal fast positions. -/
theorem secondCompletePrintedLegs_rooted_eq {n d : ℕ} (A : SecondCompleteRelativeIndex n d) :
    parentRootedLegs (secondCompletePrintedLegs A) A.2.1 =
      parentRootedLegs (secondCompleteRelativeLegs A) A.2.1 := by
  let y (i : Fin (n + 1)) := secondCompletePrintedChildOffset (A.1 i) (A.2.2.2 i)
  let u (b : PlaneSlot A.1) := secondCompleteChildWord (A.1 b.1) (A.2.2.2 b.1) b.2
  let v (b : PlaneSlot A.1) : Leg := ((u b).1 + y b.1, (u b).2)
  let t := (secondParentChildShift y).symm A.2.2.1
  have hv : (fun b : PlaneSlot A.1 => ((v b).1 - y b.1, (v b).2)) = u :=
    funext fun b => Prod.ext (add_sub_cancel_right _ _) rfl
  have h := secondParentRootedLegs_eq_of_childShift v t A.2.1 y
  dsimp only at h
  rw [hv, show secondParentChildShift y t = A.2.2.1 from
    (secondParentChildShift y).apply_symm_apply _] at h
  exact h

/-- Fast symbol in the original endpoint coordinates. The restored
site phases divide by the phases already at the resolved child word. -/
noncomputable def secondCompletePrintedSymbol (a w z : ℝ) {n d : ℕ}
    (A : SecondCompleteRelativeIndex n d) (c : Fin (2 * (d + 1)) → Fin 4)
    (k : Fin (2 * (d + 1)) → Momentum) : ℂ :=
  let v := secondCompletePrintedLegs A
  ((n + 1).factorial : ℂ)⁻¹ *
    (∏ i, secondCompleteChildCoefficient a w z (A.1 i) (A.2.2.2 i) *
      ∏ j : Fin (2 * (A.1 i + 1)), fermiPhase (v ⟨i, j⟩).2 (v ⟨i, j⟩).1 /
        fermiPhase (secondCompleteChildWord (A.1 i) (A.2.2.2 i) j).2
          (secondCompleteChildWord (A.1 i) (A.2.2.2 i) j).1) *
    parentOrderedSymbol (dressedLine 1 z) (fun b => planeFieldAt (v b)) A.2.1 c k

/-- The two anchor systems give identical signed conserving terms,
including the factor from the child Fermi phases. -/
theorem secondCompletePrintedSymbol_eq_relative (a w z : ℝ) {n d : ℕ}
    (A : SecondCompleteRelativeIndex n d) (c : Fin (2 * (d + 1)) → Fin 4)
    (p : FreeMomenta (2 * d + 1)) :
    let k := torusConservingMomenta c p
    secondCompletePrintedSymbol a w z A c k = secondCompleteRelativeSymbol a w z A c k := by
  intro k
  let v := secondCompletePrintedLegs A
  let V := secondCompleteRelativeLegs A
  let B : ℂ := ((n + 1).factorial : ℂ)⁻¹
  let weight (i : Fin (n + 1)) := secondCompleteChildCoefficient a w z (A.1 i) (A.2.2.2 i)
  let u (b : PlaneSlot A.1) := secondCompleteChildWord (A.1 b.1) (A.2.2.2 b.1) b.2
  let Φ (i : Fin (n + 1)) := ∏ j : Fin (2 * (A.1 i + 1)), fermiPhase (u ⟨i, j⟩).2 (u ⟨i, j⟩).1
  let Ψ (i : Fin (n + 1)) := ∏ j : Fin (2 * (A.1 i + 1)),
    fermiPhase (u ⟨i, j⟩).2 (Fin.cases 0 A.2.2.1 i)
  let G (v : PlaneSlot A.1 → Leg) (i : Fin (n + 1)) :=
    ∏ j : Fin (2 * (A.1 i + 1)), fermiPhase (v ⟨i, j⟩).2 (v ⟨i, j⟩).1
  let P (v : PlaneSlot A.1 → Leg) :=
    parentOrderedSymbol (dressedLine 1 z) (fun b => planeFieldAt (v b)) A.2.1 c k
  have hW : secondParentWickIndex v A.2.1 = secondParentWickIndex V A.2.1 := by
    unfold secondParentWickIndex
    simp only [secondCompletePrintedLegs_rooted_eq A, v, V]
  have h := (secondParentWickIndex_symbol_of_one v A.2.1 z c p).trans
    ((congrArg (fun i => secondOrderedWickSymbol (fun _ _ => 1) z c i k) hW).trans
      (secondParentWickIndex_symbol_of_one V A.2.1 z c p).symm)
  have hGV (i : Fin (n + 1)) : G V i = Φ i * Ψ i :=
    secondProjectedParent_phase_factor A.1 u A.2.2.1 i
  change B * (∏ i, G v i) * P v = B * (∏ i, G V i) * P V at h
  simp only [hGV] at h
  change B * (∏ i, weight i *
    ∏ j, fermiPhase (v ⟨i, j⟩).2 (v ⟨i, j⟩).1 /
      fermiPhase (u ⟨i, j⟩).2 (u ⟨i, j⟩).1) * P v = B * (∏ i, weight i * Ψ i) * P V
  simp only [Finset.prod_div_distrib]
  change B * (∏ i, weight i * (G v i / Φ i)) * P v = B * (∏ i, weight i * Ψ i) * P V
  have hnorm (i : Fin (n + 1)) : weight i * (G v i / Φ i) = G v i * ((Φ i)⁻¹ * weight i) := by
    rw [div_eq_mul_inv]
    ring
  simp only [hnorm]
  rw [Finset.prod_mul_distrib (f := G v)]
  rw [show B * ((∏ i, G v i) * ∏ i, (Φ i)⁻¹ * weight i) * P v =
    (B * (∏ i, G v i) * P v) * ∏ i, (Φ i)⁻¹ * weight i by ring]
  exact (collectRelativeWeights B (P V) (B * (∏ i, G v i) * P v)
    Φ Ψ weight (fun i => Finset.prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _) h.symm).symm

/-- Each resolved term's conserving test can be taken directly in
the original endpoint coordinates. -/
theorem secondCompletePrintedTest_eq_relative (a w z : ℝ) {n d : ℕ}
    (A : SecondCompleteRelativeIndex n d) (q : Probe 2 (2 * (d + 1))) :
    torusPairing q (secondCompletePrintedSymbol a w z A q.color) =
      torusPairing q (secondCompleteRelativeSymbol a w z A q.color) := by
  unfold torusPairing
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with p
  exact congrArg (fun h => h * ∏ i, (q.packet i).density (torusConservingMomenta q.color p i))
    (secondCompletePrintedSymbol_eq_relative a w z A q.color p)

/-- The placement space for a local or inherited printed child. -/
def secondPrintedChildPositions : Unit ⊕ ShellTree 0 → Type
  | .inl _ => Unit
  | .inr τ => τ.Positions 0

/-- Recover the internal placement from a resolved child choice. -/
def secondCompletePrintedChildPosition (d : ℕ) :
    (t : SecondCompleteChildIndex d) →
      secondPrintedChildPositions (secondCompletePrintedChild d t)
  | .inl _ => ((), fun i => Fin.elim0 i)
  | .inr (.inl t) => (topPlacementEquiv t.1.1.2).symm t.1.2.2.2
  | .inr (.inr _) => ()

/-- Printed tree and placement at one fixed parent order. -/
abbrev SecondPrintedParentPlacement (n : ℕ) :=
  Σ τ : {τ : ShellTree 1 // secondParentOrder τ = n}, τ.val.Positions 1

/-- The unary parent tree and placement for an inherited top child. -/
def secondPrintedUnaryPlacement : (c : Unit ⊕ ShellTree 0) →
    secondPrintedChildPositions c → Option (SecondPrintedParentPlacement 0)
  | .inl _, _ => none
  | .inr τ, p => some ⟨⟨.inl τ, rfl⟩, p⟩

/-- Forget the finite resolved choices and recover the printed
parent's original tree and placement. At unary order the only absent
tree is the isolated local endpoint whose fast symbol is zero. -/
def secondCompletePrintedPlacement {d : ℕ} :
    {n : ℕ} → SecondCompleteRelativeIndex n d → Option (SecondPrintedParentPlacement n)
  | 0, A =>
    secondPrintedUnaryPlacement _ (secondCompletePrintedChildPosition (A.1 0) (A.2.2.2 0))
  | n + 1, A =>
    let child (i : Fin (n + 2)) := secondCompletePrintedChild (A.1 i) (A.2.2.2 i)
    let place (i : Fin (n + 2)) := secondCompletePrintedChildPosition (A.1 i) (A.2.2.2 i)
    let offset (i : Fin (n + 2)) := secondCompletePrintedChildOffset (A.1 i) (A.2.2.2 i)
    let t := (secondParentChildShift offset).symm A.2.2.1
    let p : ShellTree.Positions 1 (.inr ⟨n, child⟩) := by
      rw [ShellTree.Positions]
      refine ⟨?_, fun i => (t i, ?_)⟩
      · have p₀ : secondPrintedChildPositions (child 0) := place 0
        dsimp only
        generalize child 0 = c at p₀ ⊢
        cases c <;> exact p₀
      · have pᵢ : secondPrintedChildPositions (child i.succ) := place i.succ
        dsimp only
        generalize child i.succ = c at pᵢ ⊢
        cases c <;> exact pᵢ
    some ⟨⟨.inr ⟨n, child⟩, rfl⟩, p⟩

private theorem secondCompletePrintedTest_eq_zero_of_no_placement (a w z : ℝ)
    (hz : ‖(z : ℂ)‖ < 1) {n d : ℕ} (A : SecondCompleteRelativeIndex n d)
    (q : Probe 2 (2 * (d + 1))) (h : secondCompletePrintedPlacement A = none) :
    torusPairing q (secondCompletePrintedSymbol a w z A q.color) = 0 := by
  cases n with
  | zero =>
    have hlocal : ∃ t : PLift (A.1 0 = 1), A.2.2.2 0 = Sum.inr (Sum.inr t) := by
      rw [secondCompletePrintedPlacement] at h
      generalize ht : A.2.2.2 0 = u at h
      cases u with
      | inl t => simp [secondCompletePrintedChild, secondCompletePrintedChildPosition,
          secondPrintedUnaryPlacement] at h
      | inr t =>
        cases t with
        | inl t => simp [secondCompletePrintedChild, secondCompletePrintedChildPosition,
            secondPrintedUnaryPlacement] at h
        | inr t => exact ⟨t, rfl⟩
    rw [secondCompletePrintedTest_eq_relative,
      show secondCompleteRelativeSymbol a w z A q.color = fun _ => 0 from
        funext fun k => secondCompleteRelativeSymbol_unary_local_eq_zero a w z hz A hlocal q.color k]
    simp [torusPairing]
  | succ n => simp [secondCompletePrintedPlacement] at h

private theorem hasSum_some_fibers_of_none_zero {I A : Type*} (g : I → Option A)
    (f : I → ℂ) (hf : Summable f) (hzero : ∀ i, g i = none → f i = 0) :
    HasSum (fun a : A => ∑' i : {i // g i = some a}, f i.val) (∑' i, f i) := by
  let h := (Equiv.sigmaFiberEquiv g).hasSum_iff.mpr hf.hasSum
  let F (o : Option A) := ∑' i : {i // g i = o}, f i.val
  have hF : HasSum F (∑' i, f i) := h.sigma fun o => (h.summable.sigma_factor o).hasSum
  have hn : F none = 0 :=
    (tsum_congr fun i : {i // g i = none} => hzero i.val i.property).trans tsum_zero
  have hs : Function.support F ⊆ Set.range (some : A → Option A) := by
    rintro (_ | a) ha
    · exact (ha hn).elim
    · exact ⟨a, rfl⟩
  let E : A ≃ Set.range (some : A → Option A) := Equiv.ofInjective _ (Option.some_injective A)
  have hR := (hasSum_subtype_iff_of_support_subset hs).mpr hF
  exact E.hasSum_iff.mpr hR

/-- Group the resolved family first by the original printed placements.
The complete-child Wick mass controls this grouping for every order. -/
theorem secondCompletePrintedTest_hasSum_placement_fibers :
    ∃ r > 0, ∀ a w : ℝ, |bareCoordinate a| ≤ r → |w| ≤ r →
      ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ d ≤ 1, ∀ (q : Probe 2 (2 * (d + 1))) (n : ℕ),
        HasSum (fun p : SecondPrintedParentPlacement n =>
          ∑' t : {t : SecondCompleteRelativeIndex n d // secondCompletePrintedPlacement t = some p},
            torusPairing q (secondCompletePrintedSymbol a w z t.val q.color))
          (∑' t : SecondCompleteRelativeIndex n d,
            torusPairing q (secondCompleteRelativeSymbol a w z t q.color)) := by
  obtain ⟨r, hr, H⟩ := secondCompleteRelativeTest_summable_norm_order
  refine ⟨r, hr, fun a w ha hw z hz d hd q n => ?_⟩
  let f (t : SecondCompleteRelativeIndex n d) :=
    torusPairing q (secondCompletePrintedSymbol a w z t q.color)
  let A := SecondPrintedParentPlacement n
  let g : SecondCompleteRelativeIndex n d → Option A := secondCompletePrintedPlacement
  have hf : Summable f := ((H a w ha hw z hz d hd q n).of_norm).congr
    (fun t => (secondCompletePrintedTest_eq_relative a w z t q).symm)
  let F (p : Option A) := ∑' t : {t : SecondCompleteRelativeIndex n d // g t = p}, f t.val
  have hz' : ‖(z : ℂ)‖ < 1 := hz.trans_lt (by norm_num)
  have hS : HasSum (F ∘ some) (∑' t, f t) :=
    hasSum_some_fibers_of_none_zero g f hf
      (fun t h => secondCompletePrintedTest_eq_zero_of_no_placement a w z hz' t q h)
  change HasSum (F ∘ some) _
  exact (tsum_congr fun t => secondCompletePrintedTest_eq_relative a w z t q) ▸ hS

/-- The resolved placement fibers can be grouped further by printed
tree, while preserving the full absolute parent-order bound. -/
theorem secondCompletePrintedTest_hasSum_tree_fibers :
    ∃ r > 0, ∀ a w : ℝ, |bareCoordinate a| ≤ r → |w| ≤ r →
      ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ d ≤ 1, ∀ (q : Probe 2 (2 * (d + 1))) (n : ℕ),
        HasSum (fun τ : {τ : ShellTree 1 // secondParentOrder τ = n} =>
          ∑' p : τ.val.Positions 1, ∑' t :
            {t : SecondCompleteRelativeIndex n d // secondCompletePrintedPlacement t = some ⟨τ, p⟩},
            torusPairing q (secondCompletePrintedSymbol a w z t.val q.color))
          (∑' t : SecondCompleteRelativeIndex n d,
            torusPairing q (secondCompleteRelativeSymbol a w z t q.color)) := by
  obtain ⟨r, hr, H⟩ := secondCompletePrintedTest_hasSum_placement_fibers
  refine ⟨r, hr, fun a w ha hw z hz d hd q n => ?_⟩
  have h := H a w ha hw z hz d hd q n
  exact h.sigma fun τ => (h.summable.sigma_factor τ).hasSum

/-- A signed identification on each printed tree suffices for the
parent-order regrouping. The identity sums relative placements before
comparing with the printed tree, since reordering localized child fields
can change their anchors. -/
theorem secondTreeFast_hasSum_resolved_order_of_tree_fibers
    (hTree : ∃ r > 0, ∀ a w : ℝ, |bareCoordinate a| ≤ r → |w| ≤ r →
      ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ d ≤ 1, ∀ (q : Probe 2 (2 * (d + 1))) (n : ℕ)
        (τ : {τ : ShellTree 1 // secondParentOrder τ = n}),
        let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
        (∑' p : τ.val.Positions 1, ∑' t :
          {t : SecondCompleteRelativeIndex n d // secondCompletePrintedPlacement t = some ⟨τ, p⟩},
          torusPairing q (secondCompletePrintedSymbol a w z t.val q.color)) =
        torusPairing q (fun k => ∑' p : τ.val.Positions 1,
          (secondTreeFastWords a s τ.val 0 p).symbol d q.color k)) :
    ∃ r > 0, ∀ a w : ℝ, |bareCoordinate a| ≤ r → |w| ≤ r →
      ∀ z : ℝ, ‖(z : ℂ)‖ ≤ 1 / 2 →
      ∀ d ≤ 1, ∀ (q : Probe 2 (2 * (d + 1))) (n : ℕ),
        let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
        HasSum (fun τ : {τ : ShellTree 1 // secondParentOrder τ = n} =>
          torusPairing q (fun k => ∑' p : τ.val.Positions 1,
            (secondTreeFastWords a s τ.val 0 p).symbol d q.color k))
          (∑' t : SecondCompleteRelativeIndex n d,
            torusPairing q (secondCompleteRelativeSymbol a w z t q.color)) := by
  obtain ⟨r₁, hr₁, H₁⟩ := hTree
  obtain ⟨r₂, hr₂, H₂⟩ := secondCompletePrintedTest_hasSum_tree_fibers
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun a w ha hw z hz d hd q n => ?_⟩
  have h₁ := H₁ a w (ha.trans (min_le_left ..)) (hw.trans (min_le_left ..)) z hz d hd q n
  have h₂ := H₂ a w (ha.trans (min_le_right ..)) (hw.trans (min_le_right ..)) z hz d hd q n
  exact h₂.congr_fun fun τ => (h₁ τ).symm

/-- The finite fast contraction at a printed placement can be expanded
over the child words and ordered parent selections without imposing a
common child degree. -/
theorem contractFastChildren_symbol_ordered (j : ℕ) (z : ℝ) {n : ℕ}
    (P : Fin (n + 1) → TreeWords) (d : ℕ)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    (contractFastChildren j z P).symbol d c k =
      ∑ t : ∀ i, Fin (P i).length,
        let M := fun i => (P i).get (t i)
        let degree := fun i => (M i).1
        let fields := fun b : PlaneSlot degree => (M b.1).2.field b.2
        ((n + 1).factorial : ℂ)⁻¹ * (∏ i, (M i).2.weight) *
          ∑ e, parentOrderedSymbol (dressedLine j z) fields e c k := by
  classical
  have h : (contractFastChildren j z P).symbol d c k =
      ∑ t : ∀ i, Fin (P i).length,
        (contractFastWords j z (fun i => (P i).get (t i))).symbol d c k := by
    simp only [TreeWords.symbol, contractFastChildren, list_sum_map_flatMap, Finset.sum_map_toList]
  rw [h]
  exact Finset.sum_congr rfl fun t _ => contractFastWords_symbol_ordered j z _ d c k

end TiltedIsing.Impl.Reference.GMT17Printed
