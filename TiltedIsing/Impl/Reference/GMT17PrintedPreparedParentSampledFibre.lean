-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledForest
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentForestFibreSum
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSignedFibre
import Mathlib.Tactic

/-! # Complete printed placement fibres with sampled fast entries -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The common prescribed history at a fixed depth, in per-cell units. -/
@[expose] noncomputable def preparedParentCellFiniteHistory {j : ℕ}
    (s : ShellHistory j) : Hist j :=
  fun i => (⟨0, 0, ((s i).1 : ℂ) / 2⟩, (s i).2)

/-- Fixed-placement symbol with the same ordered children, selection
and insertion factorial, using the sampled fast matrix at the parent. -/
@[expose] noncomputable def preparedParentSampledForestSymbol {s d j : ℕ}
    (D : InfraredShellData) (h : Hist j) (P : Fin (s + 1) → TreeWords)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) : ℂ :=
  let M (t : ∀ i, Fin (P i).length) := fun i => (P i).get (t i)
  let degree (t : ∀ i, Fin (P i).length) := fun i => (M t i).1
  let field (t : ∀ i, Fin (P i).length) (b : PlaneSlot (degree t)) := (M t b.1).2.field b.2
  (if s = 0 then (P 0).symbol d c k else 0) +
    ((s + 1).factorial : ℂ)⁻¹ * ∑ t : ∀ i, Fin (P i).length,
      (∏ i, (M t i).2.weight) *
        ∑ α : PlaneSlot (degree t) → Fin 4,
          ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot (degree t),
            preparedParentSampledFastWeight D h ⟨degree t, e, fun _ => (0, 0)⟩ α (field t) *
              ∏ i, fieldSymbol (c i) (k i)
                (preparedParentChargeComponent (α (e i)) (field t (e i)))

/-- Exact transport for the full signed symbol at one original joint
placement, with the sampled fast entries used inside the contraction. -/
theorem preparedParentSampledForestSymbol_eq {s d j : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (h : Hist j) (z : ℝ)
    (hz : ‖(z : ℂ)‖ < 1) (hr : KernelChart.z h = (z : ℂ))
    (P : Fin (s + 1) → TreeWords)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    preparedParentSampledForestSymbol D h P c k = preparedParentSignedForestSymbol j z P c k := by
  have hh : ‖KernelChart.z h‖ < 1 := hr ▸ hz
  have he (A : PlaneWickDatum (s + 1) d) (α : PlaneSlot A.degree → Fin 4)
      (F : PlaneSlot A.degree → PlaneField) :
      preparedParentSampledFastWeight D h A α F = preparedParentChargeFastWeight A j z α F :=
    (preparedParentChargeFastWeight_eq_sampled D hj h hh A α F).symm.trans
      (congrArg (fun r => preparedParentChargeFastWeight A j r α F) hr)
  simp only [preparedParentSampledForestSymbol, preparedParentSignedForestSymbol, he]

/-- The positive-shell printed tree uses the original fresh local
children and the prepared inherited children at the original placements,
with every fast pairing evaluated by the sampled cell matrix. -/
@[expose] noncomputable def ShellTree.sampledForestSymbol (D : InfraredShellData) (a : ℝ)
    (j : ℕ) (s : ShellHistory (j + 1)) (τ : ShellTree (j + 1)) (p : τ.Positions (j + 1))
    (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) : ℂ :=
  let h := preparedParentCellFiniteHistory s
  let here := s (Fin.last (j + 1))
  match τ, p with
  | .inl T, u => preparedParentSampledForestSymbol (s := 0) D h
      (fun _ => (T.words a j (s ∘ Fin.castSucc) 0 u).flatMap (prepareWord here.2)) c k
  | .inr ⟨r, children⟩, u =>
    let P := fun t : Unit ⊕ ShellTree j =>
      match t with
      | .inl _ => Unit
      | .inr T => T.Positions j
    let form (i : Fin (r + 2)) : Position → P (children i) → TreeWords :=
      match (motive := (t : Unit ⊕ ShellTree j) → Position → P t → TreeWords) children i with
      | .inl _ => fun x _ => localWord here.1 x
      | .inr T => fun x v => (T.words a j (s ∘ Fin.castSucc) x v).flatMap (prepareWord here.2)
    preparedParentSampledForestSymbol D h
      (Fin.cases (form 0 0 u.1) (fun i => form i.succ (0 + (u.2 i).1) (u.2 i).2)) c k

/-- The sampled symbol and the original forest are equal before the joint
placement sum. Neither endpoint identifies the prescribed quartic with
the inherited collapsed coefficient. -/
theorem ShellTree.sampledForestSymbol_eq (D : InfraredShellData) (a : ℝ) (j : ℕ)
    (s : ShellHistory (j + 1)) (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1)
    (τ : ShellTree (j + 1)) (p : τ.Positions (j + 1))
    (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    τ.sampledForestSymbol D a j s p d c k = τ.signedForestSymbol a (j + 1) s p d c k := by
  have hpos : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
  rcases τ with T | ⟨r, children⟩
  · simpa only [ShellTree.sampledForestSymbol, ShellTree.signedForestSymbol] using
      preparedParentSampledForestSymbol_eq (s := 0) D hpos (preparedParentCellFiniteHistory s)
        _ hz rfl (fun _ => (T.words a j (s ∘ Fin.castSucc) 0 p).flatMap
          (prepareWord (s (Fin.last (j + 1))).2)) c k
  · exact preparedParentSampledForestSymbol_eq D hpos (preparedParentCellFiniteHistory s)
      _ hz rfl _ c k

/-- D4 supplies the absolute placement sum of the transported symbol,
with the signed pairing already taken at each placement. -/
theorem ShellTree.hasSum_sampledForestSymbol (D : InfraredShellData) (a : ℝ) (j d : ℕ)
    (s : ShellHistory (j + 1)) (hZ : ∀ i : Fin (j + 2), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 2), dressingDefined i.val (s i).2)
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1)
    (τ : ShellTree (j + 1)) (q : Probe (j + 2) (2 * (d + 1))) :
    HasSum (fun p : τ.Positions (j + 1) =>
      torusPairing q (τ.sampledForestSymbol D a j s p d q.color))
      (torusPairing q fun k =>
        ∑' p : τ.Positions (j + 1), τ.foldedParentSymbol a (j + 1) s p d q.color k) := by
  exact (τ.hasSum_signedForestSymbol a (j + 1) s hZ hD hz d q).congr_fun (fun p =>
    congrArg (torusPairing q) (funext fun k => τ.sampledForestSymbol_eq D a j s hz p d q.color k))

/-- The complete printed endpoint in the sampled fast coordinates. The
distinguished standalone quartic keeps its original fibre. -/
@[expose] noncomputable def preparedParentSampledForestFibre (D : InfraredShellData)
    (a : ℝ) (j : ℕ) (s : ShellHistory (j + 1)) (d : ℕ)
    (q : Probe (j + 2) (2 * (d + 1))) : GN (j + 1) d → ℂ
  | .inl hd => preparedParentChargeForestFibre a j s d q (.inl hd)
  | .inr τ => ∑ γ : Fin (2 * (d + 1)) → Fin 4,
    ∑' p : τ.Positions (j + 1),
      torusPairing (preparedParentChargeProbe q γ) (τ.sampledForestSymbol D a j s p d γ)

/-- Identification at each original printed tree. Absolute convergence
of the placement series follows from D4 through the unsigned norms
of the complete signed placement values. -/
theorem preparedParentSampledForestFibre_eq (D : InfraredShellData)
    (a : ℝ) (j : ℕ) (s : ShellHistory (j + 1))
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1) (d : ℕ)
    (q : Probe (j + 2) (2 * (d + 1))) (τ : GN (j + 1) d) :
    preparedParentSampledForestFibre D a j s d q τ = preparedParentChargeForestFibre a j s d q τ := by
  cases τ with
  | inl hd => rfl
  | inr T =>
    simp only [preparedParentSampledForestFibre, preparedParentChargeForestFibre]
    apply Finset.sum_congr rfl
    intro γ _
    exact tsum_congr (fun p => congrArg (torusPairing (preparedParentChargeProbe q γ))
      (funext fun k => T.sampledForestSymbol_eq D a j s hz p d γ k))

/-- On every positive shell the tested printed step is the sum of the
complete sampled fibres at the prescribed history. The outer sum is
the printed step and the per-tree placement mass is supplied by D4. -/
theorem preparedParentSampledForestFibre_hasSum_of_step (D : InfraredShellData)
    (a : ℝ) (j : ℕ) (s : ShellHistory (j + 1)) (hZ : ∀ i : Fin (j + 2), 1 + (s i).2 ≠ 0)
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1)
    (U : Action (j + 2)) (hU : Functional.Step a (j + 1) s U)
    (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    HasSum (preparedParentSampledForestFibre D a j s d q)
      (∑ γ : Fin (2 * (d + 1)) → Fin 4, U d (preparedParentChargeProbe q γ)) :=
  (preparedParentChargeForestFibre_hasSum_of_step a j s hZ hz U hU d q).congr_fun
    (preparedParentSampledForestFibre_eq D a j s hz d q)

/-- Replay the sampled nontrivial second-shell fibre at independent
prescribed quartic and ratio. This is the printed endpoint of the
comparison in both readout degrees. -/
theorem preparedParentSampledForestFibre_second (D : InfraredShellData)
    (a w z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (hZ : ∀ i : Fin 2, 1 + (![(bareCoordinate a, 0), (w, z)] i).2 ≠ 0)
    (hD : ∀ i : Fin 2, dressingDefined i.val (![(bareCoordinate a, 0), (w, z)] i).2)
    (d : ℕ) (τ : ShellTree 1) (q : Probe 2 (2 * (d + 1))) :
    preparedParentSampledForestFibre D a 0 ![(bareCoordinate a, 0), (w, z)] d q (.inr τ) =
      ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        ∑' p, secondFoldedTerm a w z d τ (preparedParentChargeProbe q γ) p :=
  (preparedParentSampledForestFibre_eq D a 0 _ hz d q (.inr τ)).trans
    (preparedParentChargeForestFibre_second a w z hz hZ hD d τ q)

end TiltedIsing.Impl.Reference.GMT17Printed
