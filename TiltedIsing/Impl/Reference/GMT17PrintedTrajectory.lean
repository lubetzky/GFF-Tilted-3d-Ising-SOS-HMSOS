-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTreeValue
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Tactic

/-! # Tested mass-independent trajectory of GMT17 (6.50)–(6.53) -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The successor in (6.52), pp. 53–54, and its whole-tree sum (6.57),
p. 58. The sum is tested in each positive even degree. -/
def Step (a : ℝ) (j : ℕ) (s : ShellHistory j) (U : Action (j + 1)) : Prop :=
  ∀ d q, ∃ t : GN j d → ℂ, (∀ τ, TreeValue a j s d τ q (t τ)) ∧ HasSum t (U d q)

/-- The zero-source P₀ trajectory of (6.50)–(6.53), pp. 53–54,
with the local jets of (6.17), (6.21), (6.33), pp. 49–51.
The actions are on slow fields, the initial action is the phased
bare potential, and (w_j) is the normalized quartic of (6.49).
As in Remark 14, p. 54, these clauses use only the mass-independent
zero-source flow, after the plane prescription of p. 47. -/
def HasPrintedTrajectory (a : ℝ) (w : ℕ → ℝ) : Prop :=
  ∃ (V : (j : ℕ) → Action j) (ell z : ℕ → ℝ),
    V 0 = bare a ∧
    ∀ j, Jets j (V j) (ell j) (z j) ∧
      1 + z j ≠ 0 ∧ w j = ell j / (1 + z j)^2 ∧
      Step a j (fun i => (w i.val, z i.val)) (V (j + 1))

/-- The whole-tree sum of (6.57), p. 58, determines the successor
on every probe for a common incoming history. -/
theorem Step.unique {a j s U U'} (h : Step a j s U) (h' : Step a j s U') : U = U' := by
  funext d q
  obtain ⟨t, ht, hs⟩ := h d q
  obtain ⟨u, hu, hs'⟩ := h' d q
  have he : t = u := funext fun τ => (ht τ).unique (hu τ)
  exact hs.unique (he.symm ▸ hs')

private def shellTree_onePlaquette : (j : ℕ) → ShellTree j
  | 0 => ⟨0, fun _ => .plaquette⟩
  | j + 1 => Sum.inl (shellTree_onePlaquette j)

private theorem trivialPart_hasSum {j : ℕ} {w : ℝ} (d : ℕ)
    (q : Probe (j + 2) (2 * (d + 1))) {t : PLift (d = 1) → ℂ}
    (ht : ∀ h, t h = localQuartic (j + 2) w d q) :
    HasSum t (localQuartic (j + 2) w d q) := by
  match d with
  | 0 =>
    have he : t = fun _ => 0 := funext ht
    simpa only [he, localQuartic] using (hasSum_zero : HasSum (fun _ : PLift (0 = 1) => (0 : ℂ)) 0)
  | 1 =>
    let b : PLift (1 = 1) := ⟨rfl⟩
    rw [← ht b]
    exact hasSum_single b fun k hk => False.elim (hk (Subsingleton.elim k b))
  | d + 2 =>
    have he : t = fun _ => 0 := funext ht
    simpa only [he, localQuartic] using
      (hasSum_zero : HasSum (fun _ : PLift (d + 2 = 1) => (0 : ℂ)) 0)

/-- Below the top, the convention with the trivial tree is equivalent
to the sum over the other trees plus the explicit normalized all-slow
carry of (6.47), (6.52), pp. 53–54, in quartic degree. -/
theorem Step.inner_iff_explicit_carry {a j s U} :
    Step a (j + 1) s U ↔
      ∀ d q, ∃ t : ShellTree (j + 1) → ℂ,
        (∀ τ, TreeValue a (j + 1) s d (Sum.inr τ) q (t τ)) ∧
        HasSum t (U d q - localQuartic (j + 2) (s (Fin.last _)).1 d q) := by
  classical
  constructor
  · intro h d q
    obtain ⟨t, ht, hs⟩ := h d q
    have hcarry : HasSum (t ∘ Sum.inl) (localQuartic (j + 2) (s (Fin.last _)).1 d q) := by
      apply trivialPart_hasSum
      intro b
      have he := b.down
      subst d
      cases b
      exact (ht (GN.trivial j)).trivial_eq
    have hrem := hs.summable.comp_injective Sum.inr_injective
    have hu := hs.unique (hcarry.sum hrem.hasSum)
    refine ⟨t ∘ Sum.inr, fun τ => ht (Sum.inr τ), ?_⟩
    convert hrem.hasSum using 1
    rw [hu, add_sub_cancel_left]
  · intro h d q
    obtain ⟨t, ht, hs⟩ := h d q
    let carry := localQuartic (j + 2) (s (Fin.last _)).1 d q
    let all : GN (j + 1) d → ℂ := Sum.elim (fun _ => carry) t
    refine ⟨all, ?_, ?_⟩
    · intro τ
      rcases τ with b | tree
      · have hdress := (ht (shellTree_onePlaquette (j + 1))).1
        have he := b.down
        subst d
        cases b
        exact ⟨hdress, rfl⟩
      · exact ht tree
    · have hc : HasSum (all ∘ Sum.inl) carry :=
        trivialPart_hasSum d q (fun _ => rfl)
      have hts : HasSum (all ∘ Sum.inr) (U d q - carry) := hs
      change HasSum (fun τ : PLift (d = 1) ⊕ ShellTree (j + 1) => all τ) (U d q)
      simpa only [add_sub_cancel] using hc.sum hts

/-- At a fixed bare coupling every tested action and both readouts
are determined recursively by their preceding prefix. -/
theorem printedHistory_unique {a : ℝ} {w w' ell ell' z z' : ℕ → ℝ}
    {V V' : (j : ℕ) → Action j} (h0 : V 0 = bare a) (h0' : V' 0 = bare a)
    (h : ∀ j, Jets j (V j) (ell j) (z j) ∧ 1 + z j ≠ 0 ∧
      w j = ell j / (1 + z j)^2 ∧ Step a j (fun i => (w i.val, z i.val)) (V (j + 1)))
    (h' : ∀ j, Jets j (V' j) (ell' j) (z' j) ∧ 1 + z' j ≠ 0 ∧
      w' j = ell' j / (1 + z' j)^2 ∧ Step a j (fun i => (w' i.val, z' i.val)) (V' (j + 1)))
    (j : ℕ) : V j = V' j ∧ ell j = ell' j ∧ z j = z' j ∧ w j = w' j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hV : V j = V' j := by
      cases j with
      | zero => exact h0.trans h0'.symm
      | succ k =>
        have hs : (fun i : Fin (k + 1) => (w i.val, z i.val)) =
            fun i => (w' i.val, z' i.val) := by
          funext i
          have hi := ih i.val i.isLt
          exact Prod.ext hi.2.2.2 hi.2.2.1
        exact (h k).2.2.2.unique (hs.symm ▸ (h' k).2.2.2)
    obtain ⟨he, hz⟩ := (h j).1.unique (hV.symm ▸ (h' j).1)
    refine ⟨hV, he, hz, ?_⟩
    rw [(h j).2.2.1, (h' j).2.2.1, he, hz]

/-- In particular the scalar witness of (6.53), p. 54, is unique
whenever it exists. -/
theorem HasPrintedTrajectory.unique {a w w'} (h : HasPrintedTrajectory a w)
    (h' : HasPrintedTrajectory a w') : w = w' := by
  obtain ⟨V, ell, z, h0, h⟩ := h
  obtain ⟨V', ell', z', h0', h'⟩ := h'
  exact funext fun j => (printedHistory_unique h0 h0' h h' j).2.2.2

/-- The identity trajectory at zero plaquette coupling. -/
theorem hasPrintedTrajectory_zero : HasPrintedTrajectory 0 (fun _ => 0) := by
  refine ⟨fun _ _ _ => 0, fun _ => 0, fun _ => 0, bare_zero.symm, ?_⟩
  intro j
  refine ⟨jets_zero j, by norm_num, by simp, ?_⟩
  intro d q
  exact ⟨fun _ => 0, fun τ => TreeValue.zero j d τ q, hasSum_zero⟩

/-- The top jets of any initialized history in (6.50), p. 54. -/
theorem printed_initial_jets {a : ℝ} {V : Action 0} {ell z : ℝ}
    (h0 : V = bare a) (h : Jets 0 V ell z) : ell = bareCoordinate a ∧ z = 0 :=
  h.unique (h0.symm ▸ bare_jets a)

/-- At the first shell the input kinetic ratio is zero and the
input quartic is the value in (6.50), p. 54. The two output jets
belong to the very same whole-tree action. -/
theorem HasPrintedTrajectory.first_readout {a w} (h : HasPrintedTrajectory a w) :
    w 0 = bareCoordinate a ∧
    ∃ (U : Action 1) (ell z : ℝ),
      Step a 0 (fun _ => (bareCoordinate a, 0)) U ∧
      Jets 1 U ell z ∧ 1 + z ≠ 0 ∧ w 1 = ell / (1 + z)^2 := by
  obtain ⟨V, ell, z, h0, h⟩ := h
  obtain ⟨he, hz⟩ := printed_initial_jets h0 (h 0).1
  have hw : w 0 = bareCoordinate a := by
    rw [(h 0).2.2.1, he, hz]
    simp
  refine ⟨hw, V 1, ell 1, z 1, ?_, (h 1).1, (h 1).2.1, (h 1).2.2.1⟩
  have hs : (fun i : Fin 1 => (w i.val, z i.val)) = fun _ => (bareCoordinate a, 0) := by
    funext i
    have hi : i.val = 0 := by omega
    rw [hi, hw, hz]
  exact hs ▸ (h 0).2.2.2

end TiltedIsing.Impl.Reference.GMT17Printed
