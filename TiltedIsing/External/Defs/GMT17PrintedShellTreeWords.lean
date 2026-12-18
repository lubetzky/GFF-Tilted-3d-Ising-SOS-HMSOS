-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import TiltedIsing.External.Defs.GMT17NativePosition
public import TiltedIsing.External.Defs.GMT17PrintedBareEndpointWords
public import TiltedIsing.External.Defs.GMT17PrintedContractChildren
public import TiltedIsing.External.Defs.GMT17PrintedLocalWord
public import TiltedIsing.External.Defs.GMT17PrintedPlacedChildren
public import TiltedIsing.External.Defs.GMT17PrintedPrepareWord
public import TiltedIsing.External.Defs.GMT17PrintedShellHistory
public import TiltedIsing.External.Defs.GMT17PrintedShellTree
public import TiltedIsing.External.Defs.GMT17PrintedShellTreePositions
public import TiltedIsing.External.Defs.GMT17PrintedTreeWords

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native
end TiltedIsing.Impl.Reference.GMT17Native

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- Recursive word evaluation of (6.58), p. 58. Each inherited tree is
renormalized before the parent connects it. A local endpoint enters
with the already rescaled λ appearing in (6.47), p. 53. The
normalization Z₀=1, Zₕ₋₁=Zₕ(1+zₕ) in (6.40) cancels from the
line in normalized coordinates, leaving `dressedLine`. -/
noncomputable def ShellTree.words (a : ℝ) :
    (j : ℕ) → ShellHistory j → (τ : ShellTree j) → Position → τ.Positions j → TreeWords
  | 0, s, ⟨k, children⟩, x, p =>
    placedChildren (P := fun _ : Fin (k + 1) => Unit) 0 (s 0).2 x p
      (fun i y _ => (children i).words a y)
  | j + 1, s, .inl τ, x, p =>
    contractChildren (j + 1) (s (Fin.last _)).2 (s := 0) fun _ =>
      (words a j (s ∘ Fin.castSucc) τ x p).flatMap (prepareWord (s (Fin.last _)).2)
  | j + 1, s, .inr ⟨k, children⟩, x, p =>
    let here := s (Fin.last _)
    let P := fun c : Unit ⊕ ShellTree j =>
      match c with
      | .inl _ => Unit
      | .inr τ => Positions j τ
    placedChildren (P := fun i : Fin (k + 2) => P (children i)) (j + 1) here.2 x p fun i =>
      match (motive := (c : Unit ⊕ ShellTree j) → Position → P c → TreeWords) children i with
      | .inl _ => fun y _ => localWord here.1 y
      | .inr τ => fun y u =>
        (words a j (s ∘ Fin.castSucc) τ y u).flatMap (prepareWord here.2)

end TiltedIsing.Impl.Reference.GMT17Printed
