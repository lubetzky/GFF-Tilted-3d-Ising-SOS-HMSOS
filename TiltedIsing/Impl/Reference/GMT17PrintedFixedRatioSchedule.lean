-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioInheritedSeed

/-! # Ordered shell replacements with fixed occurrence addresses -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- An inherited family at shell one, with the three positive-shell
operations that can change in the fixed-ratio comparison. The seed
includes the shell-zero preparation. -/
structure PrintedFixedRatioSchedule where
  seed : KernelRoots chartCellFermi
  fresh : ℕ → JetKernel chartCellFermi
  pair : ℕ → JetKernelOneStepPairingData chartCellFermi
  prepare : ℕ → JetKernel chartCellFermi → JetKernel chartCellFermi

/-- Select shell zero by selecting the prepared seed. At a positive
shell the choice of line and fresh endpoint is made at the contraction,
and the choice of projection and inherited subtraction is made at
the receiver. -/
@[expose] noncomputable def PrintedFixedRatioSchedule.inherit
    (S : PrintedFixedRatioSchedule) (ζ : ℕ → ℂ) : ℕ → KernelRoots chartCellFermi
  | 0 => S.seed
  | j + 1 =>
    let R := S.inherit ζ j
    let U := R.insert (S.fresh (j + 1))
    let O := U.contract (S.pair (j + 1))
    let z := ζ (j + 2)
    ⟨R.Ix ⊕ PrintedFastIx U.Ix,
      Sum.elim (fun i => (R.term i).normalize z)
        (fun i => S.prepare (j + 2) ((O.term (.inr i)).normalize z)),
      Sum.elim R.initialR (fun i => O.initialR (.inr i))⟩

/-- Use the inherited prepared terms and the prescribed fresh quartic
at the shell being observed. -/
@[expose] noncomputable def PrintedFixedRatioSchedule.input
    (S : PrintedFixedRatioSchedule) (ζ : ℕ → ℂ) (j : ℕ) : KernelRoots chartCellFermi :=
  (S.inherit ζ j).insert (S.fresh (j + 1))

/-- Replacing shell data preserves every ordered child and fast
contraction address. The seed address type is shared. -/
theorem PrintedFixedRatioSchedule.inherit_index_eq
    (S T : PrintedFixedRatioSchedule) (h : S.seed.Ix = T.seed.Ix)
    (ζ : ℕ → ℂ) (j : ℕ) :
    (S.inherit ζ j).Ix = (T.inherit ζ j).Ix := by
  induction j with
  | zero => exact h
  | succ j ih =>
    exact congrArg (fun I : Type => I ⊕ PrintedFastIx (Unit ⊕ I)) ih

/-- Use the first schedule's addresses for both families. In a
branch, the ordered telescope can now select either term at the
same occurrence without changing the datum or its factorial. -/
@[expose] noncomputable def PrintedFixedRatioSchedule.sides
    (S T : PrintedFixedRatioSchedule) (h : S.seed.Ix = T.seed.Ix)
    (ζ : ℕ → ℂ) (l : ℕ) :
    Σ I : Type, (I → JetKernel chartCellFermi) × (I → JetKernel chartCellFermi) :=
  let R := S.input ζ (l - 1)
  let U := T.input ζ (l - 1)
  let eq : R.Ix = U.Ix :=
    congrArg (fun I : Type => Unit ⊕ I) (S.inherit_index_eq T h ζ (l - 1))
  ⟨R.Ix, R.term, U.term ∘ Equiv.cast eq⟩

/-- Retain the canonical operations strictly before `cut` and the
printed operations from `cut` onwards. Adjacent cuts exchange one shell.
The inherited seed bundles the upper endpoint and its first preparation. -/
@[expose] noncomputable def PrintedFixedRatioSchedule.mixed
    (canonical printed : PrintedFixedRatioSchedule) (cut : ℕ) : PrintedFixedRatioSchedule :=
  ⟨if cut = 0 then printed.seed else canonical.seed,
    fun l => if l < cut then canonical.fresh l else printed.fresh l,
    fun l => if l < cut then canonical.pair l else printed.pair l,
    fun l => if l < cut then canonical.prepare l else printed.prepare l⟩

/-- Every mixed cut uses the common seed address type, including the
upper endpoint replacement. -/
theorem PrintedFixedRatioSchedule.mixed_seed_index_eq
    (canonical printed : PrintedFixedRatioSchedule) (h : canonical.seed.Ix = printed.seed.Ix)
    (cut : ℕ) :
    (canonical.mixed printed cut).seed.Ix = printed.seed.Ix := by
  by_cases hc : cut = 0 <;> simp [PrintedFixedRatioSchedule.mixed, hc, h]

/-- The inherited family through shell `j+1` depends only on
the earlier insertions and lines and the preparations through the receiver. -/
theorem PrintedFixedRatioSchedule.inherit_congr
    (S T : PrintedFixedRatioSchedule) (ζ : ℕ → ℂ) (j : ℕ) (hseed : S.seed = T.seed)
    (hfresh : ∀ l ≤ j, S.fresh l = T.fresh l)
    (hpair : ∀ l ≤ j, S.pair l = T.pair l)
    (hprepare : ∀ l ≤ j + 1, S.prepare l = T.prepare l) :
    S.inherit ζ j = T.inherit ζ j := by
  induction j with
  | zero => exact hseed
  | succ j ih =>
    have hR := ih (fun l hl => hfresh l (Nat.le_succ_of_le hl))
      (fun l hl => hpair l (Nat.le_succ_of_le hl)) (fun l hl => hprepare l (Nat.le_succ_of_le hl))
    let step (R : KernelRoots chartCellFermi) (B : JetKernel chartCellFermi)
        (g : JetKernelOneStepPairingData chartCellFermi)
        (f : JetKernel chartCellFermi → JetKernel chartCellFermi) : KernelRoots chartCellFermi :=
      let U := R.insert B
      let O := U.contract g
      ⟨R.Ix ⊕ PrintedFastIx U.Ix,
        Sum.elim (fun i => (R.term i).normalize (ζ (j + 2)))
          (fun i => f ((O.term (.inr i)).normalize (ζ (j + 2)))),
        Sum.elim R.initialR (fun i => O.initialR (.inr i))⟩
    change step (S.inherit ζ j) (S.fresh (j + 1)) (S.pair (j + 1)) (S.prepare (j + 2)) =
      step (T.inherit ζ j) (T.fresh (j + 1)) (T.pair (j + 1)) (T.prepare (j + 2))
    rw [hR, hfresh _ le_rfl, hpair _ le_rfl, hprepare _ le_rfl]

/-- At receiver `j+2` the projection and inherited subtraction act on
the same raw fast kernels. The adjoining cuts agree at all earlier
shells. The all-slow inherited addresses have no replacement at this cut. -/
theorem PrintedFixedRatioSchedule.mixed_receiving_birth
    (canonical printed : PrintedFixedRatioSchedule) (ζ : ℕ → ℂ) (j : ℕ) :
    let S := canonical.mixed printed (j + 2)
    let T := canonical.mixed printed (j + 3)
    let R := S.inherit ζ j
    let U := R.insert (canonical.fresh (j + 1))
    let O := U.contract (canonical.pair (j + 1))
    let raw (i : PrintedFastIx U.Ix) := (O.term (.inr i)).normalize (ζ (j + 2))
    let next (prep : JetKernel chartCellFermi → JetKernel chartCellFermi) :
        KernelRoots chartCellFermi :=
      ⟨R.Ix ⊕ PrintedFastIx U.Ix,
        Sum.elim (fun i => (R.term i).normalize (ζ (j + 2))) (fun i => prep (raw i)),
        Sum.elim R.initialR (fun i => O.initialR (.inr i))⟩
    S.inherit ζ (j + 1) = next (printed.prepare (j + 2)) ∧
      T.inherit ζ (j + 1) = next (canonical.prepare (j + 2)) := by
  intro S T R U O raw next
  have hcut : j + 1 < j + 2 := Nat.lt_succ_self _
  have hcut' : j + 2 < j + 3 := Nat.lt_succ_self _
  have hR : T.inherit ζ j = R :=
    T.inherit_congr S ζ j (by simp [S, T, mixed])
      (fun l hl => by simp [S, T, mixed, (Nat.lt_succ_of_le (Nat.le_succ_of_le hl) : l < j + 2),
        (Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le hl)) : l < j + 3)])
      (fun l hl => by simp [S, T, mixed, (Nat.lt_succ_of_le (Nat.le_succ_of_le hl) : l < j + 2),
        (Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le hl)) : l < j + 3)])
      (fun l hl => by simp [S, T, mixed, (Nat.lt_succ_of_le hl : l < j + 2),
        (Nat.lt_succ_of_le (Nat.le_succ_of_le hl) : l < j + 3)])
  let step (P : KernelRoots chartCellFermi) (L : PrintedFixedRatioSchedule) :
      KernelRoots chartCellFermi :=
    let V := P.insert (L.fresh (j + 1))
    let W := V.contract (L.pair (j + 1))
    ⟨P.Ix ⊕ PrintedFastIx V.Ix,
      Sum.elim (fun i => (P.term i).normalize (ζ (j + 2)))
        (fun i => L.prepare (j + 2) ((W.term (.inr i)).normalize (ζ (j + 2)))),
      Sum.elim P.initialR (fun i => W.initialR (.inr i))⟩
  change step R S = _ ∧ step (T.inherit ζ j) T = _
  rw [hR]
  have hfS : S.fresh (j + 1) = canonical.fresh (j + 1) := ite_eq_left hcut
  have hfT : T.fresh (j + 1) = canonical.fresh (j + 1) := ite_eq_left (hcut.trans hcut')
  have hgS : S.pair (j + 1) = canonical.pair (j + 1) := ite_eq_left hcut
  have hgT : T.pair (j + 1) = canonical.pair (j + 1) := ite_eq_left (hcut.trans hcut')
  have hpS : S.prepare (j + 2) = printed.prepare (j + 2) := ite_eq_right (Nat.lt_irrefl _)
  have hpT : T.prepare (j + 2) = canonical.prepare (j + 2) := ite_eq_left hcut'
  exact ⟨by dsimp only [step, next, raw, O, U]; rw [hfS, hgS, hpS],
    by dsimp only [step, next, raw, O, U]; rw [hfT, hgT, hpT]⟩

/-- At observation shell `j+1`, the cuts start at the printed
contraction and end at the canonical contraction. The final cut lies
strictly after the observation shell. -/
theorem PrintedFixedRatioSchedule.mixed_endpoints
    (canonical printed : PrintedFixedRatioSchedule) (ζ : ℕ → ℂ) (j : ℕ) :
    (canonical.mixed printed 0).input ζ j = printed.input ζ j ∧
      (canonical.mixed printed (j + 2)).input ζ j = canonical.input ζ j := by
  constructor
  · let S := canonical.mixed printed 0
    have hR : S.inherit ζ j = printed.inherit ζ j :=
      S.inherit_congr printed ζ j (by simp [S, mixed])
        (fun l _ => by simp [S, mixed]) (fun l _ => by simp [S, mixed])
        (fun l _ => by simp [S, mixed])
    change S.input ζ j = _
    unfold input
    rw [hR]
    simp [S, mixed]
  · let S := canonical.mixed printed (j + 2)
    have hlt (l : ℕ) (hl : l ≤ j + 1) : l < j + 2 := Nat.lt_succ_of_le hl
    have hR : S.inherit ζ j = canonical.inherit ζ j :=
      S.inherit_congr canonical ζ j (by simp [S, mixed])
        (fun l hl => by simp [S, mixed, hlt l (Nat.le_succ_of_le hl)])
        (fun l hl => by simp [S, mixed, hlt l (Nat.le_succ_of_le hl)])
        (fun l hl => by simp [S, mixed, hlt l hl])
    change S.input ζ j = _
    unfold input
    rw [hR]
    simp [S, mixed, hlt (j + 1) le_rfl]

/-- The pure printed schedule is the same recursive family used for
the printed fibre theorem. -/
@[expose] noncomputable def printedFixedRatioSchedule
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) : PrintedFixedRatioSchedule :=
  ⟨printedPreparedShellOneSeed D a (z 1), fun l => preparedParentPrintedQuarticKernel D l (w l),
    printedFixedRatioReceivingPair D w z, printedPreparedReceivingRepresentative D⟩

theorem printedFixedRatioSchedule_inherit_eq
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (j : ℕ) :
    (printedFixedRatioSchedule D a w z).inherit (fun l => 1 + (z l : ℂ)) j =
      printedPreparedReceivingRoots D a w z j := by
  let S := printedFixedRatioSchedule D a w z
  let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
  change S.inherit ζ j = _
  induction j with
  | zero => rfl
  | succ j ih =>
    let step (R : KernelRoots chartCellFermi) : KernelRoots chartCellFermi :=
      let U := R.insert (S.fresh (j + 1))
      let O := U.contract (S.pair (j + 1))
      ⟨R.Ix ⊕ PrintedFastIx U.Ix, Sum.elim (fun i => (R.term i).normalize (ζ (j + 2)))
        (fun i => S.prepare (j + 2) ((O.term (.inr i)).normalize (ζ (j + 2)))),
        Sum.elim R.initialR (fun i => O.initialR (.inr i))⟩
    change step (S.inherit ζ j) = step (printedPreparedReceivingRoots D a w z j)
    rw [ih]

theorem printedFixedRatioSchedule_input_eq
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (j : ℕ) :
    (printedFixedRatioSchedule D a w z).input (fun l => 1 + (z l : ℂ)) j =
      printedFixedRatioInput D a w z j := by
  unfold PrintedFixedRatioSchedule.input
  rw [printedFixedRatioSchedule_inherit_eq]
  rfl

end TiltedIsing.Impl.Reference.GMT17Printed
