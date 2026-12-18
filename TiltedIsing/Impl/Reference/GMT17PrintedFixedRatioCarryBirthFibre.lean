-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioSuffixFibre
import TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticRemainder
import Mathlib.Tactic

/-! # The actual negative carry as the first signed fibre -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem carry_signed_birth_fibre {I J : Type}
    (K : I ⊕ J → JetKernel chartCellFermi) (M : J → JetKernel chartCellFermi) :
    Nonempty (PrintedFixedRatioSignedFibre K
      (fun i => (K i).add (Sum.elim (fun _ => JetKernel.zero chartCellFermi) M i)) M) := by
  classical
  have hfin (i : I ⊕ J) : Finite {m : J // Sum.inr m = i} :=
    Finite.of_injective (fun _ => PUnit.unit)
      (fun m n _ => Subtype.ext (Sum.inr.inj (m.property.trans n.property.symm)))
  refine ⟨⟨Sum.inr, hfin, ?_⟩⟩
  intro i
  letI := hfin i
  letI := Fintype.ofFinite {m : J // Sum.inr m = i}
  change (∑ m : {m : J // Sum.inr m = i}, M m.val) =
    K i + Sum.elim (fun _ => (0 : JetKernel chartCellFermi)) M i - K i
  rw [add_sub_cancel_left]
  cases i with
  | inl i =>
    letI : IsEmpty {m : J // Sum.inr m = .inl i} := ⟨fun m => Sum.inr_ne_inl m.property⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    rfl
  | inr i =>
    let t : {m : J // Sum.inr m = (Sum.inr i : I ⊕ J)} := ⟨i, rfl⟩
    apply Finset.sum_eq_single t
    · intro m _ hm
      exact (hm (Subtype.ext (Sum.inr.inj m.property))).elim
    · exact fun h => (h (Finset.mem_univ _)).elim

private theorem carry_signed_birth_transport {I J : Type}
    (K F : I ⊕ J → JetKernel chartCellFermi) (M : J → JetKernel chartCellFermi)
    (initial : I ⊕ J → Bool) (T S : KernelRoots chartCellFermi)
    (hT : T = ⟨_, K, initial⟩) (hS : S = ⟨_, F, initial⟩) (hIx : T.Ix = S.Ix)
    (hF : F = fun i => (K i).add (Sum.elim (fun _ => JetKernel.zero chartCellFermi) M i)) :
    Nonempty (PrintedFixedRatioSignedFibre T.term (S.term ∘ Equiv.cast hIx) M) := by
  subst T
  subst S
  subst F
  exact carry_signed_birth_fibre K M

/-- The negative carry is born on exactly the fast addresses of the
common predecessor. The all-slow fibre is empty. -/
theorem printedFixedRatioCarryCut_seedFibre (D : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (j : ℕ) :
    let P := printedFixedRatioSchedule D a w z
    let C := printedFixedRatioCenteredCarrySchedule D a w z
    let S := C.mixed P (j + 2)
    let T := C.mixed P (j + 3)
    let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
    let h := (C.mixed_seed_index_eq P rfl (j + 3)).trans (C.mixed_seed_index_eq P rfl (j + 2)).symm
    let M := printedFixedRatioCarryCutSeed D a w z j
    Nonempty (PrintedFixedRatioSignedFibre (T.inherit ζ (j + 1)).term
      ((S.inherit ζ (j + 1)).term ∘ Equiv.cast (T.inherit_index_eq S h ζ (j + 1))) M.2) := by
  intro P C S T ζ h M
  let R := S.inherit ζ j
  let U := R.insert (P.fresh (j + 1))
  let O := U.contract (P.pair (j + 1))
  let raw (i : PrintedFastIx U.Ix) := (O.term (.inr i)).normalize (ζ (j + 2))
  let K : R.Ix ⊕ PrintedFastIx U.Ix → JetKernel chartCellFermi :=
    Sum.elim (fun i => (R.term i).normalize (ζ (j + 2))) (fun i => C.prepare (j + 2) (raw i))
  let I : R.Ix ⊕ PrintedFastIx U.Ix → Bool :=
    Sum.elim R.initialR (fun i => O.initialR (.inr i))
  let mark (i : PrintedFastIx U.Ix) := preparedParentInheritedQuarticMark D (j + 2) (raw i)
  let F (i : R.Ix ⊕ PrintedFastIx U.Ix) :=
    (K i).add (Sum.elim (fun _ => JetKernel.zero chartCellFermi) mark i)
  have he := printedFixedRatioCarryCut_signed_birth D a w z j
  have hT : T.inherit ζ (j + 1) = ⟨_, K, I⟩ := he.1
  have hS : S.inherit ζ (j + 1) = ⟨_, F, I⟩ := he.2
  let seedOf (V : KernelRoots chartCellFermi) : Σ I : Type, I → JetKernel chartCellFermi :=
    ⟨PrintedFastIx V.Ix, fun i => preparedParentInheritedQuarticMark D (j + 2)
      (((V.contract (P.pair (j + 1))).term (.inr i)).normalize (ζ (j + 2)))⟩
  have hFresh : S.fresh (j + 1) = P.fresh (j + 1) := by
    simp only [S, C, P, PrintedFixedRatioSchedule.mixed, printedFixedRatioCenteredCarrySchedule,
      printedFixedRatioCarryMaskSchedule, printedFixedRatioSchedule, ite_self]
  have hInput : S.input ζ j = U := by
    change R.insert (S.fresh (j + 1)) = R.insert (P.fresh (j + 1))
    rw [hFresh]
  have hSeed : M = (⟨PrintedFastIx U.Ix, mark⟩ : Σ I : Type, I → JetKernel chartCellFermi) :=
    congrArg seedOf hInput
  rw [hSeed]
  exact carry_signed_birth_transport K F mark I (T.inherit ζ (j + 1)) (S.inherit ζ (j + 1))
    hT hS (T.inherit_index_eq S h ζ (j + 1)) rfl

end TiltedIsing.Impl.Reference.GMT17Printed
