-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingOutputFibre
public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticVertex
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuadraticSeed
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuarticSeed
import TiltedIsing.Impl.RG.JetKernelCanonicalLocal
import Mathlib.Tactic

/-! # Fast-unary address support of the inherited bare plaquette -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- Of the fast unary addresses over a single inherited plaquette,
only the four-leg carry and a single contracted pair can contribute to
the two-leg output. This includes the shell-zero fast children of that
same plaquette in the support test. -/
theorem printedPreparedShellOnePlaquette_inheritedFast_lowForm_eq_zero
    (D : InfraredShellData) (a z w : ℝ) (q : Probe 2 2)
    (k : JetKernelOneStepCanonicalSelfIndex) :
    let S := printedPreparedShellOneSeed D a z
    let τ : ShellTree 0 := ⟨0, fun _ => BareEndpoint.plaquette⟩
    let K := preparedParentPrintedQuarticKernel D 1 (w : ℂ)
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    let O := (S.insert K).contract ((chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s))
    ∀ (i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ}),
      (i.val ≠ .inl .plaquette ∨ ¬ (k.datum.external = 2 ∧ k.datum.pairs = 1)) →
      (O.term (.inr (.inl (k, .inr i.val)))).lowForm 0 (preparedParentCellProbe D q) = 0 := by
  intro S τ K s O i hi
  let g : JetKernelOneStepPairingData chartCellFermi :=
    (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
  let U := S.term i.val
  let d := k.datum
  have hv (α : Fin 2 → JetLeg) (x : Fin 2 → Position) :
      (JetKernel.oneStepCanonicalSelf g k U).value 2 α x = 0 := by
    by_cases he : d.external = 2
    swap
    · exact jetCanonicalSelf_value_eq_zero_of_ne g k U 2 α x (Ne.symm he)
    have hp : 0 < d.pairs := k.pairs_pos
    have hl := jetKernelOneStep_single_word_length d.family
    change (d.family.words 0).length = d.pairs + d.pairs + d.external at hl
    let n := (d.family.words 0).length
    have hlen : n = d.pairs + d.pairs + 2 := hl.trans (by rw [he])
    have hU (b : Fin n → JetLeg) (y : Fin n → Position) : U.value n b y = 0 := by
      by_cases hn : 4 < n
      · exact printedPreparedShellOnePlaquetteFibre_high_value_zero D a z n hn i b y
      have hn4 : n = 4 := by omega
      have hp1 : d.pairs = 1 := by omega
      have hchild : i.val ≠ .inl .plaquette := hi.resolve_right (not_not_intro ⟨he, hp1⟩)
      have hfour (b : Fin 4 → JetLeg) (y : Fin 4 → Position) : U.value 4 b y = 0 := by
        rcases i with ⟨v, ht⟩
        rcases v with e | ⟨m, e⟩ | ⟨j, c, es⟩
        · have hh : e = .plaquette := congrArg (fun t : ShellTree 0 => t.2 0) ht
          subst e
          exact (hchild rfl).elim
        · have hh : e = .plaquette := congrArg (fun t : ShellTree 0 => t.2 0) ht
          subst e
          let G : JetKernelOneStepPairingData chartCellFermi :=
            (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
          let V := (JetKernel.oneStepCanonicalSelf G m (printedPreparedBareTerm a .plaquette)).normalize
            (1 + (z : ℂ))
          have hV : V.value 4 = 0 := by
            funext c u
            simp [V, JetKernel.normalize, barePlaquette_fast_value_four_eq_zero]
          change (printedPreparedReceivingRepresentative D 1 V).value 4 b y = 0
          simp only [receivingRepresentative_value_four_eq_zero D 1 V hV, Pi.zero_apply]
        · have hh : j + 1 = 0 := congrArg Sigma.fst ht
          omega
      revert b y
      rw [hn4]
      exact hfour
    have hinput (y) :
        jetKernelOneStepInputProduct d.family
          (jetKernelOneStepMaskedInput d.family d.mask (fun _ => U)) y = 0 := by
      rw [jetKernelOneStepInputProduct, Fin.prod_univ_one]
      unfold jetKernelOneStepMaskedInput
      split
      · exact hU _ _
      · rfl
    have hsector (b : Fin d.external → JetLeg) (y : Fin d.external → Position) :
        (JetKernel.oneStepCanonicalSelf g k U).value d.external b y = 0 := by
      change (JetKernel.oneStepColorContraction g 1 d (fun _ => U)).value d.external b y = 0
      rw [JetKernel.oneStepColorContraction_value]
      simp [jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
        jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction, hinput]
    revert α x
    rw [← he]
    exact hsector
  change (JetKernel.oneStepCanonicalSelf g k U).lowForm 0 (preparedParentCellProbe D q) = 0
  simp [JetKernel.lowForm, hv]

/-- The inherited plaquette's fast-unary packet sum is exactly the
finite one-pair sum on the prepared all-slow address from shell zero. -/
theorem printedPreparedShellOnePlaquette_inheritedFast_hasSum_onePair
    (D : InfraredShellData) (a z w : ℝ) (q : Probe 2 2) :
    let S := printedPreparedShellOneSeed D a z
    let τ : ShellTree 0 := ⟨0, fun _ => BareEndpoint.plaquette⟩
    let K := preparedParentPrintedQuarticKernel D 1 (w : ℂ)
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    let O := (S.insert K).contract ((chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s))
    HasSum (fun v : JetKernelOneStepCanonicalSelfIndex × {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
      (O.term (.inr (.inl (v.1, .inr v.2.val)))).lowForm 0 (preparedParentCellProbe D q))
      (∑ k : PrintedPreparedPlaquetteOnePair,
        (O.term (.inr (.inl (k.val, .inr (.inl .plaquette))))).lowForm 0
          (preparedParentCellProbe D q)) := by
  classical
  intro S τ K s O
  let I := {i : S.Ix // printedPreparedShellOneTree D a z i = τ}
  let v : I := ⟨.inl .plaquette, rfl⟩
  let f (k : PrintedPreparedPlaquetteOnePair) : JetKernelOneStepCanonicalSelfIndex × I := (k.val, v)
  let F (j : JetKernelOneStepCanonicalSelfIndex × I) :=
    (O.term (.inr (.inl (j.1, .inr j.2.val)))).lowForm 0 (preparedParentCellProbe D q)
  have hf : Function.Injective f := by
    intro i j h
    exact Subtype.ext (congrArg Prod.fst h)
  have hzero (j : JetKernelOneStepCanonicalSelfIndex × I) (hj : j ∉ Set.range f) : F j = 0 := by
    apply printedPreparedShellOnePlaquette_inheritedFast_lowForm_eq_zero D a z w q j.1 j.2
    by_contra! hh
    obtain ⟨hi, he, hp⟩ := hh
    have hc := Finset.mem_range.mp j.1.2.1.property
    have hlength := j.1.datum.total_degree
    have hext := j.1.datum.external_eq
    simp only [Fin.sum_univ_one] at hlength hext
    change j.1.1 + 2 = j.1.datum.pairs + j.1.datum.pairs + j.1.datum.external at hlength
    change j.1.datum.external = j.1.1 - j.1.2.1.val at hext
    let k : PrintedPreparedPlaquetteOnePair := ⟨j.1, by omega, by omega⟩
    exact hj ⟨k, Prod.ext rfl (Subtype.ext hi.symm)⟩
  exact (hf.hasSum_iff hzero).mp (hasSum_fintype (F ∘ f))

private noncomputable def inheritedUnaryAddressEquiv {j : ℕ} {I : Type}
    (child : I → ShellTree j) (τ : ShellTree j) :
    ({i // child i = τ} ⊕ (JetKernelOneStepCanonicalSelfIndex × {i // child i = τ})) ≃
      {i : ContractIx (Unit ⊕ I) // printedPreparedOutputTree child i = .inr (.inl τ)} := by
  let f : ({i // child i = τ} ⊕ (JetKernelOneStepCanonicalSelfIndex × {i // child i = τ})) →
      {i : ContractIx (Unit ⊕ I) // printedPreparedOutputTree child i = .inr (.inl τ)}
    | .inl i => ⟨.inl (.inr i.val), congrArg (fun t : ShellTree j =>
        (Sum.inr (Sum.inl t) : Unit ⊕ ShellTree (j + 1))) i.property⟩
    | .inr i => ⟨.inr (.inl (i.1, .inr i.2.val)), congrArg (fun t : ShellTree j =>
        (Sum.inr (Sum.inl t) : Unit ⊕ ShellTree (j + 1))) i.2.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro (i | i) (k | k) he
    all_goals have h := congrArg Subtype.val he
    · exact congrArg Sum.inl (Subtype.ext (Sum.inr.inj (Sum.inl.inj h)))
    · cases h
    · cases h
    · have hh := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))
      exact congrArg Sum.inr (Prod.ext hh.1 (Subtype.ext (Sum.inr.inj hh.2)))
  · rintro ⟨i, hi⟩
    rcases i with (u | i) | ⟨k, u | i⟩ | ⟨k, d, c⟩
    · cases hi
    · exact ⟨.inl ⟨i, Sum.inl.inj (Sum.inr.inj hi)⟩, Subtype.ext rfl⟩
    · cases hi
    · exact ⟨.inr (k, ⟨i, Sum.inl.inj (Sum.inr.inj hi)⟩), Subtype.ext rfl⟩
    · cases hi

/-- The actual outgoing two-leg unary fibre of an inherited plaquette
is the printed all-slow carry plus one finite signed fast sum. The
retained test and the prescribed quartic are the same in both parts. -/
theorem printedPreparedShellOnePlaquette_output_hasSum_carry_add_onePair (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z : ℝ), |a| < r → |z| ≤ 1 / 96 → ∀ q : Probe 2 2,
      let S := printedPreparedShellOneSeed D a z
      let τ : ShellTree 0 := ⟨0, fun _ => BareEndpoint.plaquette⟩
      let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
      let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
      let K := preparedParentPrintedQuarticKernel D 1 (w : ℂ)
      let O := (S.insert K).contract ((chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s))
      HasSum (fun i :
        {i : O.Ix // printedPreparedOutputTree (printedPreparedShellOneTree D a z) i = .inr (.inl τ)} =>
          (O.term i.val).lowForm 0 (preparedParentCellProbe D q))
        ((printedPreparedFibreFactor 2 * ∑ γ : Fin 2 → Fin 4,
          ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
            (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) 0 γ)) +
          ∑ k : PrintedPreparedPlaquetteOnePair,
            (O.term (.inr (.inl (k.val, .inr (.inl .plaquette))))).lowForm 0
              (preparedParentCellProbe D q)) := by
  obtain ⟨r, hr, H⟩ := printedPreparedShellOneOutput_inheritedCarry_hasSum D
  refine ⟨r, hr, ?_⟩
  intro a w z ha hz q S τ s past K O
  let child := printedPreparedShellOneTree D a z
  let T := {i : ContractIx (Unit ⊕ S.Ix) // printedPreparedOutputTree child i = .inr (.inl τ)}
  let E := inheritedUnaryAddressEquiv child τ
  let F (i : T) := (O.term i.val).lowForm 0 (preparedParentCellProbe D q)
  have hcarry := H a w z ha hz τ 0 q
  have hfast := printedPreparedShellOnePlaquette_inheritedFast_hasSum_onePair D a z w q
  have hsum := HasSum.sum (f := F ∘ E) hcarry hfast
  change HasSum F _
  exact (E.hasSum_iff (f := F)).mp hsum

end TiltedIsing.Impl.Reference.GMT17Printed
