-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceQuotientProjection
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalDatumReadout
import Mathlib.Tactic

/-! # The canonical self indices are the contracted one-input data

A copy of the private equivalence of `CoefficientRgReferencePeriodizedSelf` (the module keeps
it private): `z ↦ z.datum` is a bijection from `JetKernelOneStepCanonicalSelfIndex` onto the colour
data of arity one with a positive number of pairs. -/

public section

open Classical

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

theorem selfIndex_datum_injective :
    Function.Injective (fun z : JetKernelOneStepCanonicalSelfIndex => z.datum) := by
  rintro ⟨f, c, S, b⟩ ⟨f', c', S', b'⟩ h
  have hd := congrArg (fun d : JetKernelOneStepColorDatum 1 => d.degree 0) h
  change f = f' at hd
  subst f'
  have he := congrArg (fun d : JetKernelOneStepColorDatum 1 => d.retained 0) h
  change f - c.val = f - c'.val at he
  have hc : c = c' := Subtype.ext (by
    have h₁ := Finset.mem_range.mp c.property
    have h₂ := Finset.mem_range.mp c'.property
    omega)
  subst c'
  have hE := congrArg (jetKernelOneStepCanonicalEquiv (by omega : 0 < 1)) h
  change (⟨(fun _ => f), ⟨(fun _ => f - c.val), _⟩, S, b⟩ :
    JetKernelOneStepCanonicalIndex 1) = ⟨(fun _ => f), ⟨(fun _ => f - c.val), _⟩, S', b'⟩ at hE
  obtain ⟨hS, hb⟩ := Sigma.mk.inj_iff.mp (heq_iff_eq.mp (Sigma.mk.inj_iff.mp
    (heq_iff_eq.mp (Sigma.mk.inj_iff.mp hE).2)).2)
  subst S'
  cases heq_iff_eq.mp hb
  rfl

theorem selfIndex_exists_of_pairs_pos
    (d : JetKernelOneStepColorDatum 1) (hp : 0 < d.pairs) :
    ∃ z : JetKernelOneStepCanonicalSelfIndex, z.datum = d := by
  obtain ⟨f, e, S, b, hd⟩ :
      ∃ f e S b, d = jetKernelOneStepDatumOfFiber (by omega : 0 < 1) f e S b := by
    exact ⟨d.degree, d.retained, d.selection, ⟨d.color, d.balanced, d.nonconstant, d.even⟩, by cases d; rfl⟩
  rw [hd] at hp ⊢
  clear hd
  generalize hf₀ : f 0 = n
  generalize he₀ : e 0 = m
  obtain rfl : f = fun _ => n := funext fun i => (congrArg f (Subsingleton.elim i 0)).trans hf₀
  obtain rfl : e = fun _ => m := funext fun i => (congrArg e (Subsingleton.elim i 0)).trans he₀
  let A := jetKernelOneStepDatumOfFiber (by omega : 0 < 1) (fun _ => n) (fun _ => m) S b
  change 0 < A.pairs at hp
  have ht := A.total_degree
  have he := A.external_eq
  have hn : 2 ≤ A.external := A.nonconstant
  simp only [Fin.sum_univ_one] at ht he
  change n + 2 = A.pairs + A.pairs + A.external at ht
  change A.external = m at he
  have hm : m ≤ n := by omega
  let c : {c // c ∈ Finset.range (n + 1)} := ⟨n - m, Finset.mem_range.mpr (by omega)⟩
  have hc : n - c.val = m := by dsimp [c]; omega
  have hpack : ∀ j (T : JetKernelOneStepSelections (fun _ : Fin 1 => n + 2) (fun _ => j))
      (b' : JetKernelOneStepColorFiber (fun _ : Fin 1 => n) (fun _ => j) T),
      n - c.val = j →
      ∃ z : JetKernelOneStepCanonicalSelfIndex,
        z.datum = jetKernelOneStepDatumOfFiber (by omega : 0 < 1) (fun _ => n) (fun _ => j) T b' := by
    intro j T b' h
    subst j
    exact ⟨⟨n, c, T, b'⟩, rfl⟩
  exact hpack m S b hc

/-- The canonical self index is equivalent to the contracted one-input data. -/
@[expose] noncomputable def selfIndexEquiv :
    JetKernelOneStepCanonicalSelfIndex ≃ JetKernelOneStepSelfColorDatum :=
  Equiv.ofBijective (fun z => ⟨z.datum, z.pairs_pos⟩) ⟨
    fun _ _ h => selfIndex_datum_injective (congrArg Subtype.val h),
    fun d => by
      obtain ⟨z, hz⟩ := selfIndex_exists_of_pairs_pos d.val d.property
      exact ⟨z, Subtype.ext hz⟩⟩

end TiltedIsing.Impl.Reference.Packet7R1
