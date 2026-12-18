-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.FirstFiberActivity
public import TiltedIsing.Impl.Tetris.QuotientTruncationNode

@[expose] public section

open Filter Topology
open TiltedIsing.Impl.Tetris

namespace TiltedIsing.Impl.Sos

/-- The actual quotient one-step fiber restricted to the original SOS monotonicity condition.
The coordinate swap turns original `x₃` monotonicity into `AntitoneIn 1`. -/
abbrev SosInnerQuotientFiber (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) :=
  {q : QuotientOneStepFiber Q h // AntitoneIn 1 q.1}

/-- The reference graph is an SOS candidate in the inner quotient fiber. -/
theorem innerReferenceGraph_antitone (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M) :
    AntitoneIn 1 (sosSpin (innerReferenceHeight n Θ₁ Θ₂ M H).1) := by
  have hgraph : innerGasCoordinateSwap H.1 =
      sosSpin (innerReferenceHeight n Θ₁ Θ₂ M H).1 := by
    rw [innerH_coordinateSwap_eq_graph n Θ₁ Θ₂ M H]
    rfl
  rw [← hgraph]
  intro c
  rcases c with ⟨x₁, x₂, x₃⟩
  change H.1 (x₁, x₃, x₂ + 1) ≤ H.1 (x₁, x₃, x₂)
  have hHgraph := H.2.2.1 (x₁, x₃)
  rw [hHgraph x₂, hHgraph (x₂ + 1)]
  by_cases hz : x₂ < TiltedIsing.columnHeight H.1 (x₁, x₃)
  · simp [hz]
  · have hz' : ¬ x₂ + 1 < TiltedIsing.columnHeight H.1 (x₁, x₃) := by omega
    simp [hz, hz']

/-- The reference state in the restricted inner quotient fiber. -/
noncomputable def sosInnerReferenceState (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q)
    (hmono : AntitoneIn 1 (sosSpin h.1)) : SosInnerQuotientFiber Q h :=
  ⟨quotientGraphFiberState Q h, hmono⟩

/-- A restricted candidate together with the source distance cutoff. -/
abbrev SosInnerQuotientCutoff (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (J : ℕ) :=
  {q : SosInnerQuotientFiber Q h // QuotientFiberTruncation Q h J q.1.1}

/-- The restricted SOS quotient cutoff is finite, since it lies in the generic cutoff. -/
theorem sosInnerQuotientCutoff_finite (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (J : ℕ) : Finite (SosInnerQuotientCutoff Q h J) := by
  classical
  letI : Finite {q : QuotientOneStepFiber Q h // QuotientFiberTruncation Q h J q.1} :=
    quotientOneStepFiber_cutoff_finite Q h J
  apply Finite.of_injective
    (fun q : SosInnerQuotientCutoff Q h J =>
      (⟨q.1.1, q.2⟩ : {s : QuotientOneStepFiber Q h //
        QuotientFiberTruncation Q h J s.1}))
  intro q r hqr
  apply Subtype.ext
  apply Subtype.ext
  change q.1.1 = r.1.1
  exact congrArg (fun s : {q : QuotientOneStepFiber Q h //
    QuotientFiberTruncation Q h J q.1} => s.1) hqr

/-- The finite set of SOS quotient states satisfying the distance cutoff. -/
noncomputable def sosInnerQuotientCutoffFinset (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (J : ℕ) : Finset (SosInnerQuotientFiber Q h) := by
  classical
  letI : Finite (SosInnerQuotientCutoff Q h J) := sosInnerQuotientCutoff_finite Q h J
  letI : Fintype (SosInnerQuotientCutoff Q h J) := Fintype.ofFinite _
  exact Finset.univ.image (Subtype.val : SosInnerQuotientCutoff Q h J →
    SosInnerQuotientFiber Q h)

/-- Membership in the restricted cutoff is exactly the source distance condition. -/
theorem mem_sosInnerQuotientCutoffFinset (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (J : ℕ) (q : SosInnerQuotientFiber Q h) :
    q ∈ sosInnerQuotientCutoffFinset Q h J ↔
      QuotientFiberTruncation Q h J q.1.1 := by
  classical
  letI : Finite (SosInnerQuotientCutoff Q h J) := sosInnerQuotientCutoff_finite Q h J
  letI : Fintype (SosInnerQuotientCutoff Q h J) := Fintype.ofFinite _
  constructor
  · intro hq
    change q ∈ Finset.univ.image (Subtype.val : SosInnerQuotientCutoff Q h J →
      SosInnerQuotientFiber Q h) at hq
    rcases Finset.mem_image.mp hq with ⟨r, _, hr⟩
    have hval : r.1 = q := hr
    simpa [hval] using r.2
  · intro hcut
    change q ∈ Finset.univ.image (Subtype.val : SosInnerQuotientCutoff Q h J →
      SosInnerQuotientFiber Q h)
    apply Finset.mem_image.mpr
    exact ⟨⟨q, hcut⟩, Finset.mem_univ _, rfl⟩

/-- Increasing, nonempty, exhaustive finite cutoffs of the SOS-restricted quotient fiber. -/
noncomputable def sosInnerQuotientCutoffs (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (hmono : AntitoneIn 1 (sosSpin h.1)) :
    QuotientFiniteCutoffs (SosInnerQuotientFiber Q h) where
  sets := sosInnerQuotientCutoffFinset Q h
  nonempty := by
    intro J
    refine ⟨sosInnerReferenceState Q h hmono, ?_⟩
    apply (mem_sosInnerQuotientCutoffFinset Q h J _).2
    intro x k hfar
    rfl
  increasing := by
    intro J q hq
    apply (mem_sosInnerQuotientCutoffFinset Q h (J + 1) q).2
    intro x k hfar
    apply (mem_sosInnerQuotientCutoffFinset Q h J q).1 hq x k
    omega
  exhausting := by
    intro q
    obtain ⟨J, hJ⟩ := quotientOneStepFiber_eventually_cutoff Q h q.1
    exact ⟨J, (mem_sosInnerQuotientCutoffFinset Q h J q).2 hJ⟩

/-- The Boltzmann weight on the actual SOS-restricted quotient fiber. -/
noncomputable def sosInnerQuotientWeight (β : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (q : SosInnerQuotientFiber Q h) : ℝ :=
  quotientFiberBoltzmannWeight β Q h q.1

/-- A positive summable quotient weight remains summable after imposing the SOS candidate
predicate. -/
theorem sosInnerQuotientWeight_summable (β : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q)
    (hsummable : Summable (quotientFiberBoltzmannWeight β Q h)) :
    Summable (sosInnerQuotientWeight β Q h) := by
  classical
  let P : QuotientOneStepFiber Q h → Prop := fun q => AntitoneIn 1 q.1
  have hindicator : Summable (Set.indicator {q | P q}
      (quotientFiberBoltzmannWeight β Q h)) :=
    hsummable.of_nonneg_of_le
      (fun q => by
        by_cases hq : P q
        · simp [Set.indicator_apply, P, hq,
            (quotientFiberBoltzmannWeight_pos β Q h q).le]
        · simp [Set.indicator_apply, P, hq])
      (fun q => by
        by_cases hq : P q
        · simp [Set.indicator_apply, P, hq]
        · simp [Set.indicator_apply, P, hq,
            (quotientFiberBoltzmannWeight_pos β Q h q).le])
  have hsubtype := (summable_subtype_iff_indicator (s := {q | P q})
    (f := quotientFiberBoltzmannWeight β Q h)).mpr hindicator
  change Summable (fun q : SosInnerQuotientFiber Q h =>
    quotientFiberBoltzmannWeight β Q h q.1)
  exact hsubtype

/-- Total variation of the normalized SOS fiber cutoff and unrestricted quotient SOS fiber. -/
noncomputable def sosInnerQuotientCutoffTV (β : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (hmono : AntitoneIn 1 (sosSpin h.1))
    (J : ℕ) : ℝ :=
  quotientCutoffTV (sosInnerQuotientWeight β Q h)
    ((sosInnerQuotientCutoffs Q h hmono).sets J)

/-- The normalized SOS-restricted quotient laws converge in total variation when the actual
 weights are summable. -/
theorem sosInnerQuotient_truncation_tv (β : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (hmono : AntitoneIn 1 (sosSpin h.1))
    (hsummable : Summable (quotientFiberBoltzmannWeight β Q h)) :
    (∀ J, sosInnerQuotientCutoffTV β Q h hmono J =
      quotientOmittedMass (sosInnerQuotientWeight β Q h)
        ((sosInnerQuotientCutoffs Q h hmono).sets J)) ∧
      Tendsto (fun J => sosInnerQuotientCutoffTV β Q h hmono J)
        atTop (𝓝 0) := by
  letI : Countable (QuotientOneStepFiber Q h) := quotientOneStepFiber_countable Q h
  letI : Countable (SosInnerQuotientFiber Q h) := inferInstance
  exact quotientCutoff_tv_tendsto (sosInnerQuotientWeight β Q h)
    (sosInnerQuotientWeight_summable β Q h hsummable)
    (fun q => quotientFiberBoltzmannWeight_pos β Q h q.1)
    (sosInnerQuotientCutoffs Q h hmono)

/-- The actual SOS-restricted quotient TV limit inherits the absolute large-temperature
threshold from the generic actual quotient fiber (Proposition 3.23 [`prop:interface-first-fiber`]). -/
theorem sosInnerQuotient_truncation_tv_node :
    ∃ β₀ : ℝ, ∀ (β : ℝ) (Q : FiniteTransverseQuotient)
      (h : QuotientPeriodicHeight Q)
      (hmono : AntitoneIn 1 (sosSpin h.1)), β₀ ≤ β →
      (∀ J, sosInnerQuotientCutoffTV β Q h hmono J =
        quotientOmittedMass (sosInnerQuotientWeight β Q h)
          ((sosInnerQuotientCutoffs Q h hmono).sets J)) ∧
      Tendsto (fun J => sosInnerQuotientCutoffTV β Q h hmono J)
        atTop (𝓝 0) := by
  obtain ⟨β₀, hsummable⟩ := quotientFiberBoltzmannWeight_summable
  refine ⟨β₀, ?_⟩
  intro β Q h hmono hβ
  exact sosInnerQuotient_truncation_tv β Q h hmono
    (hsummable β Q h hβ)

end TiltedIsing.Impl.Sos

end
