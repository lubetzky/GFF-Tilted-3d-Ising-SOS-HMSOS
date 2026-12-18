-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowWickReality
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourceFlow
import Mathlib.Tactic

/-! # Physical reality for the Gaussian cumulant step, the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`] -/

public section
open scoped ComplexConjugate BigOperators

namespace TiltedIsing.Impl.RG

/-- Exchange the Fermi flavor of a leg and keep the color and the
spatial derivative index. -/
@[expose] def criticalJetLegExchange : JetLeg ≃ JetLeg :=
  Equiv.prodCongr criticalQuarticExchange (Equiv.refl JetMultiIndex)

@[simp] theorem criticalJetLegExchange_color (l : JetLeg) :
    (criticalJetLegExchange l).1.val % 2 = l.1.val % 2 := by
  rcases l with ⟨a, m⟩
  change (criticalQuarticExchange a).val % 2 = a.val % 2
  fin_cases a <;> decide

@[simp] theorem criticalJetLegExchange_flavor (l : JetLeg) :
    infraredLabelFlavor (criticalJetLegExchange l).1 =
      criticalFermiExchange (infraredLabelFlavor l.1) := by
  rcases l with ⟨a, m⟩
  change infraredLabelFlavor (criticalQuarticExchange a) =
    criticalFermiExchange (infraredLabelFlavor a)
  fin_cases a <;> decide

/-- Coefficientwise reality before Fourier transform, in the original
ordered and unpinned position coordinates. -/
@[expose] def JetKernel.PhysicalReal {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) : Prop :=
  ∀ (n : ℕ) (a : Fin n → JetLeg) x,
    K.value n (criticalJetLegExchange ∘ a) x = conj (K.value n a x)

private theorem critical_pairing_conj
    (f : JetMultiIndex → JetMultiIndex → Fin 2 → (ℤ × ℤ) → ℂ)
    (hf : ∀ m m' w x, f m m' (criticalFermiExchange w) x = conj (f m m' w x))
    (l m : JetLeg × (ℤ × ℤ)) :
    jetKernelOneStepShellPairing f (criticalJetLegExchange l.1, l.2)
      (criticalJetLegExchange m.1, m.2) = conj (jetKernelOneStepShellPairing f l m) := by
  have he : Function.Injective criticalFermiExchange := by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact False.elim ((by decide : criticalFermiExchange 0 ≠ criticalFermiExchange 1) h)
    · exact False.elim ((by decide : criticalFermiExchange 1 ≠ criticalFermiExchange 0) h)
    · rfl
  unfold jetKernelOneStepShellPairing
  simp only [criticalJetLegExchange_color, criticalJetLegExchange_flavor, he.eq_iff]
  split_ifs
  · exact hf _ _ _ _
  · simp

/-- Every canonical color datum preserves physical reality, including
the Wick sign, the normalization factorial and the output alternation. -/
theorem JetKernel.oneStepColorContraction_physicalReal
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (hg : ∀ l m : JetLeg × (ℤ × ℤ),
      g.value (criticalJetLegExchange l.1, l.2) (criticalJetLegExchange m.1, m.2) =
        conj (g.value l m))
    (r : ℕ) (d : JetKernelOneStepColorDatum r) (K : Fin r → JetKernel p)
    (hK : ∀ i, (K i).PhysicalReal) :
    (JetKernel.oneStepColorContraction g r d K).PhysicalReal := by
  intro n α x
  by_cases hn : n = d.external
  · subst n
    have : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
    have hmask (i : Fin r) (a : Fin (d.family.words i).length → JetLeg) :
        d.mask i (criticalJetLegExchange ∘ a) ↔ d.mask i a := by
      simp [JetKernelOneStepColorDatum.mask]
    have hmasked (i : Fin r) (a : Fin (d.family.words i).length → JetLeg)
        (y : Fin (d.family.words i).length → ℤ × ℤ) :
        jetKernelOneStepMaskedInput d.family d.mask K i (criticalJetLegExchange ∘ a) y =
          conj (jetKernelOneStepMaskedInput d.family d.mask K i a y) := by
      by_cases h : d.mask i a
      · rw [jetKernelOneStepMaskedInput, jetKernelOneStepMaskedInput,
          ite_eq_left ((hmask i a).2 h), ite_eq_left h]
        exact hK i _ _ _
      · rw [jetKernelOneStepMaskedInput, jetKernelOneStepMaskedInput,
          ite_eq_right (fun ha => h ((hmask i a).1 ha)), ite_eq_right h, map_zero]
    rw [JetKernel.oneStepColorContraction_value, JetKernel.oneStepColorContraction_value]
    exact jetKernelOneStepAlternatingContraction_conj_of_labelExchange d.family
      (fun i => (d.length i).symm ▸ d.even i) g.value
      (jetKernelOneStepMaskedInput d.family d.mask K) criticalJetLegExchange hg hmasked α x
  · simp only [JetKernelOneStepColorDatum.external] at hn
    unfold JetKernel.oneStepColorContraction JetKernel.oneStepMaskedContraction
    simp only [JetKernel.oneStepSector, dite_eq_right hn, map_zero]

/-- The signed Gaussian step preserves reality for every shell with
physical reflection in Fourier space, including the matching shell. -/
theorem sourceRGGaussianStep_physicalReal_of_reflect
    (D : AdaptedInfraredCutoffData) (j : ℕ) (shells : SourceRGNormalizedShells)
    (hshell : ∀ w q, shells j (criticalFermiExchange w) (-q) = conj (shells j w q))
    (V : JetKernel D.shell.p) (hV : V.PhysicalReal) :
    (sourceRGGaussianStep D shells j V).PhysicalReal := by
  intro n a x
  let f := jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (shells j w))
  let g := jetKernelOneStepShellPairingData D.shell.p f
  have hg (l m : JetLeg × (ℤ × ℤ)) :
      g.value (criticalJetLegExchange l.1, l.2) (criticalJetLegExchange m.1, m.2) =
        conj (g.value l m) := by
    apply critical_pairing_conj
    intro a b w x
    unfold f
    exact criticalShellMultiplierJets_conj (shells j) hshell w a b x
  have hc (r : ℕ) (d : JetKernelOneStepColorDatum r) :
      (JetKernel.oneStepColorContraction g r d (fun _ => V)).value n
          (criticalJetLegExchange ∘ a) x =
        conj ((JetKernel.oneStepColorContraction g r d (fun _ => V)).value n a x) :=
    JetKernel.oneStepColorContraction_physicalReal g hg r d _ (fun _ => hV) n a x
  simp only [sourceRGGaussianStep, sourceRGIntegration, JetKernelIntegration.integration,
    JetKernel.add, JetKernelIntegration.selfPart, JetKernelIntegration.branchingPart,
    JetKernel.tsum, JetKernel.smul, jetKernelCanonicalIntegration,
    JetKernel.oneStepCanonicalSelf, map_add, Complex.conj_tsum, map_mul, map_inv₀, map_natCast]
  change (V.value n (criticalJetLegExchange ∘ a) x + _) + _ =
    conj (V.value n a x) + _ + _
  simp only [hV n a x, ← hc, g, f]

/-- The full Gaussian step at the actual adapted running shell preserves
the original reality relation. The no-contraction term is the input and
all remaining terms are the signed canonical datum integrals. -/
theorem sourceRGGaussianStep_physicalReal
    (D : AdaptedInfraredCutoffData) (j : ℕ)
    (Z c z : ℝ) (reference : Bool) (shells : SourceRGNormalizedShells)
    (hshell : shells j = fun w => jetWickAdaptedRunningMultiplier D j w
      (fun u => 1 + (z : ℂ) * (adaptedInfraredCutoff D j u : ℂ)) Z c reference)
    (V : JetKernel D.shell.p) (hV : V.PhysicalReal) :
    (sourceRGGaussianStep D shells j V).PhysicalReal := by
  apply sourceRGGaussianStep_physicalReal_of_reflect D j shells _ V hV
  intro w q
  rw [hshell]
  exact criticalRunningMultiplier_reflect D j w Z c z reference q

end TiltedIsing.Impl.RG
