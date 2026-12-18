-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTrimLocal
import Mathlib.Tactic

/-!
# Exact degree and jet support of local endpoints

§5.4.1 [`sec:infrared-scales`]. These are
coefficient identities on the full carrier, before norms or integration.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Every nonzero on-site monomial has the specified degree and a
permutation of its specified derivative word. -/
theorem JetKernel.onsite_nonzero_word
    (p : Fin 2 → ℝ × ℝ) (d : ℕ) (hd : 2 ≤ d) (he : Even d)
    (b : Fin d → JetLeg) (hb : InfraredBalancedLabels (fun i => (b i).1))
    (hm : jetWordMomentum p b = 0) (c : ℂ)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (h : (JetKernel.onsite p d hd he b hb hm c).value n a x ≠ 0) :
    ∃ hn : n = d, ∃ π : Equiv.Perm (Fin d), (a ∘ Fin.cast hn.symm) ∘ π = b := by
  by_cases hn : n = d
  · refine ⟨hn, ?_⟩
    apply jetWordDelta_nonzero
    intro hz
    exact h (by simp [JetKernel.onsite, hn, hz])
  · exact False.elim (h (by simp [JetKernel.onsite, hn]))

/-- Local endpoints have degree at most four, and every degree-four
coefficient has zero jets on every occurrence. -/
theorem JetKernel.localize_degree_jets (p : Fin 2 → ℝ × ℝ)
    (s : ℝ) (l : JetLocalCoefficients) (n : ℕ) (a : Fin n → JetLeg)
    (x : Fin n → ℤ × ℤ) (h : (JetKernel.localize p s l).value n a x ≠ 0) :
    n ≤ 4 ∧ (n = 4 → ∀ i, (a i).2 = JetMultiIndex.zero) := by
  have hq (w : Fin 2) (m : JetMultiIndex) (c : ℂ)
      (hh : (jetLocalQuadratic p w m c).value n a x ≠ 0) : n = 2 :=
    (JetKernel.onsite_nonzero_word p 2 _ _ _ _ _ c n a x hh).choose
  have h4 (c : ℂ) (hh : (jetLocalQuartic p c).value n a x ≠ 0) :
      n ≤ 4 ∧ (n = 4 → ∀ i, (a i).2 = JetMultiIndex.zero) := by
    obtain ⟨hn, π, hπ⟩ := JetKernel.onsite_nonzero_word p 4 _ _ _ _ _ c n a x hh
    subst n
    refine ⟨le_rfl, fun _ i => ?_⟩
    have hi := congrArg (fun f => (f (π.symm i)).2) hπ
    simpa [jetQuarticWord] using hi
  have hval : (JetKernel.localize p s l).value n a x =
      ((∑ w : Fin 2, (jetLocalQuadratic p w JetMultiIndex.zero ((s : ℂ) * l.nu w)).value n a x) +
      ∑ wa : Fin 2 × Fin 2,
        (jetLocalQuadratic p wa.1 (JetMultiIndex.unit wa.2)
          (Complex.I * l.slope wa.1 wa.2)).value n a x) +
      (jetLocalQuartic p l.quartic).value n a x := rfl
  rw [hval] at h
  by_cases hn : n = 2
  · exact ⟨by omega, fun hn4 => by omega⟩
  · have hz (w : Fin 2) (m : JetMultiIndex) (c : ℂ) :
        (jetLocalQuadratic p w m c).value n a x = 0 := by
      by_contra hh
      exact hn (hq w m c hh)
    simp only [hz, Finset.sum_const_zero, zero_add] at h
    exact h4 _ h

/-- An on-site kernel supported on zero-jet quadratic words has no
retained irrelevant coefficients. Flavor reduction may also delete it. -/
theorem JetKernel.retainIrrelevant_eq_zero_of_quadratic_zeroJets
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (hsupport : ∀ n a x, K.value n a x ≠ 0 → n = 2 ∧ jetWordOrder a = 0) :
    K.retainIrrelevant = JetKernel.zero p := by
  apply JetKernel.ext_value
  funext n a x
  change (if jetIrrelevantWord a then K.value n a x else 0) = 0
  split_ifs with ha
  · by_contra hk
    obtain ⟨hn, hm⟩ := hsupport n a x hk
    have hh := ha.2.1 hn
    omega
  · rfl

/-- Exact annihilation by trimming of every on-site zero-jet quadratic
kernel, without a locality hypothesis on an integration operator. -/
theorem JetKernel.trim_eq_zero_of_onsite_quadratic_zeroJets
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (hsite : K.IsOnsite)
    (hsupport : ∀ n a x, K.value n a x ≠ 0 → n = 2 ∧ jetWordOrder a = 0)
    (D : InfraredShellData) (k : ℕ) : K.trim D k = JetKernel.zero p := by
  unfold JetKernel.trim
  rw [K.retainIrrelevant_eq_zero_of_quadratic_zeroJets hsupport,
    JetKernel.ofRelative_eq_zero p _ (hsite.trimRelativeCoefficients_eq_zero D k)]
  apply JetKernel.ext_value
  funext n a x
  exact add_zero _

end TiltedIsing.Impl.RG
