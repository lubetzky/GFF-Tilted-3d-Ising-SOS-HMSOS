-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelCanonicalFlow
public import TiltedIsing.Impl.RG.JetKernelLocalSupport
import Mathlib.Tactic

/-!
# Local self-contraction cancellation on the canonical jet carrier

 A local input has degree at most four;
a contracted nonconstant output therefore has degree two and zero jets.
Spatial locality is preserved by the signed contraction and exterior
projection. Trimming kills this kernel exactly before any norm.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Exterior projection preserves the zero-jet quadratic support. -/
theorem jetAlternating_quadratic_zeroJets {n : ℕ}
    (F : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ)
    (hs : ∀ a x, F a x ≠ 0 → n = 2 ∧ ∀ i, (a i).2 = JetMultiIndex.zero)
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (hh : jetKernelOneStepAlternating F a x ≠ 0) : n = 2 ∧ jetWordOrder a = 0 := by
  have ht : ∃ π : Equiv.Perm (Fin n), F (a ∘ π) (x ∘ π) ≠ 0 := by
    by_contra hz
    push_neg at hz
    exact hh (by simp [jetKernelOneStepAlternating, hz])
  obtain ⟨π, hπ⟩ := ht
  obtain ⟨hn, hj⟩ := hs _ _ hπ
  refine ⟨hn, ?_⟩
  have hz (i : Fin n) : (a i).2 = JetMultiIndex.zero := by
    have hi := hj (π.symm i)
    change (a (π (π.symm i))).2 = JetMultiIndex.zero at hi
    rw [π.apply_symm_apply] at hi
    exact hi
  simp [jetWordOrder, hz, JetMultiIndex.order, JetMultiIndex.zero]

/-- Ordered local support for a masked single-input datum. -/
theorem jetCanonicalSelf_ordered_local_support
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (z : JetKernelOneStepCanonicalSelfIndex) (s : ℝ) (l : JetLocalCoefficients) :
    let d := z.datum
    let K := jetKernelOneStepMaskedInput d.family d.mask (fun _ => JetKernel.localize p s l)
    JetKernelOneStepOnSite (jetKernelOneStepContraction d.family g.value K) ∧
      ∀ a x, jetKernelOneStepContraction d.family g.value K a x ≠ 0 →
        d.external = 2 ∧ ∀ i, (a i).2 = JetMultiIndex.zero := by
  dsimp only
  let d := z.datum
  let K := jetKernelOneStepMaskedInput d.family d.mask (fun _ => JetKernel.localize p s l)
  have hk (α : Fin (d.family.words 0).length → JetLeg) (x)
      (hh : K 0 α x ≠ 0) :
      (JetKernel.localize p s l).value (d.family.words 0).length α x ≠ 0 := by
    intro hz
    exact hh (by simp [K, jetKernelOneStepMaskedInput, hz])
  have hsite : JetKernelOneStepOnSite (K 0) := by
    intro α x hx
    have hh := JetKernel.localize_isOnsite p s l (d.family.words 0).length α x
      (by simpa only [not_forall] using hx)
    simp [K, jetKernelOneStepMaskedInput, hh]
  have hr := jetKernelOneStep_self_local_of_sector_support d.family
    (fun i => (d.length i).symm ▸ d.even i) g.value (fun _ : JetLeg => (0 : ℤ))
    (by simp) K (fun a : JetLeg => a.2 = JetMultiIndex.zero)
    (by exact z.pairs_pos) d.nonconstant hsite
    (fun α x hh => (JetKernel.localize_degree_jets p s l _ α x (hk α x hh)).1)
    (fun hn α x hh => (JetKernel.localize_degree_jets p s l _ α x (hk α x hh)).2 hn)
    (by simp)
  exact ⟨hr.1, fun a x hh => ⟨(hr.2 a x hh).1, (hr.2 a x hh).2.1⟩⟩

/-- Off-degree coefficients of a canonical self datum vanish exactly. -/
theorem jetCanonicalSelf_value_eq_zero_of_ne
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (z : JetKernelOneStepCanonicalSelfIndex) (V : JetKernel p)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (hn : n ≠ z.datum.external) :
    (JetKernel.oneStepCanonicalSelf g z V).value n a x = 0 := by
  unfold JetKernel.oneStepCanonicalSelf JetKernel.oneStepColorContraction
    JetKernel.oneStepMaskedContraction
  change (if h : n = z.datum.external then _ else 0) = 0
  exact dif_neg hn

/-- Exterior local support, before extending the specified output degree. -/
theorem jetCanonicalSelf_alternating_local_support
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (z : JetKernelOneStepCanonicalSelfIndex) (s : ℝ) (l : JetLocalCoefficients) :
    let d := z.datum
    let F := jetKernelOneStepAlternatingContraction d.family g.value
      (jetKernelOneStepMaskedInput d.family d.mask (fun _ => JetKernel.localize p s l))
    JetKernelOneStepOnSite F ∧
      ∀ a x, F a x ≠ 0 → d.external = 2 ∧ jetWordOrder a = 0 := by
  dsimp only
  have hr := jetCanonicalSelf_ordered_local_support g z s l
  constructor
  · apply jetKernelOneStepAlternating_onSite
    intro a x hx
    exact mul_eq_zero_of_right _ (hr.1 a x hx)
  · intro a x hh
    apply jetAlternating_quadratic_zeroJets _ _ a x hh
    intro α y hy
    exact hr.2 α y ((mul_ne_zero_iff.mp hy).2)

/-- The actual selected canonical self-contraction of a local endpoint
is on site and has only zero-jet quadratic coefficients. -/
theorem jetCanonicalSelf_local_support
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (z : JetKernelOneStepCanonicalSelfIndex) (s : ℝ) (l : JetLocalCoefficients) :
    (JetKernel.oneStepCanonicalSelf g z (JetKernel.localize p s l)).IsOnsite ∧
    ∀ n a x, (JetKernel.oneStepCanonicalSelf g z (JetKernel.localize p s l)).value n a x ≠ 0 →
      n = 2 ∧ jetWordOrder a = 0 := by
  have hr := jetCanonicalSelf_alternating_local_support g z s l
  have hv (a : Fin z.datum.external → JetLeg) (x : Fin z.datum.external → ℤ × ℤ) :=
    JetKernel.oneStepColorContraction_value g 1 z.datum (fun _ => JetKernel.localize p s l) a x
  constructor
  · intro n a x hx
    by_cases hn : n = z.datum.external
    · subst n
      change (JetKernel.oneStepColorContraction g 1 z.datum _).value _ a x = 0
      rw [hv]
      apply hr.1
      push_neg at hx
      exact hx
    · exact jetCanonicalSelf_value_eq_zero_of_ne g z _ n a x hn
  · intro n a x hh
    by_cases hn : n = z.datum.external
    · subst n
      change (JetKernel.oneStepColorContraction g 1 z.datum _).value _ a x ≠ 0 at hh
      rw [hv] at hh
      exact hr.2 a x hh
    · exact False.elim (hh (jetCanonicalSelf_value_eq_zero_of_ne g z _ n a x hn))

/-- The cancellation on an actual canonical datum, including arbitrary
field normalization and the exact trimming map. -/
theorem jetCanonicalSelf_trim_localize
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (z : JetKernelOneStepCanonicalSelfIndex) (s : ℝ) (l : JetLocalCoefficients)
    (ζ : ℂ) (D : InfraredShellData) (k : ℕ) :
    ((JetKernel.oneStepCanonicalSelf g z (JetKernel.localize p s l)).normalize ζ).trim D k =
      JetKernel.zero p := by
  obtain ⟨hsite, hsupp⟩ := jetCanonicalSelf_local_support g z s l
  apply JetKernel.trim_eq_zero_of_onsite_quadratic_zeroJets
  · intro n a x hx
    change _ * _ = 0
    rw [hsite n a x hx, mul_zero]
  · intro n a x hh
    apply hsupp n a x
    intro hz
    apply hh
    change ζ⁻¹ ^ (n / 2) * (JetKernel.oneStepCanonicalSelf g z (JetKernel.localize p s l)).value n a x = 0
    rw [hz, mul_zero]

/-- Exact cancellation for the complete canonical contracted one-input
sum. Support identities pass through the actual datum sum before norms. -/
theorem jetCanonicalSelfPart_trim_localize
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p)
    (h : ℕ) (s : ℝ) (l : JetLocalCoefficients) (ζ : ℂ)
    (D : InfraredShellData) (k : ℕ) :
    (((jetKernelCanonicalIntegration g).selfPart h (JetKernel.localize p s l)).normalize ζ).trim D k =
      JetKernel.zero p := by
  let K := (jetKernelCanonicalIntegration g).selfPart h (JetKernel.localize p s l)
  have hsite : K.IsOnsite := by
    intro n a x hx
    change (∑' z : JetKernelOneStepCanonicalSelfIndex,
      (JetKernel.oneStepCanonicalSelf (g h) z (JetKernel.localize p s l)).value n a x) = 0
    simpa only [(jetCanonicalSelf_local_support (g h) _ s l).1 n a x hx, tsum_zero]
  have hsupp (n : ℕ) (a : Fin n → JetLeg) (x) (hh : K.value n a x ≠ 0) :
      n = 2 ∧ jetWordOrder a = 0 := by
    by_contra hz
    apply hh
    change (∑' z : JetKernelOneStepCanonicalSelfIndex,
      (JetKernel.oneStepCanonicalSelf (g h) z (JetKernel.localize p s l)).value n a x) = 0
    have he (z : JetKernelOneStepCanonicalSelfIndex) :
        (JetKernel.oneStepCanonicalSelf (g h) z (JetKernel.localize p s l)).value n a x = 0 := by
      by_contra hn
      exact hz ((jetCanonicalSelf_local_support (g h) z s l).2 n a x hn)
    simp only [he, tsum_zero]
  apply JetKernel.trim_eq_zero_of_onsite_quadratic_zeroJets
  · intro n a x hx
    change _ * _ = 0
    rw [hsite n a x hx, mul_zero]
  · intro n a x hh
    apply hsupp n a x
    intro hz
    apply hh
    change ζ⁻¹ ^ (n / 2) * K.value n a x = 0
    rw [hz, mul_zero]

end TiltedIsing.Impl.RG
