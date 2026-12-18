-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepAlternating
public import TiltedIsing.Impl.RG.JetKernel
import Mathlib.Tactic

/-!
# Selected signed contractions on the algebraic carrier

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`].
The covariance data below are primitive pairing laws, not assumptions
about the output. The operator uses the actual occurrence cumulant,
the input/output factorial conversion, and the alternating projection.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Integer black minus white charge of a jet leg. -/
@[expose] def jetKernelOneStepColorCharge (a : JetLeg) : ℤ :=
  if a.1.val % 2 = 0 then 1 else -1

/-- The charge formulation is exactly the count balance predicate. -/
theorem jetKernelOneStep_balanced_iff_charge {n : ℕ} (a : Fin n → JetLeg) :
    InfraredBalancedLabels (fun i => (a i).1) ↔
      ∑ i, jetKernelOneStepColorCharge (a i) = 0 := by
  have hp (i : Fin n) : jetKernelOneStepColorCharge (a i) =
      (if (a i).1.val % 2 = 0 then (1 : ℤ) else 0) -
      (if (a i).1.val % 2 = 1 then (1 : ℤ) else 0) := by
    have hm := Nat.mod_lt (a i).1.val (by norm_num : 0 < 2)
    unfold jetKernelOneStepColorCharge
    split_ifs <;> omega
  simp_rw [hp, Finset.sum_sub_distrib, Finset.sum_boole]
  unfold InfraredBalancedLabels
  dsimp only
  omega

/-- Primitive translation and conservation laws of a shell pairing.
Flavour-diagonal black/white shell covariances satisfy these laws;
there is no bound or preservation conclusion among the fields. -/
structure JetKernelOneStepPairingData (p : Fin 2 → ℝ × ℝ) where
  value : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ
  translate : ∀ t l m, value (l.1, l.2 + t) (m.1, m.2 + t) = value l m
  color : ∀ l m, value l m ≠ 0 →
    jetKernelOneStepColorCharge l.1 + jetKernelOneStepColorCharge m.1 = 0
  momentum : ∀ l m, value l m ≠ 0 →
    infraredSignedMomentum l.1.1 (p (infraredLabelFlavor l.1.1)) +
      infraredSignedMomentum m.1.1 (p (infraredLabelFlavor m.1.1)) = 0

/-- The flavour-diagonal black/white jet pairing, in the
fixed pair-ordered convention. Both derivative indices are retained.
`g m m' ω (x-y)` is the differentiated shell covariance. -/
@[expose] noncomputable def jetKernelOneStepShellPairing
    (g : JetMultiIndex → JetMultiIndex → Fin 2 → (ℤ × ℤ) → ℂ)
    (l m : JetLeg × (ℤ × ℤ)) : ℂ :=
  if l.1.1.val % 2 = 0 ∧ m.1.1.val % 2 = 1 ∧
      infraredLabelFlavor l.1.1 = infraredLabelFlavor m.1.1 then
    g l.1.2 m.1.2 (infraredLabelFlavor l.1.1) (l.2 - m.2)
  else 0

/-- All primitive carrier laws follow for the actual diagonal shell
pairing. They need no spatial summability or norm hypothesis. -/
@[expose] noncomputable def jetKernelOneStepShellPairingData
    (p : Fin 2 → ℝ × ℝ)
    (g : JetMultiIndex → JetMultiIndex → Fin 2 → (ℤ × ℤ) → ℂ) :
    JetKernelOneStepPairingData p where
  value := jetKernelOneStepShellPairing g
  translate t l m := by simp only [jetKernelOneStepShellPairing, add_sub_add_right_eq_sub]
  color l m h := by
    have hc : l.1.1.val % 2 = 0 ∧ m.1.1.val % 2 = 1 ∧
        infraredLabelFlavor l.1.1 = infraredLabelFlavor m.1.1 := by
      by_contra hc
      exact h (ite_eq_right hc)
    simp only [jetKernelOneStepColorCharge, hc.1, hc.2.1]
    norm_num
  momentum l m h := by
    have hc : l.1.1.val % 2 = 0 ∧ m.1.1.val % 2 = 1 ∧
        infraredLabelFlavor l.1.1 = infraredLabelFlavor m.1.1 := by
      by_contra hc
      exact h (ite_eq_right hc)
    simp only [infraredSignedMomentum, hc.1, hc.2.1, hc.2.2]
    simp

/-- One degree sector extended by zero to the whole carrier.
The zero extension removes no sector of the specified degree. -/
@[expose] noncomputable def JetKernel.oneStepSector
    (p : Fin 2 → ℝ × ℝ) (n : ℕ)
    (F : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ)
    (ha : ∀ a x (π : Equiv.Perm (Fin n)),
      F (a ∘ π) (x ∘ π) = (Equiv.Perm.sign π : ℂ) * F a x)
    (hs : ∀ a, ¬ (2 ≤ n ∧ Even n ∧ InfraredBalancedLabels (fun i => (a i).1)) →
      ∀ x, F a x = 0)
    (ht : ∀ a x t, F a (fun i => x i + t) =
      F a x * renormalizedLatticeCharacter (jetWordMomentum p a) t) : JetKernel p where
  value k a x := if h : k = n then F (h ▸ a) (h ▸ x) else 0
  antisymmetric k a x π := by
    by_cases h : k = n
    · subst k; simpa only [dite_true] using ha a x π
    · simp only [dite_eq_right h, mul_zero]
  support k a h x := by
    by_cases hk : k = n
    · subst k; simpa only [dite_true] using hs a h x
    · simp only [dite_eq_right hk]
  translate k a x t := by
    by_cases h : k = n
    · subst k; simpa only [dite_true] using ht a x t
    · simp only [dite_eq_right h, zero_mul]

/-- On the specified degree the extension is the exact
signed sector, without a support mask, projection, or norm assumption. -/
theorem JetKernel.oneStepSector_value
    (p : Fin 2 → ℝ × ℝ) (n : ℕ)
    (F : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ) (ha hs ht)
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (JetKernel.oneStepSector p n F ha hs ht).value n a x = F a x := by
  simp only [oneStepSector, dite_true]

/-- A selected nonconstant contraction is an actual element of
`JetKernel`. Its datum has the original occurrence ordering; the
branching `1/r!` and field normalization remain outside the operator. -/
@[expose] noncomputable def JetKernel.oneStepContraction
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (hn : 2 ≤ n) (heven : ∀ i, Even (a.words i).length)
    (K : Fin r → JetKernel p) : JetKernel p := by
  let F := jetKernelOneStepAlternatingContraction a g.value
    (fun i => (K i).value (a.words i).length)
  have hall := jetKernelOneStep_algebraic_preservation a heven g.value
    jetKernelOneStepColorCharge
    (fun t l => renormalizedLatticeCharacter
      (infraredSignedMomentum l.1 (p (infraredLabelFlavor l.1))) t)
    g.color g.translate (fun t l m hlm => by
      rw [← renormalizedLatticeCharacter_add_momentum, g.momentum l m hlm]
      simp [renormalizedLatticeCharacter, sourceMomentumDot])
    (fun i => (K i).value (a.words i).length)
    (fun i α x h => by
      apply (jetKernelOneStep_balanced_iff_charge α).mp
      by_contra hb
      exact h ((K i).support _ α (by tauto) x))
    (fun t i α x => by
      rw [(K i).translate]
      simp only [jetWordMomentum, renormalizedLatticeCharacter_sum])
  exact JetKernel.oneStepSector p n F hall.2.1
    (fun α h x => hall.2.2.1 α x (by
      intro hc
      exact h ⟨hn, hall.1, (jetKernelOneStep_balanced_iff_charge α).mpr hc⟩))
    (fun α x t => by
      simpa only [jetWordMomentum, renormalizedLatticeCharacter_sum] using hall.2.2.2 t α x)

/-- `g` has only the primitive shell pairing laws;
`a` is an even complete-word datum with nonconstant output; `K` is the
concrete input family. The output coefficient is precisely the signed
factorial-normalized alternating contraction, on the whole sector. -/
theorem JetKernel.oneStepContraction_value
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (hn : 2 ≤ n) (heven : ∀ i, Even (a.words i).length)
    (K : Fin r → JetKernel p) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (JetKernel.oneStepContraction g a hn heven K).value n α x =
      jetKernelOneStepAlternatingContraction a g.value
        (fun i => (K i).value (a.words i).length) α x := by
  simp only [oneStepContraction, oneStepSector, dite_true]

end TiltedIsing.Impl.RG
