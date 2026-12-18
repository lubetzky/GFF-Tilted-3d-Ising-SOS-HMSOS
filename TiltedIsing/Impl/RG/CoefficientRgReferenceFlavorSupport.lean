-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalSupport
public import TiltedIsing.Impl.RG.JetKernelOneStepLocal
import TiltedIsing.Impl.RG.JetKernelLocalSupport
import Mathlib.Tactic

/-! # Separate flavor conservation in the actual signed reference history -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Black-minus-white charge of each separate flavor. The derivatives
attached to a leg do not enter its charge. -/
@[expose] def referenceFlavorCharge (a : Fin 4) : Fin 2 → ℤ :=
  jetKernelOneStepFlavorCharge infraredLabelFlavor (fun b => b.val % 2 == 0) a

/-- The reference interaction conserves each flavor charge in every
complete word of its coefficient kernel. -/
@[expose] def JetKernel.ReferenceFlavorNeutral {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) : Prop :=
  ∀ n (a : Fin n → JetLeg) x, (∑ i, referenceFlavorCharge (a i).1) ≠ 0 → K.value n a x = 0

/-- The exact sum of signed Fermi momenta vanishes for a
flavor-neutral label word, for any pair of Fermi points. -/
theorem referenceWordMomentum_eq_zero_of_flavorNeutral
    (p : Fin 2 → ℝ × ℝ) {n : ℕ} (a : Fin n → JetLeg)
    (h : ∑ i, referenceFlavorCharge (a i).1 = 0) :
    jetWordMomentum p a = 0 := by
  have hm (b : Fin 4) :
      infraredSignedMomentum b (p (infraredLabelFlavor b)) =
        ∑ w, referenceFlavorCharge b w • p w := by
    fin_cases b <;> simp [referenceFlavorCharge, jetKernelOneStepFlavorCharge,
      infraredLabelFlavor, infraredSignedMomentum]
  unfold jetWordMomentum
  rw [Finset.sum_congr rfl (fun i _ => hm (a i).1), Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro w _
  have hw : ∑ i, referenceFlavorCharge (a i).1 w = 0 := by
    simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun h w
  rw [← Finset.sum_smul, hw, zero_smul]

/-- Separate flavor conservation passes to the full multi-jet symbol,
including all its displacement phases. -/
theorem JetKernel.ReferenceFlavorNeutral.symbol_eq_zero
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} (hK : K.ReferenceFlavorNeutral)
    {n : ℕ} (a : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℝ × ℝ)
    (h : (∑ i, referenceFlavorCharge (a i)) ≠ 0) :
    K.symbol n a q = 0 := by
  unfold JetKernel.symbol
  have hz (b : Fin (n + 1) → JetMultiIndex) (x : RGAnchoredPositionTuple n) :
      K.value (n + 1) (fun i => (a i, b i)) x.val = 0 :=
    hK _ _ _ h
  simp only [hz, zero_mul, tsum_zero, Finset.sum_const_zero]

private theorem referenceFlavorNeutral_onsite
    (p : Fin 2 → ℝ × ℝ) (n : ℕ) (hn : 2 ≤ n) (he : Even n)
    (b : Fin n → JetLeg) (hb : InfraredBalancedLabels (fun i => (b i).1))
    (hm : jetWordMomentum p b = 0) (c : ℂ)
    (hcharge : ∑ i, referenceFlavorCharge (b i).1 = 0) :
    (JetKernel.onsite p n hn he b hb hm c).ReferenceFlavorNeutral := by
  intro k a x h
  by_contra hne
  obtain ⟨hk, π, hπ⟩ := JetKernel.onsite_nonzero_word p n hn he b hb hm c k a x hne
  subst k
  apply h
  rw [show a = b ∘ π.symm by
    funext i
    have hi := congrFun hπ (π.symm i)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, Fin.cast_eq_self] using hi]
  simpa only [Function.comp_apply, Equiv.sum_comp π.symm (fun i => referenceFlavorCharge (b i).1)]
    using hcharge

private theorem referenceFlavorNeutral_add
    {p : Fin 2 → ℝ × ℝ} {K L : JetKernel p}
    (hK : K.ReferenceFlavorNeutral) (hL : L.ReferenceFlavorNeutral) :
    (K.add L).ReferenceFlavorNeutral := by
  intro n a x h
  simp only [JetKernel.add, hK n a x h, hL n a x h, add_zero]

private theorem referenceFlavorNeutral_finSum {I : Type*} [Fintype I]
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (hK : ∀ i, (K i).ReferenceFlavorNeutral) :
    (JetKernel.finSum K).ReferenceFlavorNeutral := by
  intro n a x h
  simp only [JetKernel.finSum, hK _ n a x h, Finset.sum_const_zero]

/-- Both local quadratics and the local quartic endpoint conserve
separate flavor charges. This includes every Taylor counterterm
inserted by the prescribed reference recursion. -/
theorem JetKernel.localize_referenceFlavorNeutral
    (p : Fin 2 → ℝ × ℝ) (s : ℝ) (l : JetLocalCoefficients) :
    (JetKernel.localize p s l).ReferenceFlavorNeutral := by
  have hq (w : Fin 2) (m : JetMultiIndex) (c : ℂ) :
      (jetLocalQuadratic p w m c).ReferenceFlavorNeutral := by
    apply referenceFlavorNeutral_onsite
    ext f
    simp only [Finset.sum_apply, Pi.zero_apply, Fin.sum_univ_two]
    fin_cases w <;> fin_cases f <;>
      norm_num [referenceFlavorCharge, jetKernelOneStepFlavorCharge, infraredLabelFlavor,
        jetQuadraticWord, jetQuadraticLabels, jetBlackLabel, jetWhiteLabel]
  apply referenceFlavorNeutral_add
  · apply referenceFlavorNeutral_add
    · exact referenceFlavorNeutral_finSum _ (fun w => hq w _ _)
    · exact referenceFlavorNeutral_finSum _ (fun wa => hq wa.1 _ _)
  · apply referenceFlavorNeutral_onsite
    ext f
    fin_cases f <;> decide

/-- The actual diagonal shell pairs opposite charges of the same
flavor, independently of the cutoff and derivative orders. -/
theorem sourceRGShellPairing_referenceFlavorCharge
    (D : AdaptedInfraredCutoffData) (F : Fin 2 → ℝ × ℝ → ℂ)
    (l m : JetLeg × (ℤ × ℤ)) (h : (sourceRGShellPairing D F).value l m ≠ 0) :
    referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0 := by
  have hc : l.1.1.val % 2 = 0 ∧ m.1.1.val % 2 = 1 ∧
      infraredLabelFlavor l.1.1 = infraredLabelFlavor m.1.1 := by
    by_contra hz
    exact h (ite_eq_right hz)
  ext w
  by_cases hw : infraredLabelFlavor m.1.1 = w <;>
    simp [referenceFlavorCharge, jetKernelOneStepFlavorCharge, hc.1, hc.2.1, hc.2.2, hw,
      Pi.add_apply]

/-- A canonical signed selected contraction preserves separate flavor
conservation. This is pointwise on coefficients, before estimates
or interchanges of series. -/
theorem JetKernel.oneStepColorContraction_referenceFlavorNeutral
    (D : AdaptedInfraredCutoffData) (F : Fin 2 → ℝ × ℝ → ℂ)
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (K : Fin r → JetKernel D.shell.p)
    (hK : ∀ i, (K i).ReferenceFlavorNeutral) :
    (JetKernel.oneStepColorContraction (sourceRGShellPairing D F) r d K).ReferenceFlavorNeutral := by
  let : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
  intro n a x h
  by_cases hn : n = d.external
  · subst n
    rw [JetKernel.oneStepColorContraction_value]
    apply jetKernelOneStepAlternating_charge_support _ (fun l : JetLeg => referenceFlavorCharge l.1)
    · intro b y hb
      unfold jetKernelOneStepNormalizedContraction
      rw [jetKernelOneStepContraction_charge_support d.family
        (fun i => (d.length i).symm ▸ d.even i) _
        (fun l : JetLeg => referenceFlavorCharge l.1) (sourceRGShellPairing_referenceFlavorCharge D F)
        _ (fun i c v hc => by
          by_contra hz
          exact hc (by simp [jetKernelOneStepMaskedInput, hK i _ c v hz])) b y hb, mul_zero]
    · exact h
  · simp only [JetKernel.oneStepColorContraction, JetKernel.oneStepMaskedContraction,
      JetKernel.oneStepSector]
    exact dite_eq_right (show n ≠ _ from hn)

/-- The entire signed one-step series preserves the charge restriction,
including the carry and the original normalization of the branch sums. -/
theorem sourceRGGaussianStep_referenceFlavorNeutral
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells) (j : ℕ)
    {K : JetKernel D.shell.p} (hK : K.ReferenceFlavorNeutral) :
    (sourceRGGaussianStep D g j K).ReferenceFlavorNeutral := by
  let G := sourceRGIntegration D g
  intro n a x h
  have hself (d : G.selfDatum j) : (G.self j d K).value n a x = 0 :=
    (JetKernel.oneStepColorContraction_referenceFlavorNeutral D (g j)
      (JetKernelOneStepCanonicalSelfIndex.datum d) (fun _ => K) (fun _ => hK)) n a x h
  have hbranch (r : ℕ) (d : G.branchingDatum j (r + 2)) :
      (G.branching j (r + 2) d (fun _ => K)).value n a x = 0 :=
    (JetKernel.oneStepColorContraction_referenceFlavorNeutral D (g j)
      d (fun _ => K) (fun _ => hK)) n a x h
  change (G.integration j K).value n a x = 0
  simp only [JetKernelIntegration.integration, JetKernelIntegration.selfPart,
    JetKernelIntegration.branchingPart, JetKernel.add, JetKernel.tsum, JetKernel.smul,
    hK n a x h, hself, hbranch, mul_zero, tsum_zero, add_zero]

end TiltedIsing.Impl.RG
