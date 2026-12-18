-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalProjection
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRemainderInitialization
import TiltedIsing.Impl.RG.JetKernelOneStepCovariance
import Mathlib.Tactic

/-! # Fermi phases in the centered source recursion -/

public section

namespace TiltedIsing.Impl.RG

private theorem sourceRawContraction_mul_labelPhases
    {L X : Type*} {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (L × X) → (L × X) → ℂ) (phase : L → ℂ)
    (hg : ∀ l m, g l m ≠ 0 → phase l.1 * phase m.1 = 1)
    (K : (i : Fin r) → (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepContraction a g (fun i b y => K i b y * ∏ j, phase (b j)) α x =
      jetKernelOneStepContraction a g K α x * ∏ j, phase (α j) := by
  unfold jetKernelOneStepContraction
  rw [← tsum_mul_right]
  apply tsum_congr
  intro z
  let y := jetKernelOneStepOccurrences z α x
  have hp : jetKernelOneStepInputProduct a (fun i b w => K i b w * ∏ j, phase (b j)) y =
      jetKernelOneStepInputProduct a K y *
        ((∏ i, phase (z (Fin.castAdd q i)).1) *
          (∏ j, phase (z (Fin.natAdd q j)).1) * ∏ j, phase (α j)) := by
    unfold jetKernelOneStepInputProduct
    rw [Finset.prod_mul_distrib, jetKernelOneStep_prod_occurrences a (fun j => phase (y j).1)]
    simp only [y, jetKernelOneStepOccurrences, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  change jetKernelOneStepInputProduct a _ y * _ = (jetKernelOneStepInputProduct a K y * _) * _
  rw [hp]
  by_cases hz : renormalizedVertexCumulant a (jetKernelOneStepCovariance g z) = 0
  · simp only [hz, mul_zero, zero_mul]
  · have hh := jetKernelOneStep_cumulant_phase a heven g (fun l => phase l.1)
      hg (fun i => z (Fin.castAdd q i)) (fun j => z (Fin.natAdd q j)) hz
    rw [hh, one_mul]
    ring

/-- Multiply a raw coefficient by the character of its complete
exterior word at the marked site. -/
@[expose] noncomputable def sourceRGRawFermiPhase
    (p : Fin 2 → ℝ × ℝ) (u : ℤ × ℤ) (U : SourceRGRawKernel) : SourceRGRawKernel :=
  fun n α x => U n α x * renormalizedLatticeCharacter (jetWordMomentum p α) u

/-- Recentring the ordinary endpoint multiplies the complete label
word by its own Fermi phase. -/
theorem JetKernel.recenterSource_value_eq_fermiPhase
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) (u : ℤ × ℤ) :
    (V.recenterSource u).value = sourceRGRawFermiPhase p u V.value := by
  funext n α x
  exact V.translate n α x u

set_option backward.isDefEq.respectTransparency false in
/-- Phase transport commutes with the full signed color datum, even
when the marked input is anchored and has no translation law.
This transports the branching columns from the ordinary kernel
at lattice zero to the chart about the source (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRawColorContraction_fermiPhase
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (K : Fin r → SourceRGRawKernel) (u : ℤ × ℤ) :
    sourceRGRawColorContraction g r d (fun i => sourceRGRawFermiPhase p u (K i)) =
      sourceRGRawFermiPhase p u (sourceRGRawColorContraction g r d K) := by
  classical
  letI : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
  let phase (l : JetLeg) := renormalizedLatticeCharacter
    (infraredSignedMomentum l.1 (p (infraredLabelFlavor l.1))) u
  have hg (l m : JetLeg × (ℤ × ℤ)) (h : g.value l m ≠ 0) : phase l.1 * phase m.1 = 1 := by
    dsimp only [phase]
    rw [← renormalizedLatticeCharacter_add_momentum, g.momentum l m h]
    simp [renormalizedLatticeCharacter, sourceMomentumDot]
  let A := sourceRGRawMaskedInput d.family d.mask K
  let A' (i : Fin r) (α : Fin (d.family.words i).length → JetLeg)
      (x : Fin (d.family.words i).length → ℤ × ℤ) := A i α x * ∏ l, phase (α l)
  have hA : sourceRGRawMaskedInput d.family d.mask (fun i => sourceRGRawFermiPhase p u (K i)) = A' := by
    funext i α x
    by_cases hi : d.mask i α <;>
      simp only [sourceRGRawMaskedInput, A, A', hi, ite_true, ite_false, sourceRGRawFermiPhase,
        jetWordMomentum, renormalizedLatticeCharacter_sum, phase, zero_mul]
  funext n α x
  rw [sourceRGRawFermiPhase, sourceRGRawColorContraction, sourceRGRawColorContraction, hA]
  by_cases hn : n = d.external
  · subst n
    have he : d.external = firstTreeRoleCount (jetKernelOneStepInputRole d.selection
        (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .external := rfl
    rw [sourceRGRawSector, dite_eq_left he, sourceRGRawSector, dite_eq_left he]
    change jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external) d.family g.value A' α x =
      jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external) d.family g.value A α x * _
    unfold jetKernelOneStepAlternatingContraction jetKernelOneStepAlternating
      jetKernelOneStepNormalizedContraction
    have hp (π : Equiv.Perm (Fin d.external)) : (∏ l, phase ((α ∘ π) l)) = ∏ l, phase (α l) :=
      Equiv.prod_comp π (fun l => phase (α l))
    have hc (π : Equiv.Perm (Fin d.external)) :
        jetKernelOneStepContraction (q := d.pairs) (n := d.external) d.family g.value A' (α ∘ π) (x ∘ π) =
          jetKernelOneStepContraction (q := d.pairs) (n := d.external) d.family g.value A (α ∘ π) (x ∘ π) *
            ∏ l, phase ((α ∘ π) l) :=
      sourceRawContraction_mul_labelPhases d.family (fun i => (d.length i).symm ▸ d.even i)
        g.value phase hg A (α ∘ π) (x ∘ π)
    simp_rw [hc, hp]
    simp only [jetWordMomentum, renormalizedLatticeCharacter_sum, phase, Finset.sum_mul, mul_assoc]
  · have hn' : n ≠ firstTreeRoleCount (jetKernelOneStepInputRole d.selection
        (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .external := hn
    simp only [sourceRGRawSector, dite_eq_right hn', zero_mul]

/-- Transport on the chart with one marked endpoint: the ordinary slots
use the recentered kernel and the marked slot uses the same phase
as the output. This identity also applies to each centered column. -/
theorem sourceRGRawColorContraction_recenterSource_fermiPhase
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (root : Fin r) (V : JetKernel p)
    (U : SourceRGRawKernel) (u : ℤ × ℤ) :
    sourceRGRawColorContraction g r d
        (Function.update (fun _ => (V.recenterSource u).value) root (sourceRGRawFermiPhase p u U)) =
      sourceRGRawFermiPhase p u (sourceRGRawColorContraction g r d
        (Function.update (fun _ => V.value) root U)) := by
  classical
  rw [← sourceRGRawColorContraction_fermiPhase]
  congr 1
  funext i
  by_cases h : i = root
  · subst i
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h, JetKernel.recenterSource_value_eq_fermiPhase]

/-- The transport applies to the complete signed marked contraction,
with the normalization of each arity and the one-child sum intact. -/
theorem sourceRGRawMarkedContraction_recenterSource_fermiPhase
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : JetKernel p) (U : SourceRGRawKernel) (u : ℤ × ℤ) :
    sourceRGRawMarkedContraction g (V.recenterSource u).value (sourceRGRawFermiPhase p u U) =
      sourceRGRawFermiPhase p u (sourceRGRawMarkedContraction g V.value U) := by
  funext n α x
  have hs (d : JetKernelOneStepCanonicalSelfIndex) :
      sourceRGRawColorContraction g 1 d.datum (fun _ => sourceRGRawFermiPhase p u U) =
        sourceRGRawFermiPhase p u (sourceRGRawColorContraction g 1 d.datum (fun _ => U)) :=
    sourceRGRawColorContraction_fermiPhase g d.datum (fun _ => U) u
  simp only [sourceRGRawMarkedContraction, hs, sourceRGRawColorContraction_recenterSource_fermiPhase,
    sourceRGRawFermiPhase, ← Finset.sum_mul, ← mul_assoc, tsum_mul_right, add_mul]

/-- The zero-momentum readout retains exactly the complete bilinear
Fermi phase when ordinary and marked coordinates are recentered. -/
theorem sourceRGRawBilinearReadout_fermiPhase (p : Fin 2 → ℝ × ℝ) (u : ℤ × ℤ)
    (U : SourceRGRawKernel) (a b : Fin 2) :
    sourceRGRawBilinearReadout (sourceRGRawFermiPhase p u U) a b =
      sourceRGRawBilinearReadout U a b * renormalizedLatticeCharacter (jetWordMomentum p
        ![(jetBlackLabel a, JetMultiIndex.zero), (jetWhiteLabel b, JetMultiIndex.zero)]) u := by
  unfold sourceRGRawBilinearReadout sourceRGRawFermiPhase
  exact tsum_mul_right

/-- The centered subtraction uses the same phase in the positional
coefficient and in its zero-momentum contact. -/
theorem sourceRGRawMarginalRemainder_fermiPhase (p : Fin 2 → ℝ × ℝ) (u : ℤ × ℤ)
    (U : SourceRGRawKernel) :
    sourceRGRawMarginalRemainder (sourceRGRawFermiPhase p u U) =
      sourceRGRawFermiPhase p u (sourceRGRawMarginalRemainder U) := by
  classical
  funext n α x
  unfold sourceRGRawMarginalRemainder sourceRGRawFermiPhase
  by_cases h : n = 2 ∧ jetWordOrder α = 0 ∧ x = 0 <;>
    simp only [h, and_true, ite_true, ite_false, tsum_mul_right, sub_mul, sub_zero]

/-- The Fermi phase acts isometrically on the entire weighted remainder
space. The shift of the ordinary kernel therefore incurs no change in
the remainder operator bound (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
@[expose] noncomputable def sourceRGRawSourcePhaseIsometry
    (p : Fin 2 → ℝ × ℝ) (u : ℤ × ℤ) : SourceRGRawSourceSpace →ₗᵢ[ℂ] SourceRGRawSourceSpace := by
  let P (i : SourceRGRawSourceIndex) := renormalizedLatticeCharacter (jetWordMomentum p i.2.1) u
  have hP i : ‖P i‖ = 1 := renormalizedLatticeCharacter_norm _ _
  let vmap (v : SourceRGRawSourceSpace) : SourceRGRawSourceSpace :=
    ⟨fun i => v i * P i, memℓp_gen (by
      have hv : Summable fun i => ‖v i‖ := by simpa using v.2.summable
      simpa only [ENNReal.toReal_one, Real.rpow_one, norm_mul, hP, mul_one] using hv)⟩
  refine { toFun := vmap, map_add' := ?_, map_smul' := ?_, norm_map' := ?_ }
  · intro v w
    apply Subtype.ext
    funext i
    simp only [vmap, lp.coeFn_add, Pi.add_apply, add_mul]
  · intro c v
    apply Subtype.ext
    funext i
    simp only [vmap, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
  · intro v
    simp only [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal),
      ENNReal.toReal_one, div_one, Real.rpow_one]
    apply tsum_congr
    intro i
    change ‖v i * P i‖ = ‖v i‖
    rw [norm_mul, hP, mul_one]

end TiltedIsing.Impl.RG
