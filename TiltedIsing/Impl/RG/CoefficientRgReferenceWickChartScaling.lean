-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickProjectedScaling
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickRouteCarrier
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import Mathlib.Tactic

/-! # Chart transport at the momenta queried by a reference shell -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- An active reference line is strictly inside the adapted outer
radius of its shell. The cutoff vanishes on the outer face as well
as beyond it (§5.4.1 [`sec:infrared-scales`]). -/
theorem criticalComplexReferenceShell_adaptedNorm_lt
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)
    (w : Fin 2) (q : ℝ × ℝ) (hq : criticalComplexShells D z true j w q ≠ 0) :
    momentumNorm (D.A q) < 2 * infraredScale D.shell j := by
  by_contra! hout
  have hcut (k : ℕ) (hk : j ≤ k) : adaptedInfraredCutoff D k q = 0 := by
    have hs : 0 < infraredScale D.shell k :=
      div_pos D.shell.dStar.property (by positivity)
    have hscale := jetKernelOneStep_scale_antitone D.shell hk
    unfold adaptedInfraredCutoff
    rw [map_smul]
    apply D.shell.chi_zero
    change 2 ≤ momentumNorm ((infraredScale D.shell k)⁻¹ * (D.A q).1,
      (infraredScale D.shell k)⁻¹ * (D.A q).2)
    rw [momentumNorm_scale _ _ (inv_pos.mpr hs)]
    rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ hs]
    exact (mul_le_mul_of_nonneg_left hscale (by norm_num)).trans hout
  exact hq (by simp [criticalComplexShells, jetWickAdaptedRunningMultiplier,
    adaptedInfraredShellCutoff, hcut j le_rfl, hcut (j + 1) (Nat.le_succ j)])

/-- The open adapted region lies strictly inside the circular
plateau, so points of this region can be used in interior symbol tests. -/
theorem momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt
    (D : AdaptedInfraredCutoffData) (j : ℕ) (q : ℝ × ℝ)
    (hq : momentumNorm (D.A q) < 2 * infraredScale D.shell j) :
    momentumNorm q < jetEnlargedSamplingRadius D j := by
  let v : ℂ := ⟨q.1, q.2⟩
  have h := jetShell_norm_le_adaptedMomentumInverse D v
  rw [show (v.re, v.im) = q from Prod.eta q,
    show ‖v‖ = momentumNorm q from jetComplexCoordinates_norm q] at h
  have hmax : 0 < max 1 ‖jetAdaptedMomentumInverse D‖ :=
    zero_lt_one.trans_le (le_max_left _ _)
  calc
    _ ≤ max 1 ‖jetAdaptedMomentumInverse D‖ * momentumNorm (D.A q) :=
      h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
    _ < _ := mul_lt_mul_of_pos_left hq hmax

/-- A tuple assembled in the original occurrence order lies in the
open adapted region whenever its retained momenta and every active
line lie there. This is the region needed to apply the previous
step's reference symbol comparison (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem referenceWickWord_adaptedNorm_lt
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (u : Fin n → ℝ × ℝ) (t : Fin q → ℝ × ℝ)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (hu : ∀ i, momentumNorm (D.A (u i)) < 2 * infraredScale D.shell j)
    (ht : ∀ e, criticalComplexShells D z true j (w e) (t e) ≠ 0) :
    let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
    ∀ v i, momentumNorm (D.A (ℓ (A.routedSlotsEquiv d hd ⟨v, i⟩))) <
      2 * infraredScale D.shell j := by
  intro ℓ v i
  have hℓ (l : Fin (q + q + n)) :
      momentumNorm (D.A (ℓ l)) < 2 * infraredScale D.shell j := by
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · refine Fin.addCases (fun e => ?_) (fun e => ?_) l
      · simpa only [ℓ, Fin.append_left, Function.comp_apply] using
          criticalComplexReferenceShell_adaptedNorm_lt D z j (w (σ.symm e)) _ (ht (σ.symm e))
      · simpa only [ℓ, Fin.append_left, Fin.append_right] using
          criticalComplexReferenceShell_adaptedNorm_lt D z j (w e) _ (ht e)
    · simpa only [ℓ, Fin.append_right] using hu l
  exact hℓ _

/-- Chart comparison of one full signed contraction on the shared
adapted input region. The vertex comparison is queried only at conserved
incoming momenta, including for inherited vertices with derivatives.
The determinant factor depends on the retained degree (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem JetKernel.oneStepMaskedContraction_referenceChartScaling_of_symbols
    (D D₀ : AdaptedInfraredCutoffData) (hs : D.shell.dStar = D₀.shell.dStar)
    (hχ : D.shell.chi = D₀.shell.chi) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r q n : ℕ} [Nonempty (Fin r)]
    (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 2)))
    (heven : ∀ v, Even (A.words v).length)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel D.shell.p) (K₀ : Fin r → JetKernel D₀.shell.p)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    {κ ρ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true j))
      κ s c₁ cΓ)
    (S₀ : JetKernelTreeShellControl (sourceRGShellPairing D₀ (criticalComplexShells D₀ z true j))
      κ s c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hK : ∀ v, (K v).FiniteAt κ ρ s) (hK₀ : ∀ v, (K₀ v).FiniteAt κ ρ s)
    (hExact : ∀ v, (K v).ExactMomentumSupport (jetEnlargedSamplingRadius D j))
    (hExact₀ : ∀ v, (K₀ v).ExactMomentumSupport (jetEnlargedSamplingRadius D₀ j))
    (hflavor : ∀ v, (K v).ReferenceFlavorNeutral)
    (hflavor₀ : ∀ v, (K₀ v).ReferenceFlavorNeutral)
    (α : Fin (n + 2) → Fin 4) (u : Fin (n + 2) → ℝ × ℝ)
    (hα : ∑ i, referenceFlavorCharge (α i) = 0)
    (hret : ∑ i, infraredPhysicalMomenta D₀.shell.p α u i = 0)
    (hu : ∀ i, momentumNorm (D₀.A (u i)) < 2 * infraredScale D₀.shell j) :
    let T := D₀.A.trans D.A.symm
    let Δ := (|LinearMap.det D.A.toLinearEquiv.toLinearMap| /
      |LinearMap.det D₀.A.toLinearEquiv.toLinearMap| : ℝ)
    let g := sourceRGShellPairing D (criticalComplexShells D z true j)
    let g₀ := sourceRGShellPairing D₀ (criticalComplexShells D₀ z true j)
    let M (v : Fin r) (a : Fin (A.words v).length → JetLeg) :=
      mask v (fun i => (a (Fin.cast (hd v).symm i)).1)
    (∀ v (b : Fin (d v + 2) → Fin 4) (p : Fin (d v + 2) → ℝ × ℝ),
      (∀ i, momentumNorm (D₀.A (p i)) < 2 * infraredScale D₀.shell j) →
      (∑ i, infraredPhysicalMomenta D₀.shell.p b p i) = 0 →
      (K v).symbol (d v + 1) b (T ∘ p) =
        (Δ : ℂ) ^ (d v / 2) * (K₀ v).symbol (d v + 1) b p) →
    (JetKernel.oneStepMaskedContraction g A (by omega) heven M K).symbol (n + 1) α (T ∘ u) =
      (Δ : ℂ) ^ (n / 2) *
        (JetKernel.oneStepMaskedContraction g₀ A (by omega) heven M K₀).symbol (n + 1) α u := by
  intro T Δ g g₀ M hsymbol
  have hzero : (∑ i, infraredPhysicalMomenta D.shell.p α (T ∘ u) i) = 0 := by
    rw [jetPhysicalMomentum_sum, referenceWordMomentum_eq_zero_of_flavorNeutral _ _ hα,
      zero_add]
    rw [jetPhysicalMomentum_sum, referenceWordMomentum_eq_zero_of_flavorNeutral _ _ hα,
      zero_add] at hret
    change (∑ i, jetLabelSign (α i) • T (u i)) = 0
    simp only [← T.map_smul]
    change (∑ i, T.toLinearEquiv.toAddMonoidHom (jetLabelSign (α i) • u i)) = 0
    rw [← map_sum, show (∑ i, jetLabelSign (α i) • u i) = 0 from hret, map_zero]
  have hu₀ (i : Fin (n + 2)) : momentumNorm (u i) ≤ jetEnlargedSamplingRadius D₀ j :=
    (momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt D₀ j _ (hu i)).le
  have hu' (i : Fin (n + 2)) :
      momentumNorm ((T ∘ u) i) ≤ jetEnlargedSamplingRadius D j := by
    apply (momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt D j _ ?_).le
    simpa only [T, Function.comp_apply, ContinuousLinearEquiv.trans_apply, D.A.apply_symm_apply,
      infraredScale, hs] using hu i
  have hrec (x : ℝ × ℝ) (hx : x = 0) : InfraredReciprocalMomentum x :=
    ⟨0, 0, by rw [hx]; simp only [Int.cast_zero, mul_zero]; exact Prod.ext rfl rfl⟩
  apply JetKernel.oneStepMaskedContraction_scaling_of_routedIntegrals D D₀ z j hz
    A heven d hd K K₀ mask S S₀ hκ hρ hK hK₀ hExact hExact₀ α (T ∘ u) u
    ⟨hu', hrec _ hzero⟩ ⟨hu₀, hrec _ hret⟩
  intro π σ w
  have hαπ : ∑ i, referenceFlavorCharge ((α ∘ π) i) = 0 :=
    (Equiv.sum_comp π (referenceFlavorCharge ∘ α)).trans hα
  have hdEven (v : Fin r) : Even (d v) := by
    obtain ⟨a, ha⟩ := heven v
    rw [hd v] at ha
    exact ⟨a - 1, by omega⟩
  simpa only [T, Δ, Function.comp_assoc, Nat.add_sub_cancel] using
    (coefficientRgReferenceWickRoutedIntegral_detScaling_of_vertices D D₀ hs hχ z j
      A σ w (α ∘ π) (u ∘ π) hαπ d hd hdEven K K₀ mask hflavor hflavor₀ (by
        intro hc hsum G a k t ℓ ht v _
        have hword := referenceWickWord_adaptedNorm_lt D₀ z j A σ w (u ∘ π) t d hd
          (fun i => hu (π i)) ht v
        have ht₀ (e : Fin q) : momentumNorm (t e) ≤ jetEnlargedSamplingRadius D₀ j :=
          (momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt D₀ j _
            (criticalComplexReferenceShell_adaptedNorm_lt D₀ z j (w e) (t e) (ht e))).le
        have hcarrier := A.wickWord_carrier_of_routeMomenta
          (A.owner (Fin.natAdd (q + q) 0)) σ hc D₀.shell.p w (α ∘ π) (u ∘ π) d hd
          hsum (fun i => hu₀ (π i)) k ht₀ v
        exact hsymbol v _ _ hword hcarrier.2))

end TiltedIsing.Impl.RG
