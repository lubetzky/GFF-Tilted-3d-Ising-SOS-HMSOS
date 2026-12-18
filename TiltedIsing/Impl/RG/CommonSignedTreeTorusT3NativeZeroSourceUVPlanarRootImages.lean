-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionSectorEnvelope
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumePeriodization

/-! # Planar correction roots on the pinned cutoff-zero image fibres -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge
open scoped Classical Topology

private theorem nativeUVPlanarRootEnvelope_nonneg
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (E : SourceWord → Raw)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) (i : OrderedFieldRoot) :
    0 ≤ vacuumPlanarCorrectionRootEnvelope g E [] n a x i := by
  rcases i with _ | (d | ⟨r,d⟩)
  · exact norm_nonneg _
  · unfold vacuumPlanarCorrectionRootEnvelope vacuumPlanarAllocatedCorrectionEnvelope
    positivity
  · unfold vacuumPlanarCorrectionRootEnvelope vacuumPlanarAllocatedCorrectionEnvelope
    positivity

/-- The ordinary correction budget supplies joint absolute summability over
correction roots and every nonroot planar displacement at a fixed exterior
degree and label word. The retained-word weight pays for this restriction. -/
theorem physicalT3_nativeUVPlanarPinnedRoots_summable_of_sectorMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (E : SourceWord → Raw)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hMass : Summable (fun u : (Σ n, CorrectionPositiveWord n 0) × OrderedFieldRoot =>
      vacuumPlanarCorrectionSectorRoot g E Fin.elim0 κ ρ s u.1 u.2))
    (n : ℕ) (a : Fin (n+2) → JetLeg) :
    Summable (fun u : (Fin (n+1) → Pt) × OrderedFieldRoot =>
      vacuumPlanarCorrectionRootEnvelope g E [] (n+2) a (Fin.cons 0 u.1) u.2) := by
  let z (x : Fin (n+1) → Pt) : CorrectionPositiveWord n 0 :=
    (⟨fun i : Fin (n+2) => (a i, @Fin.cons (n+1) (fun _ => Pt) 0 x i), by simp⟩, Fin.elim0)
  let f (u : (Fin (n+1) → Pt) × OrderedFieldRoot) :
      (Σ n, CorrectionPositiveWord n 0) × OrderedFieldRoot := (⟨n,z u.1⟩,u.2)
  have hz : Function.Injective z := by
    intro x y h
    funext i
    have hxy := congrArg (fun w : CorrectionPositiveWord n 0 => (w.1.val i.succ).2) h
    simpa only [z, Fin.cons_succ] using hxy
  have hf : Function.Injective f := by
    intro u v h
    refine Prod.ext (hz ?_) ?_
    swap
    · exact congrArg (fun y : (Σ n, CorrectionPositiveWord n 0) × OrderedFieldRoot => y.2) h
    have he := congrArg Prod.fst h
    change (⟨n,z u.1⟩ : Σ n, CorrectionPositiveWord n 0) = ⟨n,z v.1⟩ at he
    simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using he
  let c := (ρ^(n+2) * s^(((n+2 : ℕ) : ℝ)/2-2)) *
    (s ^ jetWordOrder a / ((n+2).factorial : ℝ))
  have hc : 0 < c := by unfold c; positivity
  apply (summable_mul_left_iff hc.ne').mp
  refine (hMass.comp_injective hf).of_nonneg_of_le (fun u => mul_nonneg hc.le
    (nativeUVPlanarRootEnvelope_nonneg g E _ a _ u.2)) ?_
  intro u
  have hweight : s ^ jetWordOrder a / ((n+2).factorial : ℝ) ≤
      correctionRetainedWordWeight κ s (z u.1) := by
    unfold correctionRetainedWordWeight
    change _ ≤ s ^ jetWordOrder a * Real.exp _ / ((n+2).factorial : ℝ)
    have he : 1 ≤ Real.exp (κ * Real.sqrt (s * Metric.diam
        (Set.range (rgIntegerDisplacement ∘ Prod.snd ∘ (z u.1).1.val) ∪
          Set.range (rgIntegerDisplacement ∘ (z u.1).2)))) :=
      Real.one_le_exp_iff.mpr (mul_nonneg hκ (Real.sqrt_nonneg _))
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he
      (pow_nonneg hs.le (jetWordOrder a))
  change c * vacuumPlanarCorrectionRootEnvelope g E [] (n+2) a (Fin.cons 0 u.1) u.2 ≤
    vacuumPlanarCorrectionSectorRoot g E Fin.elim0 κ ρ s ⟨n,z u.1⟩ u.2
  simp only [vacuumPlanarCorrectionSectorRoot, List.ofFn_zero, c]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hweight (by positivity))
    (nativeUVPlanarRootEnvelope_nonneg g E _ a _ u.2)

/-- Joint planar root and image summability commutes with the signed
cutoff-window limit. A subset of the correction roots may be fixed before
the limit. Every individual nonroot image keeps its leg character. -/
theorem physicalT3_nativeUVPlanarRootImages_tendsto_of_sectorMass
    {I : Type*} {l : Filter I} {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (E : SourceWord → Raw)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hMass : Summable (fun u : (Σ n, CorrectionPositiveWord n 0) × OrderedFieldRoot =>
      vacuumPlanarCorrectionSectorRoot g E Fin.elim0 κ ρ s u.1 u.2))
    (Γ : AddSubgroup Pt) (n : ℕ) (a : Fin (n+2) → JetLeg)
    (τ : Fin (n+1) → AddChar Γ ℂ) (hτ : ∀ j γ, ‖τ j γ‖ = 1)
    (q : Fin (n+1) → Pt ⧸ Γ) (R : Set OrderedFieldRoot)
    (K : I → (Fin (n+1) → Pt) → R → ℂ) (V : (Fin (n+1) → Pt) → R → ℂ)
    (hlim : ∀ x i, Tendsto (fun t => K t x i) l (𝓝 (V x i)))
    (hdom : ∀ᶠ t in l, ∀ x (i : R),
      ‖K t x i‖ ≤ vacuumPlanarCorrectionRootEnvelope g E [] (n+2) a (Fin.cons 0 x) i.val) :
    Tendsto (fun t => ∑' u : (Fin (n+1) → Γ) × R,
      (∏ j, τ j (u.1 j)) * K t (finiteVolumeRelativeImageEquiv Γ _ (q,u.1)) u.2)
      l (𝓝 (∑' u : (Fin (n+1) → Γ) × R,
        (∏ j, τ j (u.1 j)) * V (finiteVolumeRelativeImageEquiv Γ _ (q,u.1)) u.2)) := by
  let x (γ : Fin (n+1) → Γ) := finiteVolumeRelativeImageEquiv Γ (Fin (n+1)) (q,γ)
  let f (u : (Fin (n+1) → Γ) × R) : (Fin (n+1) → Pt) × OrderedFieldRoot := (x u.1,u.2.val)
  have hf : Function.Injective f := by
    intro u v h
    refine Prod.ext ?_ (Subtype.ext (congrArg Prod.snd h))
    exact congrArg Prod.snd ((finiteVolumeRelativeImageEquiv Γ _).injective (congrArg Prod.fst h))
  have hSum := (physicalT3_nativeUVPlanarPinnedRoots_summable_of_sectorMass
    g E hκ hρ hs hMass n a).comp_injective hf
  apply tendsto_tsum_of_dominated_convergence hSum
  · intro u
    exact (hlim (x u.1) u.2).const_mul _
  · filter_upwards [hdom] with t ht u
    have hPhase : ‖∏ j, τ j (u.1 j)‖ = 1 := by simp [norm_prod, hτ]
    rw [norm_mul, hPhase, one_mul]
    exact ht _ _

end TiltedIsing.Impl.RG.Packet3
