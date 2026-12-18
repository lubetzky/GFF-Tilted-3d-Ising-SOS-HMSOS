-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarOrderedWord
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarTaggedDatum

/-! # Absolute planar root mass at the finite section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Transfer Weak51
open scoped Classical

private theorem uvFieldTaggedColor_norm_le_of_childMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (U : ℕ → Raw) (E : Raw) (k n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (hU : ∀ l α y, ∑ j : Fin (k+1), ‖U j.val l α y‖ ≤ ‖E l α y‖)
    (hHistory : ∀ (α : Fin d.external → JetLeg) (y : Fin d.external → Pt)
      (σ : Equiv.Perm (Fin d.external)), Summable (fun i =>
        ‖correctionRetainedHistoryRow d.family g.value
          (sourceRGRawMaskedInput d.family d.mask (fun _ => E)) (α ∘ σ) (y ∘ σ) i‖)) :
    ‖physicalT3NativeUVPlanarTaggedColor g d U k n a x‖ ≤
      ‖vacuumPlanarCorrectionColorEnvelope g d (fun _ => E) n a x‖ := by
  by_cases hn : n = d.external
  · subst n
    have hChild (j : ℕ) (l : ℕ) (α : Fin l → JetLeg) (y : Fin l → Pt) (hj : j ≤ k) :
        ‖U j l α y‖ ≤ ‖E l α y‖ :=
      (Finset.single_le_sum (fun w _ => norm_nonneg (U w.val l α y))
        (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (k+1)))).trans (hU l α y)
    exact (physicalT3_nativeUVPlanarTaggedDatum_limit_of_childMass
      (l := (pure () : Filter Unit)) g d (fun _ => U) U E k
      (fun _ _ _ _ => tendsto_const_nhds) (fun _ => hU) hChild a x (hHistory a x)).1 ()
  · simp only [JetKernelOneStepColorDatum.external] at hn
    simp [physicalT3NativeUVPlanarTaggedColor, sourceRGRawColorContraction,
      vacuumPlanarCorrectionColorEnvelope, sourceRGRawSector, hn]

private theorem uvFieldTaggedRoot_norm_le_of_childMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (U : ℕ → Raw) (E : Raw) (k n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (hU : ∀ l α y, ∑ j : Fin (k+1), ‖U j.val l α y‖ ≤ ‖E l α y‖)
    (hHistory : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r+1))
      (α : Fin d.external → JetLeg) (y : Fin d.external → Pt)
      (σ : Equiv.Perm (Fin d.external)), Summable (fun i =>
        ‖correctionRetainedHistoryRow d.family g.value
          (sourceRGRawMaskedInput d.family d.mask (fun _ => E)) (α ∘ σ) (y ∘ σ) i‖))
    (j : OrderedFieldRoot) :
    ‖physicalT3NativeUVPlanarTaggedRoot g U k j n a x‖ ≤
      vacuumPlanarCorrectionRootEnvelope g (fun _ => E) [] n a x j := by
  have hEmpty {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) :
      vacuumPlanarAllocatedCorrectionEnvelope g d (fun _ => E) [] n a x =
        ‖((r+1).factorial : ℂ)⁻¹‖ *
          ‖vacuumPlanarCorrectionColorEnvelope g d (fun _ => E) n a x‖ := by
    have hSub (owner : Fin ([] : SourceWord).length → Fin (r+1)) (v : Fin (r+1)) :
        subword [] owner v = [] := by simp [subword, List.ofFn_zero]
    simp only [vacuumPlanarAllocatedCorrectionEnvelope, List.length_nil, hSub,
      Nat.factorial_zero, Nat.cast_one, inv_one, norm_one, Finset.prod_const_one,
      one_mul, Fintype.sum_unique]
  rcases j with _ | (d | ⟨r,d⟩)
  · exact (Finset.single_le_sum (fun w _ => norm_nonneg (U w.val n a x))
      (Finset.mem_univ (⟨k, Nat.lt_succ_self k⟩ : Fin (k+1)))).trans (hU n a x)
  · simpa only [physicalT3NativeUVPlanarTaggedRoot, vacuumPlanarCorrectionRootEnvelope, hEmpty,
      Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, norm_one, one_mul] using
      uvFieldTaggedColor_norm_le_of_childMass g d.datum U E k n a x hU (hHistory 0 d.datum)
  · simp only [physicalT3NativeUVPlanarTaggedRoot, vacuumPlanarCorrectionRootEnvelope, hEmpty,
      norm_mul]
    exact mul_le_mul_of_nonneg_left
      (uvFieldTaggedColor_norm_le_of_childMass g d U E k n a x hU (hHistory (r+1) d))
      (norm_nonneg _)

/-- At a pinned quotient coordinate, the sector envelope bounds the absolute
sum over planar images and tagged roots. This also applies with a finite
restriction on all child positions, so finite-section root readback uses
the same absolute mass as the limiting planar row. -/
theorem uvFieldPlanarTaggedImageRows_norm_summable_of_childMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (E : Raw)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hMass : Summable (fun u : (Σ n, CorrectionPositiveWord n 0) × OrderedFieldRoot =>
      vacuumPlanarCorrectionSectorRoot g (fun _ => E) Fin.elim0 κ ρ s u.1 u.2))
    (Γ : AddSubgroup Pt) (n : ℕ) (a : Fin (n+2) → JetLeg)
    (τ : Fin (n+1) → AddChar Γ ℂ) (hτ : ∀ j γ, ‖τ j γ‖ = 1)
    (q : Fin (n+1) → Pt ⧸ Γ) (k : ℕ) (U : ℕ → Raw)
    (hU : ∀ l α y, ∑ j : Fin (k+1), ‖U j.val l α y‖ ≤ ‖E l α y‖)
    (hHistory : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r+1))
      (α : Fin d.external → JetLeg) (y : Fin d.external → Pt)
      (σ : Equiv.Perm (Fin d.external)), Summable (fun i =>
        ‖correctionRetainedHistoryRow d.family g.value
          (sourceRGRawMaskedInput d.family d.mask (fun _ => E)) (α ∘ σ) (y ∘ σ) i‖)) :
    Summable (fun u : (Fin (n+1) → Γ) × OrderedFieldRoot =>
      ‖(∏ j, τ j (u.1 j)) * physicalT3NativeUVPlanarTaggedRoot g U k u.2 (n+2) a
        (Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ _ (q,u.1)))‖) := by
  let f (u : (Fin (n+1) → Γ) × OrderedFieldRoot) :
      (Fin (n+1) → Pt) × OrderedFieldRoot :=
    (finiteVolumeRelativeImageEquiv Γ _ (q,u.1),u.2)
  have hf : Function.Injective f := by
    intro u v huv
    refine Prod.ext ?_ (congrArg (fun v : (Fin (n+1) → Pt) × OrderedFieldRoot => v.2) huv)
    exact congrArg Prod.snd ((finiteVolumeRelativeImageEquiv Γ _).injective (congrArg Prod.fst huv))
  have hSum := (physicalT3_nativeUVPlanarPinnedRoots_summable_of_sectorMass
    g (fun _ => E) hκ hρ hs hMass n a).comp_injective hf
  apply hSum.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro u
  rw [norm_mul, norm_prod]
  simp only [hτ, Finset.prod_const_one, one_mul]
  exact uvFieldTaggedRoot_norm_le_of_childMass g U E k (n+2) a
    (Fin.cons 0 (f u).1) hU hHistory u.2

end TiltedIsing.Impl.RG.Packet3
