-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarRootImages
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarTaggedDatum

/-! # Signed cutoff-zero planar correction at a fixed total primitive order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge
open scoped Classical ENNReal Topology

/-- Sum the ordered child assignments of a colour datum at a fixed total
primitive order. Each assignment uses the original signed contraction. -/
@[expose] noncomputable def physicalT3NativeUVPlanarTaggedColor
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (U : ℕ → Raw) (k : ℕ) : Raw :=
  fun n a x => ∑ z ∈ Finset.univ.filter (fun z : Fin (r+1) → Fin (k+1) =>
    ∑ j, (z j).val = k),
      sourceRGRawColorContraction g (r+1) d (fun j => U (z j).val) n a x

/-- The primitive order of a carry is the order of its child.
Contraction roots retain the original colour datum and branching factorial. -/
@[expose] noncomputable def physicalT3NativeUVPlanarTaggedRoot
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (U : ℕ → Raw) (k : ℕ) : OrderedFieldRoot → Raw
  | .inl _ => U k
  | .inr (.inl d) => physicalT3NativeUVPlanarTaggedColor g d.datum U k
  | .inr (.inr ⟨r,d⟩) => fun n a x => ((r+2).factorial : ℂ)⁻¹ *
      physicalT3NativeUVPlanarTaggedColor g d U k n a x

private theorem nativeUVPlanarTaggedColor_limit
    {I : Type*} {l : Filter I} {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) {r : ℕ}
    (d : JetKernelOneStepColorDatum (r+1)) (K : I → ℕ → Raw) (V : ℕ → Raw) (E : Raw) (k : ℕ)
    (hlim : ∀ j n a x, Tendsto (fun t => K t j n a x) l (𝓝 (V j n a x)))
    (hK : ∀ t n a x, ∑ j : Fin (k+1), ‖K t j.val n a x‖ ≤ ‖E n a x‖)
    (hV : ∀ j n a x, j ≤ k → ‖V j n a x‖ ≤ ‖E n a x‖)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (hE : ∀ (α : Fin d.external → JetLeg) (y : Fin d.external → Pt)
      (σ : Equiv.Perm (Fin d.external)), Summable (fun i =>
      ‖correctionRetainedHistoryRow d.family g.value
        (sourceRGRawMaskedInput d.family d.mask (fun _ => E)) (α ∘ σ) (y ∘ σ) i‖)) :
    (∀ t, ‖physicalT3NativeUVPlanarTaggedColor g d (K t) k n a x‖ ≤
      ‖vacuumPlanarCorrectionColorEnvelope g d (fun _ => E) n a x‖) ∧
    Tendsto (fun t => physicalT3NativeUVPlanarTaggedColor g d (K t) k n a x)
      l (𝓝 (physicalT3NativeUVPlanarTaggedColor g d V k n a x)) := by
  by_cases hn : n = d.external
  · subst n
    exact physicalT3_nativeUVPlanarTaggedDatum_limit_of_childMass g d K V E k hlim hK hV a x (hE a x)
  · simp only [JetKernelOneStepColorDatum.external] at hn
    simp [physicalT3NativeUVPlanarTaggedColor, sourceRGRawColorContraction,
      vacuumPlanarCorrectionColorEnvelope, sourceRGRawSector, hn]
    exact tendsto_const_nhds

private theorem nativeUVPlanar_emptyAllocated_envelope
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (E : Raw)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    vacuumPlanarAllocatedCorrectionEnvelope g d (fun _ => E) [] n a x =
      ‖((r+1).factorial : ℂ)⁻¹‖ * ‖vacuumPlanarCorrectionColorEnvelope g d (fun _ => E) n a x‖ := by
  have hSub (owner : Fin ([] : SourceWord).length → Fin (r+1)) (j : Fin (r+1)) :
      subword [] owner j = [] := by simp [subword, List.ofFn_zero]
  simp only [vacuumPlanarAllocatedCorrectionEnvelope, List.length_nil, hSub,
    Nat.factorial_zero, Nat.cast_one, inv_one, norm_one, Finset.prod_const_one,
    one_mul, Fintype.sum_unique]

/-- The original patch limit commutes with summation of the tagged
correction roots and all nonroot plane images at a fixed receiving
coordinate. The compensating order contributes through the same child
window as every other primitive order. -/
theorem physicalT3_nativeUVPlanarTaggedRootImages_tendsto_of_childMass
    {I : Type*} {l : Filter I} [l.NeBot] {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (E : Raw)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hMass : Summable (fun u : (Σ n, CorrectionPositiveWord n 0) × OrderedFieldRoot =>
      vacuumPlanarCorrectionSectorRoot g (fun _ => E) Fin.elim0 κ ρ s u.1 u.2))
    (Γ : AddSubgroup Pt) (n : ℕ) (a : Fin (n+2) → JetLeg)
    (τ : Fin (n+1) → AddChar Γ ℂ) (hτ : ∀ j γ, ‖τ j γ‖ = 1)
    (q : Fin (n+1) → Pt ⧸ Γ) (k : ℕ)
    (K : I → ℕ → Raw) (V : ℕ → Raw)
    (hlim : ∀ j n a x, Tendsto (fun t => K t j n a x) l (𝓝 (V j n a x)))
    (hK : ∀ t n a x, ∑ j : Fin (k+1), ‖K t j.val n a x‖ ≤ ‖E n a x‖)
    (hHist : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r+1))
      (α : Fin d.external → JetLeg) (y : Fin d.external → Pt)
      (σ : Equiv.Perm (Fin d.external)), Summable (fun i =>
        ‖correctionRetainedHistoryRow d.family g.value
          (sourceRGRawMaskedInput d.family d.mask (fun _ => E)) (α ∘ σ) (y ∘ σ) i‖)) :
    let row (U : ℕ → Raw) :=
      ∑' u : (Fin (n+1) → Γ) × OrderedFieldRoot,
        (∏ j, τ j (u.1 j)) * physicalT3NativeUVPlanarTaggedRoot g U k u.2 (n+2) a
          (@Fin.cons (n+1) (fun _ => Pt) 0 (finiteVolumeRelativeImageEquiv Γ _ (q,u.1)))
    Tendsto (fun t => row (K t)) l (𝓝 (row V)) := by
  intro row
  have hChild (t) (j : ℕ) (n) (a : Fin n → JetLeg) (x : Fin n → Pt) (hj : j ≤ k) :
      ‖K t j n a x‖ ≤ ‖E n a x‖ :=
    (Finset.single_le_sum (fun w _ => norm_nonneg (K t w.val n a x))
      (Finset.mem_univ (⟨j,Nat.lt_succ_of_le hj⟩ : Fin (k+1)))).trans (hK t n a x)
  have hV j n a x hj := le_of_tendsto (hlim j n a x).norm
    (Eventually.of_forall fun t => hChild t j n a x hj)
  have hColor {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (x : Fin (n+2) → Pt) :=
    nativeUVPlanarTaggedColor_limit g d K V E k hlim hK hV (n+2) a x (hHist r d)
  let phase (γ : Fin (n+1) → Γ) := ∏ j, τ j (γ j)
  let x (γ : Fin (n+1) → Γ) : Fin (n+2) → Pt :=
    Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ _ (q,γ))
  let f (u : (Fin (n+1) → Γ) × OrderedFieldRoot) :
      (Fin (n+1) → Pt) × OrderedFieldRoot := (finiteVolumeRelativeImageEquiv Γ _ (q,u.1),u.2)
  have hf : Function.Injective f := by
    intro u v h
    refine Prod.ext ?_ (congrArg (fun v : (Fin (n+1) → Pt) × OrderedFieldRoot => v.2) h)
    exact congrArg Prod.snd ((finiteVolumeRelativeImageEquiv Γ _).injective (congrArg Prod.fst h))
  have hSum := (physicalT3_nativeUVPlanarPinnedRoots_summable_of_sectorMass
    g (fun _ => E) hκ hρ hs hMass n a).comp_injective hf
  apply tendsto_tsum_of_dominated_convergence hSum
  · intro u
    apply Tendsto.const_mul
    rcases u with ⟨γ, _ | (d | ⟨r,d⟩)⟩
    · exact hlim k (n+2) a (x γ)
    · exact (hColor d.datum (x γ)).2
    · exact (hColor d (x γ)).2.const_mul _
  · refine Eventually.of_forall (fun t u => ?_)
    change ‖phase u.1 * physicalT3NativeUVPlanarTaggedRoot g (K t) k u.2 (n+2) a (x u.1)‖ ≤ _
    have hPhase : ‖phase u.1‖ = 1 := by simp [phase, norm_prod, hτ]
    rw [norm_mul, hPhase, one_mul]
    change ‖physicalT3NativeUVPlanarTaggedRoot g (K t) k u.2 (n+2) a (x u.1)‖ ≤
      vacuumPlanarCorrectionRootEnvelope g (fun _ => E) [] (n+2) a (x u.1) u.2
    rcases u with ⟨γ, _ | (d | ⟨r,d⟩)⟩
    · exact hChild t k (n+2) a (x γ) le_rfl
    · simp only [physicalT3NativeUVPlanarTaggedRoot, vacuumPlanarCorrectionRootEnvelope,
        nativeUVPlanar_emptyAllocated_envelope, Nat.zero_add, Nat.factorial_one, Nat.cast_one,
        inv_one, norm_one, one_mul]
      exact (hColor d.datum (x γ)).1 t
    · simp only [physicalT3NativeUVPlanarTaggedRoot, vacuumPlanarCorrectionRootEnvelope,
        nativeUVPlanar_emptyAllocated_envelope, norm_mul]
      exact mul_le_mul_of_nonneg_left ((hColor d (x γ)).1 t) (norm_nonneg _)

end TiltedIsing.Impl.RG.Packet3
