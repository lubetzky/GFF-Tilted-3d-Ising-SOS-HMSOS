-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasMobius

/-! # Anchored label sums for the marked gas

Definition 3.27 [`def:interface-perturbation`] (`eq:interface-contact-norm`: `∑_{X ∋ p} |b_X| e^{-3 t m_X/4} ≤ C e^{-ct}`) and
the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`] (the factor `3^{C m_X}` is absorbed in the reserved `e^{t m_X/4}`; "Every such label touches `W^{𝓘_𝒳}`. A surviving contact face
belongs to `W` because its tile is in `A_X^φ`").

* `interface_activity_mul_pow_le`: `|a_t(X)| 3^k ≤ |b_X| e^{-3 t m_X/4}` as soon as `k log 3 ≤ t m_X / 4`;
* `interfaceAnchoredLabelSum_le`: for a finite set `D` of contact plaquettes and `t ≥ t_0`, the sum over labels whose
  carrier meets `D` of `|b_X| e^{-3 t m_X/4}` is at most `|D| · C e^{-c t}`;
* `interfaceRefCarrier_face_mem_markFaces`: the reference face of a plaquette of `φ ∩ N_X` lies in the footprint
  faces of `X` (the footprint contains the closure faces; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical ENNReal symmDiff
open scoped InterfaceDiscreteMeasurable
noncomputable section

section Scalar

variable {C₀ : ℕ} (F : InterfaceContactFamily C₀)

/-- Absorption of an exponential-in-mass factor into the reserved decay: if `k log 3 ≤ t m / 4` then
`|a_t(X)| 3^k ≤ |b_X| e^{-3 t m_X / 4}`. -/
theorem interface_activity_mul_pow_le (t : ℝ) (w : Option F.Sector) (x : F.Label w) (k : ℕ)
    (hk : (k : ℝ) * Real.log 3 ≤ t * (F.mass w x : ℝ) / 4) :
    |contactActivity F t w x| * (3 : ℝ) ^ k ≤
      |F.coefficient w x| * Real.exp (-(3 * t * (F.mass w x : ℝ) / 4)) := by
  have h3 : (3 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 3) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  unfold contactActivity
  rw [abs_mul, abs_of_pos (Real.exp_pos _), h3, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
  linarith

/-- The activity is dominated by the anchored weight for `t ≥ 0`. -/
theorem interface_activity_le (t : ℝ) (ht : 0 ≤ t) (w : Option F.Sector) (x : F.Label w) :
    |contactActivity F t w x| ≤
      |F.coefficient w x| * Real.exp (-(3 * t * (F.mass w x : ℝ) / 4)) := by
  have := interface_activity_mul_pow_le F t w x 0 (by
    have : 0 ≤ t * (F.mass w x : ℝ) / 4 := by positivity
    simpa using this)
  simpa using this

end Scalar

section Anchored

variable {C₀ : ℕ} (U : InterfacePerturbation C₀)

/-- **Anchored label sums.**  For a finite set `D` of plaquettes of a sector `w` and `t ≥ t_0`, the sum over the labels
whose carrier meets `D` of `|b_X| e^{-3 t m_X/4}` is at most `|D| C e^{-c t}` (the anchored contact norm, summed over
the anchors). -/
theorem interfaceAnchoredLabelSum_le (t : ℝ) (ht : U.threshold ≤ t) (w : Option U.family.Sector)
    (D : Finset (U.family.Plaquette w)) :
    ∑' x : U.family.Label w,
        (if ∃ p ∈ D, p ∈ U.family.carrier w x then
          ENNReal.ofReal |U.family.coefficient w x| *
            ENNReal.ofReal (Real.exp (-(3 * t * (U.family.mass w x : ℝ) / 4))) else 0) ≤
      (D.card : ℝ≥0∞) * ENNReal.ofReal (U.normC * Real.exp (-U.normc * t)) := by
  classical
  calc ∑' x : U.family.Label w,
        (if ∃ p ∈ D, p ∈ U.family.carrier w x then
          ENNReal.ofReal |U.family.coefficient w x| *
            ENNReal.ofReal (Real.exp (-(3 * t * (U.family.mass w x : ℝ) / 4))) else 0)
      ≤ ∑' x : U.family.Label w, ∑ p ∈ D,
          (if p ∈ U.family.carrier w x then
            ENNReal.ofReal |U.family.coefficient w x| *
              ENNReal.ofReal (Real.exp (-(3 * t * (U.family.mass w x : ℝ) / 4))) else 0) := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        by_cases hx : ∃ p ∈ D, p ∈ U.family.carrier w x
        · rw [if_pos hx]
          obtain ⟨p, hp, hpx⟩ := hx
          calc _ = (if p ∈ U.family.carrier w x then
                ENNReal.ofReal |U.family.coefficient w x| *
                  ENNReal.ofReal (Real.exp (-(3 * t * (U.family.mass w x : ℝ) / 4))) else 0) := by
                rw [if_pos hpx]
            _ ≤ _ := Finset.single_le_sum (f := fun p => (if p ∈ U.family.carrier w x then
                ENNReal.ofReal |U.family.coefficient w x| *
                  ENNReal.ofReal (Real.exp (-(3 * t * (U.family.mass w x : ℝ) / 4))) else 0))
                (fun _ _ => bot_le) hp
        · rw [if_neg hx]; exact bot_le
    _ = ∑ p ∈ D, ∑' x : U.family.Label w,
          (if p ∈ U.family.carrier w x then
            ENNReal.ofReal |U.family.coefficient w x| *
              ENNReal.ofReal (Real.exp (-(3 * t * (U.family.mass w x : ℝ) / 4))) else 0) :=
        Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
    _ ≤ ∑ _p ∈ D, ENNReal.ofReal (U.normC * Real.exp (-U.normc * t)) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have h := U.contactNormBound t ht w p
        unfold anchoredContactLoad at h
        exact h
    _ = (D.card : ℝ≥0∞) * ENNReal.ofReal (U.normC * Real.exp (-U.normc * t)) := by
        simp

end Anchored

section RefFace

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
  (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

/-- **The reference face of a plaquette of `φ ∩ N_X` carries the label's footprint** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: `mfoot(X)` contains
the triangles of the closure faces): if `p` is a reference contact plaquette in the carrier of `X`, then `p` is the
plaquette of a reference face lying in `interfaceMarkFaces X`. -/
theorem interfaceRefCarrier_face_mem_markFaces (x : InterfaceContactLabelOf U hn M)
    (p : U.family.Plaquette (interfacePhysicalContactWorld U hn M.1))
    (hp : p ∈ interfaceInputReferenceCarrier (φ := interfaceReferenceSurface M) U hn M.1 M.2 x) :
    ∃ q ∈ interfaceMarkFaces U hn M x, interfacePhysicalPlaquetteEquiv U hn M.1 M.2 q.1 = p := by
  classical
  obtain ⟨hpf, hpc⟩ := Finset.mem_inter.mp hp
  have hpf' := hpf
  rw [← Finset.mem_coe, coe_interfacePhysicalContactFaces] at hpf'
  obtain ⟨q, hq, hqp⟩ := hpf'
  refine ⟨q, ?_, hqp⟩
  have hsymm : (interfacePhysicalPlaquetteEquiv U hn M.1 M.2).symm p = q.1 := by
    rw [← hqp]; exact Equiv.symm_apply_apply _ _
  -- the triangles of `q` lie in the mark footprint
  have hmem : ∀ t ∈ interfaceQuotientPlaquetteTriangles (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) q.1,
      t ∈ interfaceMarkFootprint U hn M.1 M.2 (interfaceReferenceSurface M) x := by
    intro t ht
    refine Finset.mem_union_left _ ?_
    unfold interfacePerturbedMarkTriangles
    exact Finset.mem_biUnion.mpr ⟨p, hpc, by rw [hsymm]; exact ht⟩
  unfold interfaceMarkFaces interfaceFootprintFaces
  refine Finset.mem_image.mpr ⟨⟨q, hq⟩, ?_, rfl⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  obtain ⟨t, ht⟩ : (interfaceQuotientPlaquetteTriangles (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) q.1).Nonempty :=
    Finset.card_pos.mp (by rw [interfaceQuotientPlaquetteTriangles_card]; norm_num)
  exact ⟨t, hmem t ht, ht⟩

end RefFace

end

end TiltedIsing.Impl.Interface
