-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedInputMass

import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalComparison
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import Mathlib.Tactic

/-! # Transporting the actual ordered output to the joined norm datum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

/-- A pre-trim mass at the incoming spatial scale controls the joined
mass at the next scale. The jet and degree weights on both sides
are measured at the next scale. -/
theorem wickJoinedNormAt_half_le_reweight_pretrim {p} (K : JetKernel p)
    (κ b s : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) :
    wickJoinedNormAt K κ b (s / 2) ≤
      (wickJoinedReweight K κ s).pretrimNorm κ b s := by
  unfold wickJoinedNormAt JetKernel.pretrimNorm
  apply ENNReal.tsum_le_tsum
  intro n
  simp only [JetKernel.pretrimDegreeNorm, mul_assoc]
  apply mul_le_mul_right
  apply mul_le_mul_right
  apply ENNReal.tsum_le_tsum
  intro a
  rw [RenormalizedCovariantKernel.pinnedNorm_eq_anchorMass _ _ 0]
  unfold RenormalizedCovariantKernel.anchorMass
  apply ENNReal.tsum_le_tsum
  intro x
  simp only [JetKernel.sector, add_zero, ← ofReal_norm]
  rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (by positivity : 0 ≤ s / 2) _) (Real.exp_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_left_comm ‖(wickJoinedReweight K κ s).value _ a x.val‖,
    wickJoinedReweight_norm_mul]
  have hL := wickSpatialLength_sites_scale_le (by positivity : 0 ≤ s / 2) hs x.val
  have hLs : 0 ≤ wickSpatialLength (wickSpatialSites s x.val) :=
    (Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength _)
  have hratio : Real.sqrt ((s / 2) / s) ≤ 1 := Real.sqrt_le_one.mpr
    ((div_le_one hs).2 (by linarith))
  have hm := hL.trans (mul_le_of_le_one_left hLs hratio)
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm hκ)
  calc
    _ ≤ (s / 2) ^ jetWordOrder a *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val)) * ‖K.value (n + 2) a x.val‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (norm_nonneg _)
    _ = _ := by ring

private noncomputable def spatialRatio {n : ℕ} (κ s : ℝ) (x : Fin n → ℤ × ℤ) : ℂ :=
  (Real.exp (κ * wickSpatialLength (wickSpatialSites s x)) / jetPositionWeight κ s x : ℝ)

private theorem spatialRatio_perm {n : ℕ} (κ s : ℝ) (x : Fin n → ℤ × ℤ)
    (π : Equiv.Perm (Fin n)) :
    spatialRatio κ s (x ∘ π) = spatialRatio κ s x := by
  have hw : wickSpatialSites s (x ∘ π) = wickSpatialSites s x := by
    ext y
    simp only [wickSpatialSites, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ => ⟨π i, hi⟩, fun ⟨i, hi⟩ => ⟨π.symm i, by simpa⟩⟩
  simp only [spatialRatio, hw, jetKernelOneStep_weight_perm]

private theorem spatialRatio_weight {n : ℕ} (κ s : ℝ) (x : Fin n → ℤ × ℤ) :
    ‖spatialRatio κ s x‖ * jetPositionWeight κ s x =
      Real.exp (κ * wickSpatialLength (wickSpatialSites s x)) := by
  have h : 0 < jetPositionWeight κ s x := Real.exp_pos _
  rw [spatialRatio, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) h.le),
    div_mul_cancel₀ _ h.ne']

private theorem alternating_mul_spatialRatio {n : ℕ} (κ s : ℝ)
    (F : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ)
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    jetKernelOneStepAlternating (fun l y => spatialRatio κ s y * F l y) a x =
      spatialRatio κ s x * jetKernelOneStepAlternating F a x := by
  unfold jetKernelOneStepAlternating
  simp_rw [spatialRatio_perm]
  rw [show spatialRatio κ s x * ((n.factorial : ℂ)⁻¹ *
      ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) * F (a ∘ π) (x ∘ π)) =
      (n.factorial : ℂ)⁻¹ * (spatialRatio κ s x *
        ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) * F (a ∘ π) (x ∘ π)) by ring]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  ring

/-- The signed ordered output obeys the same unit-Gram coefficient
comparison in the joined weight. Antisymmetrization still costs one
and keeps the original output and sibling factorials. -/
private theorem oneStepMaskedContraction_joinedPretrim_le_unitMass
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} [Nonempty (Fin r)]
    (d : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (hn : 2 ≤ n) (heven : ∀ i, Even (d.words i).length)
    (mask : (i : Fin r) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p) (g : JetKernelOneStepPairingData p)
    (κ b s cΓ : ℝ) (ζ : ℂ)
    (hb : 0 < b) (hs : 0 < s) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0) :
    (wickJoinedReweight (((JetKernel.oneStepMaskedContraction g d hn heven mask K).smul
      ((Nat.factorial r : ℂ)⁻¹)).normalize ζ) κ s).pretrimNorm κ b s ≤
    ∑' u : (Fin n → JetLeg) × {x : Fin n → ℤ × ℤ // x ⟨0, by omega⟩ = 0},
      ENNReal.ofReal ((4 / (r.factorial : ℝ) *
        (1 / Real.sqrt (2 * ‖ζ‖)) ^ n *
          (Real.sqrt cΓ / b) ^ (q + q)) *
        wickJoinedWeight κ s u.2.val *
        (‖jetKernelOneStepNormalizedContraction d (jetKernelOneStepUnitPairing s cΓ g.value)
          (jetKernelOneStepMaskedInput d mask (fun i => ((K i).rescaleJets s).smul
            (((b ^ (d.words i).length * (Real.sqrt s) ^ (d.words i).length : ℝ)) : ℂ)))
          u.1 u.2.val‖ / (n.factorial : ℝ))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let C := JetKernel.oneStepMaskedContraction g d hn heven mask K
  let U := fun l x => jetKernelOneStepNormalizedContraction d g.value (jetKernelOneStepMaskedInput d mask K) l x
  let F := fun l x => ((1 / 2 : ℂ) ^ jetWordOrder l) * (spatialRatio κ s x * U l x)
  let D := wickJoinedReweight ((C.smul ((Nat.factorial r : ℂ)⁻¹)).normalize ζ) κ s
  change D.pretrimNorm κ b s ≤ _
  have hz (k : ℕ) (hk : k ≠ m + 2) (α : Fin k → JetLeg) (x : Fin k → ℤ × ℤ) :
      D.value k α x = 0 := by
    simp only [D, wickJoinedReweight, JetKernel.normalize, JetKernel.smul, C,
      JetKernel.oneStepMaskedContraction, JetKernel.oneStepSector, dite_eq_right hk, mul_zero]
  rw [JetKernel.pretrimNorm_eq_of_singleDegree _ κ b s m hz, JetKernel.pretrimDegreeNorm_eq_orderedMass]
  have hv : (fun l x => (1 / 2 : ℂ) ^ jetWordOrder l * D.value (m + 2) l x) =
      fun l x => (ζ⁻¹ ^ ((m + 2) / 2) * ((Nat.factorial r : ℂ)⁻¹)) *
        jetKernelOneStepAlternating F l x := by
    funext l x
    dsimp only [D, F]
    rw [jetKernelOneStep_alternating_jet_factor, alternating_mul_spatialRatio]
    simp only [wickJoinedReweight, JetKernel.normalize, JetKernel.smul, spatialRatio]
    have hC := JetKernel.oneStepMaskedContraction_value g d hn heven mask K l x
    change C.value _ l x = jetKernelOneStepAlternating U l x at hC
    rw [hC]
    ring
  rw [hv]
  have hF : ∀ l (x : Fin (m + 2) → ℤ × ℤ) t, ‖F l (fun i => x i + t)‖ = ‖F l x‖ := by
    intro l x t
    simp only [F, norm_mul, spatialRatio, wickSpatialLength_sites_translate,
      jetPositionWeight, jetPositionDiameter_translate, U,
      jetKernelOneStepMaskedContraction_norm_translate g d heven mask K]
  have hscalar (J : (Fin (m + 2) → JetLeg) → (Fin (m + 2) → ℤ × ℤ) → ℂ) (c : ℂ) :
      jetKernelOneStepOrderedMass (fun l x => c * J l x) κ s =
        ENNReal.ofReal ‖c‖ * jetKernelOneStepOrderedMass J κ s := by
    unfold jetKernelOneStepOrderedMass
    simp only [norm_mul, mul_assoc, ENNReal.ofReal_mul (norm_nonneg c), ENNReal.tsum_mul_left]
  rw [hscalar]
  apply (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right
    (jetKernelOneStep_alternating_mass_le F hF κ s hs.le) _) _) _).trans
  unfold jetKernelOneStepOrderedMass
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro u
  have hf : ((m + 2).factorial : ENNReal)⁻¹ = ENNReal.ofReal (((m + 2).factorial : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  rw [hf]
  simp only [F, norm_mul, norm_pow, norm_div, norm_one, Complex.norm_ofNat]
  rw [show (1 / 2 : ℝ) ^ jetWordOrder u.1 * (‖spatialRatio κ s u.2.val‖ * ‖U u.1 u.2.val‖) *
      (s ^ jetWordOrder u.1 * jetPositionWeight κ s u.2.val) =
      (s / 2) ^ jetWordOrder u.1 * ‖U u.1 u.2.val‖ *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s u.2.val)) by
    rw [show s / 2 = s * (2 : ℝ)⁻¹ by ring, mul_pow, ← spatialRatio_weight κ s u.2.val]
    ring]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hc := jetKernelOneStep_physical_coefficient_le d heven mask K g.value b s cΓ ζ
    hb hs hcΓ hζ u.1 u.2.val
  have hp := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ Real.exp (κ * wickSpatialLength (wickSpatialSites s u.2.val)) /
      ((m + 2).factorial : ℝ) by positivity)
  simp only [wickJoinedWeight, norm_pow, norm_inv, Complex.norm_natCast, Nat.cast_add, Nat.cast_ofNat, U] at hp ⊢
  convert hp using 1 <;> ring

/-- The joined outgoing mass is controlled by the same unit-Gram
coefficient sum, with the spatial weight measured at the incoming shell. -/
theorem oneStepMaskedContraction_joinedNormAt_le_unitMass
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} [Nonempty (Fin r)]
    (d : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (hn : 2 ≤ n) (heven : ∀ i, Even (d.words i).length)
    (mask : (i : Fin r) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p) (g : JetKernelOneStepPairingData p)
    (κ b s cΓ : ℝ) (ζ : ℂ)
    (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0) :
    wickJoinedNormAt (((JetKernel.oneStepMaskedContraction g d hn heven mask K).smul
      ((Nat.factorial r : ℂ)⁻¹)).normalize ζ) κ b (s / 2) ≤
    ∑' u : (Fin n → JetLeg) × {x : Fin n → ℤ × ℤ // x ⟨0, by omega⟩ = 0},
      ENNReal.ofReal ((4 / (r.factorial : ℝ) *
        (1 / Real.sqrt (2 * ‖ζ‖)) ^ n *
          (Real.sqrt cΓ / b) ^ (q + q)) *
        wickJoinedWeight κ s u.2.val *
        (‖jetKernelOneStepNormalizedContraction d (jetKernelOneStepUnitPairing s cΓ g.value)
          (jetKernelOneStepMaskedInput d mask (fun i => ((K i).rescaleJets s).smul
            (((b ^ (d.words i).length * (Real.sqrt s) ^ (d.words i).length : ℝ)) : ℂ)))
          u.1 u.2.val‖ / (n.factorial : ℝ))) := by
  exact (wickJoinedNormAt_half_le_reweight_pretrim _ κ b s hκ hs).trans
    (oneStepMaskedContraction_joinedPretrim_le_unitMass d hn heven mask K g κ b s cΓ ζ hb hs hcΓ hζ)

/-- The actual normalized color contraction is bounded by the primitive
joined norm datum. Its order of slots, signed coefficient, paired
normalization power and sibling factorial are preserved. -/
theorem JetKernelOneStepColorDatum.normalized_joinedPretrim_le
    {p} {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) {g : JetKernelOneStepPairingData p}
    {κ b s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hb : 0 < b) (hκ : 0 ≤ κ) (ζ : ℂ) (hζ : ζ ≠ 0)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, wickJoinedNormAt (K i) κ b s < ⊤) :
    letI shellNormedGroup := S.normedGroup
    letI shellInnerSpace := S.innerSpace
    let L := JetKernelOneStepColorDatum.joinedUnitData d S hb hκ K hK
      (fun i => (((b ^ (d.family.words i).length * (Real.sqrt s) ^ (d.family.words i).length : ℝ)) : ℂ))
    (wickJoinedReweight (((JetKernel.oneStepColorContraction g (r + 1) d K).smul
      ((Nat.factorial (r + 1) : ℂ)⁻¹)).normalize ζ) κ s).pretrimNorm κ b s ≤
      ENNReal.ofReal (L.norm (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / b)) := by
  letI shellNormedGroup := S.normedGroup
  letI shellInnerSpace := S.innerSpace
  intro L
  have hnorm := L.ofReal_norm (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / b)
    (by positivity) (by positivity) (div_nonneg S.line_pos.le S.gram_pos.le)
  simp_rw [L.field_costs] at hnorm
  have hh := oneStepMaskedContraction_joinedPretrim_le_unitMass
    d.family d.nonconstant (fun i => (d.length i).symm ▸ d.even i) d.mask K g
    κ b s cΓ ζ hb S.scale_pos S.gram_pos hζ
  apply hh.trans_eq
  rw [hnorm]
  apply tsum_congr
  intro u
  congr 1
  dsimp only [L, JetKernelOneStepColorDatum.joinedUnitData, wickJoinedPrimitiveData]
  ring

/-- The actual normalized color contraction is bounded in the joined
outgoing norm by the same primitive datum. -/
theorem JetKernelOneStepColorDatum.normalized_joinedNormAt_le
    {p} {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) {g : JetKernelOneStepPairingData p}
    {κ b s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hb : 0 < b) (hκ : 0 ≤ κ) (ζ : ℂ) (hζ : ζ ≠ 0)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, wickJoinedNormAt (K i) κ b s < ⊤) :
    letI shellNormedGroup := S.normedGroup
    letI shellInnerSpace := S.innerSpace
    let L := JetKernelOneStepColorDatum.joinedUnitData d S hb hκ K hK
      (fun i => (((b ^ (d.family.words i).length * (Real.sqrt s) ^ (d.family.words i).length : ℝ)) : ℂ))
    wickJoinedNormAt (((JetKernel.oneStepColorContraction g (r + 1) d K).smul
      ((Nat.factorial (r + 1) : ℂ)⁻¹)).normalize ζ) κ b (s / 2) ≤
      ENNReal.ofReal (L.norm (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / b)) := by
  exact (wickJoinedNormAt_half_le_reweight_pretrim _ κ b s hκ S.scale_pos).trans
    (JetKernelOneStepColorDatum.normalized_joinedPretrim_le d S hb hκ ζ hζ K hK)

end TiltedIsing.Impl.RG.Packet3
