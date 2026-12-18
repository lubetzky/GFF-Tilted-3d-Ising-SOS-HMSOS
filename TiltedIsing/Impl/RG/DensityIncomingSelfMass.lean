-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityPositiveLagRemainder
import all TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfSeries

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

set_option backward.isDefEq.respectTransparency false in
/-- The bilinear slice of the normalized unary series has full spatial
and jet mass at the incoming scale. The degree-two restriction keeps
the same counted reserve while reserving the dyadic gap for the trim. -/
theorem sourceRGRawNormalizedSelf_incomingBilinearMass_of_discMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    (ζ : ℂ) (hReserve : Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5)
    (U : SourceRGRawKernel)
    (hU : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) :
    Summable (fun u : (Fin 2 → JetLeg) × (Fin 2 → ℤ × ℤ) =>
      jetPositionWeight κ s (Fin.cons 0 u.2) * s ^ jetWordOrder u.1 *
        ‖sourceRGRawNormalizedSelf g ζ U 2 u.1 u.2‖) := by
  classical
  obtain ⟨hF, hP, _⟩ := sourceRGChildMassTerm_marked_of_discWeight hρ G.scale_pos U hU
  let I := JetKernelOneStepCanonicalSelfIndex
  let X := (Fin 2 → JetLeg) × (Fin 2 → ℤ × ℤ)
  let F (f : ℕ) := sourceRGChildMassTerm True (0 : Fin (f + 2)) κ s 0 U
  let P (f : ℕ) := ((ρ * Real.sqrt s) ^ (f + 2) / ((f + 2).factorial : ℝ)) * ∑' y, F f y
  let N (z : I) := ∑' y, if jetKernelOneStepWordColorMask (z.2.2.2.val 0) (fun t => (y t).1)
    then F z.1 y else 0
  have hN (z : I) : 0 ≤ N z := by
    apply tsum_nonneg
    intro y
    unfold F sourceRGChildMassTerm jetPositionWeight
    split_ifs <;> positivity
  have hP' : Summable fun f => s * P f := by
    refine ((hP.comp_injective (show Function.Injective (fun f : ℕ => f + 2) from
      fun _ _ h => Nat.add_right_cancel h)).mul_left s).congr ?_
    intro f
    dsimp only [Function.comp_apply]
    rw [ite_eq_left (by omega : 2 ≤ f + 2), Nat.add_sub_cancel]
  have hZero (f : ℕ) : (⟨0, by omega⟩ : Fin (f + 2)) = 0 := Fin.ext (by simp)
  let w (u : X) := jetPositionWeight κ s (Fin.cons 0 u.2) * s ^ jetWordOrder u.1
  let C (z : I) := sourceRGRawNormalize ζ (sourceRGRawColorContraction g 1 z.datum (fun _ => U))
  let T (z : I) (u : X) := w u * ‖C z 2 u.1 u.2‖
  let H (z : I) := ∑' u, T z u
  let a := Real.sqrt (‖ζ⁻¹‖ / 2)
  let τ := Real.sqrt cΓ / ρ
  have hw (u : X) : 0 < w u := by dsimp [w, jetPositionWeight]; positivity [G.scale_pos]
  have hT (z : I) (u : X) : 0 ≤ T z u := mul_nonneg (hw u).le (norm_nonneg _)
  have hPoint (z : I) : Summable (T z) ∧
      H z ≤ (4 / ρ ^ 2) * (a ^ (z.1 - z.2.1.val) * τ ^ (z.2.1.val + 2)) *
        (s * ((ρ * Real.sqrt s) ^ (z.1 + 2) / ((z.1 + 2).factorial : ℝ)) * N z) := by
    by_cases htwo : z.datum.external = 2
    · rcases z with ⟨f, c, S, b⟩
      let z : I := ⟨f, c, S, b⟩
      have hall (i : Fin 1) :
          Summable (sourceRGChildMassTerm (i = 0) (0 : Fin (f + 2)) κ s 0 U) := by
        rw [Fin.eq_zero i]
        simpa only [eq_self] using hF f
      have hi := (sourceRGCenteredColorInputs_of_completeDegreeMass
        (fun _ : Fin 1 => f) (fun _ => f - c.val) S 0 (fun _ => ⟨0, by omega⟩)
        κ s 0 (fun _ => U) (fun i hi => (hi (Fin.eq_zero i)).elim) hall).1 b
      obtain ⟨hMarked, hMass⟩ := hi.markedMass
      simp only [zero_mul, add_zero] at hMarked hMass
      let K := sourceRGRawColorContraction g 1 z.datum (fun _ => U)
      let V (n : ℕ) (u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ)) :=
        sourceAnchoredAreaWeight κ s 0 u.2 *
          (s ^ jetWordOrder u.1 * ‖K n u.1 u.2‖) / (n.factorial : ℝ)
      have hRow (n : ℕ) (he : z.datum.external = n) :
          Summable (V n) ∧ (∑' u, V n u) ≤
            (cΓ * s) ^ z.datum.pairs * N z / ((z.1 + 2).factorial : ℝ) := by
        subst n
        exact z.anchoredJetMass_le_of_markedMass G U (hN z) hMarked hMass
      obtain ⟨hV, hVB⟩ := hRow 2 htwo
      let A := 2 * s ^ 2 * ‖ζ⁻¹‖
      have hA : 0 ≤ A := by dsimp [A]; positivity
      have hEq (u : X) : T z u = A * V 2 u := by
        simp only [T, C, K, A, w, V, sourceAnchoredAreaWeight, sourceRGRawNormalize,
          norm_mul, norm_pow, show 2 / 2 = (1 : ℕ) by decide, pow_one,
          show (2 : ℕ).factorial = 2 by decide, Nat.cast_ofNat]
        field_simp [G.scale_pos.ne'] <;> ring
      have hSum : Summable (T z) := (hV.mul_left A).congr (fun u => (hEq u).symm)
      refine ⟨hSum, ?_⟩
      have hDegree := z.datum.total_degree
      have hn := z.datum.external_eq
      simp only [Fin.sum_univ_one] at hDegree hn
      change z.1 + 2 = _ at hDegree
      change z.datum.external = z.1 - z.2.1.val at hn
      have he : z.2.1.val ≤ z.1 := by
        have := Finset.mem_range.mp z.2.1.property
        omega
      have hLegs := sourceRGSelf_legFactor G.scale_pos hρ G.gram_pos.le a hn hDegree he
      rw [htwo] at hLegs
      have hFactor : (4 / ρ ^ 2) * s * (a * (ρ * Real.sqrt s)) ^ 2 = A := by
        rw [mul_pow, mul_pow, show a ^ 2 = ‖ζ⁻¹‖ / 2 from Real.sq_sqrt (by positivity),
          Real.sq_sqrt G.scale_pos.le]
        dsimp only [A]
        field_simp
        ring
      change (∑' u, T z u) ≤ (4 / ρ ^ 2) * (a ^ (z.1 - z.2.1.val) * τ ^ (z.2.1.val + 2)) *
        (s * ((ρ * Real.sqrt s) ^ (z.1 + 2) / ((z.1 + 2).factorial : ℝ)) * N z)
      simp_rw [hEq, tsum_mul_left]
      refine (mul_le_mul_of_nonneg_left hVB hA).trans_eq ?_
      rw [← hFactor]
      calc
        _ = (4 / ρ ^ 2) * s *
            (((a * (ρ * Real.sqrt s)) ^ 2 * (cΓ * s) ^ z.datum.pairs) * N z /
              ((z.1 + 2).factorial : ℝ)) := by ring
        _ = _ := by rw [hLegs]; dsimp only [τ]; ring
    · have hz (u : X) : T z u = 0 := by
        have he : sourceRGRawColorContraction g 1 z.datum (fun _ => U) 2 u.1 u.2 = 0 :=
          dite_eq_right (Ne.symm htwo)
        simp only [T, C, sourceRGRawNormalize, he, mul_zero, norm_zero]
      refine ⟨?_, ?_⟩
      · change Summable (T z)
        rw [show T z = 0 from funext hz]
        exact summable_zero
      simp only [H, hz, tsum_zero]
      positivity [G.scale_pos.le, hN z]
  have hSum := (sourceRGSelf_sum_of_degreeMass G.scale_pos hρ.le (Real.sqrt_nonneg _)
    (div_nonneg (Real.sqrt_nonneg _) hρ.le) (by positivity : 0 ≤ 4 / ρ ^ 2)
    hReserve U H (fun z => tsum_nonneg (hT z)) hF
    (by simpa only [P, F, mul_assoc, hZero] using hP') (fun z => (hPoint z).2)).1
  have hJoint : Summable (fun q : I × X => T q.1 q.2) :=
    (summable_prod_of_nonneg (fun q => hT q.1 q.2)).mpr ⟨fun z => (hPoint z).1, hSum⟩
  refine hJoint.prod_symm.prod.of_nonneg_of_le (fun u => mul_nonneg (hw u).le (norm_nonneg _)) ?_
  intro u
  change w u * ‖sourceRGRawNormalizedSelf g ζ U 2 u.1 u.2‖ ≤ ∑' z, T z u
  have he : sourceRGRawNormalizedSelf g ζ U 2 u.1 u.2 = ∑' z, C z 2 u.1 u.2 := by
    simp only [sourceRGRawNormalizedSelf, sourceRGRawNormalize, C, tsum_mul_left]
    rfl
  rw [he, tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ (hw u).le
  have hm := (summable_mul_left_iff (hw u).ne').mp (hJoint.prod_symm.prod_factor u)
  exact norm_tsum_le_tsum_norm hm

end TiltedIsing.Impl.RG
