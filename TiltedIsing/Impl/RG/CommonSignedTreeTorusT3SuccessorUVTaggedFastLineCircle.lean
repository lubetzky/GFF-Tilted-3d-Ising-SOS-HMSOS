-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedNativeLineMass
import Mathlib.Tactic

/-! # Uniformity of the weighted line mass of the tagged covariance on the compensator disc

The weighted mass of the Fourier inverse of the tagged native fast symbol is bounded on the whole
closed disc `‖z‖ ≤ 3/2` by one constant (`uvTaggedNativeLine_weightedMass_le_of_control`). That
theorem uses a shell control of the section diagonal at half the scale of the source setup. A shell
control at the scale of the source setup gives one at half the scale with constants multiplied by a
power of `4` that depends only on the finite set of jets, so the uniform bound holds with the
control that the family supplies at its own scale. -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge Transfer Weak51

/-- The largest order of a jet leg. -/
noncomputable def jetMaxOrder : ℕ := Finset.univ.sup fun l : JetLeg => l.2.order

theorem jetMaxOrder_spec (l : JetLeg) : l.2.order ≤ jetMaxOrder :=
  Finset.le_sup (f := fun l : JetLeg => l.2.order) (Finset.mem_univ l)

/-- A shell control at scale `s` gives one at scale `s / 2`, with the same exponent: the line weights
decrease, and every power of `s` is at most `2^m` times the same power of `s / 2`, where `m` bounds
the orders of the jets. -/
theorem jetKernelTreeShellControl_nonempty_halfScale
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (C : JetKernelTreeShellControl g κ s c₁ cΓ) :
    Nonempty (JetKernelTreeShellControl g κ (s / 2) (c₁ * 4 ^ jetMaxOrder)
      (2 * 4 ^ jetMaxOrder * cΓ)) := by
  letI := C.normedGroup
  letI := C.innerSpace
  have hs := C.scale_pos
  have hc₁ := C.line_pos
  have hcΓ := C.gram_pos
  have hw (x : ℤ × ℤ) :
      jetKernelOneStepLineWeight κ (s / 2) x ≤ jetKernelOneStepLineWeight κ s x := by
    unfold jetKernelOneStepLineWeight
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) C.kappa_nonneg)
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hpow (k : ℕ) (hk : k ≤ 2 * jetMaxOrder) :
      s ^ k ≤ 4 ^ jetMaxOrder * (s / 2) ^ k := by
    have h2 : (2 : ℝ) ^ k ≤ 4 ^ jetMaxOrder := by
      calc (2 : ℝ) ^ k ≤ 2 ^ (2 * jetMaxOrder) := pow_le_pow_right₀ (by norm_num) hk
        _ = 4 ^ jetMaxOrder := by rw [pow_mul]; norm_num
    calc s ^ k = 2 ^ k * (s / 2) ^ k := by rw [← mul_pow]; congr 1; ring
      _ ≤ 4 ^ jetMaxOrder * (s / 2) ^ k := mul_le_mul_of_nonneg_right h2 (by positivity)
  have hleft (v : C.gramSpace) (o : ℕ) (ho : o ≤ jetMaxOrder)
      (hv : ‖v‖ ≤ Real.sqrt (cΓ * s) * s ^ o) :
      ‖v‖ ≤ Real.sqrt (2 * 4 ^ jetMaxOrder * cΓ * (s / 2)) * (s / 2) ^ o := by
    have h4 : (4 : ℝ) ^ jetMaxOrder = (2 ^ jetMaxOrder) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h1 : Real.sqrt (2 * 4 ^ jetMaxOrder * cΓ * (s / 2)) =
        2 ^ jetMaxOrder * Real.sqrt (cΓ * s) := by
      rw [show 2 * (4 : ℝ) ^ jetMaxOrder * cΓ * (s / 2) = (2 ^ jetMaxOrder) ^ 2 * (cΓ * s) by
        rw [h4]; ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have h2 : s ^ o ≤ 2 ^ jetMaxOrder * (s / 2) ^ o := by
      calc s ^ o = 2 ^ o * (s / 2) ^ o := by rw [← mul_pow]; congr 1; ring
        _ ≤ 2 ^ jetMaxOrder * (s / 2) ^ o :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ho) (by positivity)
    rw [h1]
    calc ‖v‖ ≤ Real.sqrt (cΓ * s) * s ^ o := hv
      _ ≤ Real.sqrt (cΓ * s) * (2 ^ jetMaxOrder * (s / 2) ^ o) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = 2 ^ jetMaxOrder * Real.sqrt (cΓ * s) * (s / 2) ^ o := by ring
  refine ⟨{ gramSpace := C.gramSpace
            normedGroup := C.normedGroup
            innerSpace := C.innerSpace
            left := C.left
            right := C.right
            kappa_nonneg := C.kappa_nonneg
            scale_pos := by positivity
            line_pos := by positivity
            gram_pos := by positivity
            gram := C.gram
            left_bound := fun l => hleft _ _ (jetMaxOrder_spec l.1) (C.left_bound l)
            right_bound := fun l => hleft _ _ (jetMaxOrder_spec l.1) (C.right_bound l)
            line_summable := fun l m => ?_
            line_bound := fun l m => ?_ }⟩
  · refine Summable.of_nonneg_of_le (fun x => ?_) (fun x => ?_) (C.line_summable l m)
    · exact mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    · exact mul_le_mul_of_nonneg_left (hw x) (norm_nonneg _)
  · have hle : (∑' x, ‖g.value (l,x) (m,0)‖ * jetKernelOneStepLineWeight κ (s / 2) x) ≤
        ∑' x, ‖g.value (l,x) (m,0)‖ * jetKernelOneStepLineWeight κ s x := by
      refine Summable.tsum_le_tsum (fun x => ?_) ?_ (C.line_summable l m)
      · exact mul_le_mul_of_nonneg_left (hw x) (norm_nonneg _)
      · refine Summable.of_nonneg_of_le (fun x => ?_) (fun x => ?_) (C.line_summable l m)
        · exact mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
        · exact mul_le_mul_of_nonneg_left (hw x) (norm_nonneg _)
    refine hle.trans ((C.line_bound l m).trans ?_)
    have hk : l.2.order + m.2.order ≤ 2 * jetMaxOrder := by
      have := jetMaxOrder_spec l
      have := jetMaxOrder_spec m
      omega
    have hp := hpow _ hk
    have hs2 : 0 < s / 2 := by positivity
    calc c₁ * s ^ (l.2.order + m.2.order) / s
        ≤ c₁ * (4 ^ jetMaxOrder * (s / 2) ^ (l.2.order + m.2.order)) / s :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc₁.le) hs.le
      _ ≤ c₁ * (4 ^ jetMaxOrder * (s / 2) ^ (l.2.order + m.2.order)) / (s / 2) :=
          div_le_div_of_nonneg_left (by positivity) hs2 (by linarith)
      _ = c₁ * 4 ^ jetMaxOrder * (s / 2) ^ (l.2.order + m.2.order) / (s / 2) := by ring

/-- The weighted norm on the torus quotient is monotone in the exponent of the weight. -/
theorem firstStepTorusWeightedNorm_mono_weight
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {a a' : ℝ} (h : a' ≤ a)
    (f : (ℤ × ℤ) ⧸ Γ → ℂ) :
    firstStepTorusWeightedNorm Γ a' f ≤ firstStepTorusWeightedNorm Γ a f := by
  unfold firstStepTorusWeightedNorm
  refine Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))

end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51

/-- The weighted mass of the Fourier inverse of the tagged native fast symbol is bounded on the
whole closed disc `‖z‖ ≤ 3/2` by one constant that does not depend on `z`, from a shell control of
the section diagonal at the scale `s₀'` of the source setup. The weight exponent may be any `a₁` up
to `(κ / √√2) √(s₀' / 2)`. -/
theorem uvTaggedNativeFastSample_lineMass_uniform_on_disc
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    {κ s₀' Ci Cg : ℝ}
    (C : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ s₀' Ci Cg)
    (hscale : (sourceFastSetup S.family S.member).s0.val = s₀')
    (hpar : ‖(sourceFastSetup S.family S.member).y‖ ≤ (sourceFastSetup S.family S.member).s0.val)
    (hsmall : 4 * (Ci * 4 ^ jetMaxOrder) * (sourceFastSetup S.family S.member).s0.val ≤ 1 / 2)
    {a₁ : ℝ} (ha₁ : a₁ ≤ (κ / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s₀' / 2))
    (hb : Summable (fun x => firstIntegrationSpatialWeight
      ((κ / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s₀' / 2)) x *
      ‖dressedSourceFastSpatialMatrixElement S.family S.member x‖)) :
    let Γ := torusFirstStepModePeriodLattice T
    let Q := HexCoord ⧸ Γ
    let N : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    ∀ z : ℂ, ‖z‖ ≤ 3 / 2 →
      firstStepTorusWeightedNorm Γ a₁ (fun x : Q =>
        N⁻¹ * ∑ χ : AddChar Q ℂ, uvTaggedNativeFastSample G S O z χ * χ (-x)) ≤
        firstStepPlanarWeightedNorm ((κ / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s₀' / 2))
          (dressedSourceFastSpatialMatrixElement S.family S.member) +
          8 * ((Ci * 4 ^ jetMaxOrder) / (s₀' / 2)) := by
  intro Γ Q N z hz
  obtain ⟨C'⟩ := jetKernelTreeShellControl_nonempty_halfScale C
  have h := uvTaggedNativeLine_weightedMass_le_of_control G S O hO hM C'
    (by rw [hscale]; ring) hpar hsmall z hz hb
  exact (firstStepTorusWeightedNorm_mono_weight Γ ha₁ _).trans h

/-- The smallness `4 (Ci 4^m) s₀ ≤ 1/2` needed for the half-scale control holds for every small
enough scale of the source setup. -/
theorem uvPrincipal_lineSmallness_of_scale (Ci : ℝ) (hCi : 0 ≤ Ci) :
    ∃ sStar : ℝ, 0 < sStar ∧ ∀ s₀ : ℝ, 0 ≤ s₀ → s₀ ≤ sStar →
      4 * (Ci * 4 ^ jetMaxOrder) * s₀ ≤ 1 / 2 := by
  have h : 0 < 8 * (Ci * 4 ^ jetMaxOrder) + 1 := by positivity
  refine ⟨1 / (8 * (Ci * 4 ^ jetMaxOrder) + 1), by positivity, fun s₀ hs hss => ?_⟩
  have h1 : s₀ * (8 * (Ci * 4 ^ jetMaxOrder) + 1) ≤ 1 := by rwa [le_div_iff₀ h] at hss
  have h2 : 0 ≤ Ci * 4 ^ jetMaxOrder * s₀ := by positivity
  nlinarith

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

