-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionSiteLimit
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
import TiltedIsing.Impl.RG.FirstIntegrationFastMajorant
import Mathlib.Tactic

/-! # Rescaled shell line budgets on the original principal section -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51

private theorem principalSpatialWeight_le_shellWeight (z : Pt)
    {a κ s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (h : 2*a ≤ κ*Real.sqrt s) :
    firstIntegrationSpatialWeight a z ≤ jetKernelOneStepLineWeight κ s z := by
  have hz : firstIntegrationLatticeLength z ≤ 2 * ‖rgIntegerDisplacement z‖ :=
    (momentumNorm_le_sqrt_two_mul_productNorm (rgIntegerDisplacement z)).trans
      (mul_le_mul_of_nonneg_right (by norm_num : Real.sqrt 2 ≤ 2) (norm_nonneg _))
  have hr : Real.sqrt (firstIntegrationLatticeLength z) ≤ 2 * Real.sqrt ‖rgIntegerDisplacement z‖ := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (norm_nonneg (rgIntegerDisplacement z)),
      norm_nonneg (rgIntegerDisplacement z)]
  change Real.exp (a * Real.sqrt (firstIntegrationLatticeLength z)) ≤
    Real.exp (κ * Real.sqrt (s * ‖rgIntegerDisplacement z‖))
  rw [Real.exp_le_exp, Real.sqrt_mul hs]
  calc
    _ ≤ a * (2 * Real.sqrt ‖rgIntegerDisplacement z‖) := mul_le_mul_of_nonneg_left hr ha
    _ = (2*a) * Real.sqrt ‖rgIntegerDisplacement z‖ := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans_eq (mul_assoc _ _ _)

private theorem principalSection_displacementMass_le
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {a κ s Ci Cg : ℝ}
    (H : JetKernelTreeShellControl g κ s Ci Cg) (ha : 0 ≤ a) (h : 2*a ≤ κ*Real.sqrt s)
    (l r : JetLeg) {ι : Type*} [Fintype ι] (d : ι → Pt) (hd : Function.Injective d) :
    (∑ j, firstIntegrationSpatialWeight a (d j) *
      ‖jetKernelOneStepJetPairing s g.value (l,d j) (r,0)‖) ≤ Ci / s := by
  let power := s ^ (l.2.order + r.2.order)
  have hp : 0 < power := pow_pos H.scale_pos _
  let mass (x : Pt) := ‖g.value (l,x) (r,0)‖ * jetKernelOneStepLineWeight κ s x
  have hm (x : Pt) : 0 ≤ mass x := mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hs : Summable mass := H.line_summable l r
  have hnorm (x : Pt) :
      ‖jetKernelOneStepJetPairing s g.value (l,x) (r,0)‖ = power⁻¹ * ‖g.value (l,x) (r,0)‖ := by
    simp only [jetKernelOneStepJetPairing, norm_mul, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg H.scale_pos.le, power, pow_add, mul_inv_rev]
    ac_rfl
  calc
    _ ≤ ∑ j, power⁻¹ * mass (d j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [hnorm]
      calc
        _ ≤ jetKernelOneStepLineWeight κ s (d j) * (power⁻¹ * ‖g.value (l,d j) (r,0)‖) :=
          mul_le_mul_of_nonneg_right
            (principalSpatialWeight_le_shellWeight (d j) ha H.scale_pos.le h)
            (mul_nonneg (inv_nonneg.mpr hp.le) (norm_nonneg _))
        _ = _ := by dsimp only [mass]; ac_rfl
    _ ≤ power⁻¹ * (∑' x, mass x) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp.le)
      simpa only [tsum_fintype, Function.comp_apply] using tsum_comp_le_tsum_of_inj hs hm hd
    _ ≤ power⁻¹ * (Ci * power / s) :=
      mul_le_mul_of_nonneg_left (H.line_bound l r) (inv_nonneg.mpr hp.le)
    _ = _ := by field_simp [hp.ne']

/-- The actual zeroth-shell section covariance, after stripping the two
jet powers from each entry, has a uniform weighted row and column bound.
Both orientations use one translate of the same infinite-volume shell
line, restricted to the original section. -/
theorem uvPrincipalSectionShell_mass_le_of_control
    (O : AdaptedInfraredCutoffData) {a κ s Ci Cg : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)) κ s Ci Cg)
    (ha : 0 ≤ a) (h : 2*a ≤ κ*Real.sqrt s)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) :
    let g := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)
    let z i := (ix i).2.val
    let C : Matrix (Fin m) (Fin m) ℂ :=
      fun i j => jetKernelOneStepJetPairing s g.value ((ix i).1, z i) ((ix j).1, z j)
    (∀ i, (∑ j, firstIntegrationSpatialWeight a (z i-z j) * ‖C i j‖) ≤
      Fintype.card JetLeg * (Ci / s)) ∧
    (∀ j, (∑ i, firstIntegrationSpatialWeight a (z i-z j) * ‖C i j‖) ≤
      Fintype.card JetLeg * (Ci / s)) := by
  intro g z C
  have ht (l r : JetLeg) (x y : Pt) :
      jetKernelOneStepJetPairing s g.value (l,x) (r,y) =
        jetKernelOneStepJetPairing s g.value (l,x-y) (r,0) := by
    have he : g.value (l,x) (r,y) = g.value (l,x-y) (r,0) := by
      simpa only [sub_add_cancel, zero_add] using g.translate y (l,x-y) (r,0)
    simp only [jetKernelOneStepJetPairing, he]
  constructor
  · intro i
    rw [← ix.symm.sum_comp, Fintype.sum_prod_type]
    simp only [C, z, Equiv.apply_symm_apply]
    calc
      _ = ∑ r : JetLeg, ∑ y : V, firstIntegrationSpatialWeight a (z i-y.val) *
          ‖jetKernelOneStepJetPairing s g.value ((ix i).1,z i-y.val) (r,0)‖ := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun y _ => ?_
        rw [ht]
      _ ≤ _ := by
        simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
          (Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) =>
            principalSection_displacementMass_le H ha h (ix i).1 r
              (fun y : V => z i - y.val) (fun _ _ he => Subtype.ext (sub_right_inj.mp he)))
  · intro j
    rw [← ix.symm.sum_comp, Fintype.sum_prod_type]
    simp only [C, z, Equiv.apply_symm_apply]
    calc
      _ = ∑ l : JetLeg, ∑ x : V, firstIntegrationSpatialWeight a (x.val-z j) *
          ‖jetKernelOneStepJetPairing s g.value (l,x.val-z j) ((ix j).1,0)‖ := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => ?_
        rw [ht]
      _ ≤ _ := by
        simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
          (Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) =>
            principalSection_displacementMass_le H ha h l (ix j).1
              (fun x : V => x.val - z j) (fun _ _ he => Subtype.ext (sub_left_inj.mp he)))

/-- Jet normalization cancels through the two external waves, the
section covariance and every insertion in the principal coefficient.
For the physical section take (d_i=s^{|j_i|}) at the original jet
label. The local matrix here is already transposed, as in the covariance
readback. -/
theorem uvPrincipalSectionPower_eq_rescaled
    {I K : Type*} {m : ℕ} (d : Fin m → ℂ) (hd : ∀ i, d i ≠ 0)
    (B : Matrix I (Fin m) ℂ) (C J : Matrix (Fin m) (Fin m) ℂ) (W : Matrix (Fin m) K ℂ)
    (n : ℕ) :
    let D := Matrix.diagonal d
    let D' := Matrix.diagonal (fun i => (d i)⁻¹)
    let C' := D' * C * D'
    let J' := D * J * D
    B * (C * (-(J * C))^n) * W = (B * D) * (C' * (-(J' * C'))^n) * (D * W) := by
  intro D D' C' J'
  have hDD : D * D' = 1 := by
    simp only [D, D', Matrix.diagonal_mul_diagonal, mul_inv_cancel₀ (hd _), Matrix.diagonal_one]
  have hDD' : D' * D = 1 := by
    simp only [D, D', Matrix.diagonal_mul_diagonal, inv_mul_cancel₀ (hd _), Matrix.diagonal_one]
  let N := -(J * C)
  have hN : -(J' * C') = D * N * D' := by
    calc
      _ = -(D * (J * ((D * D') * (C * D')))) := by simp only [J', C', Matrix.mul_assoc]
      _ = _ := by rw [hDD, Matrix.one_mul]; simp only [N, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
  have hpow : ∀ n : ℕ, (D * N * D')^n = D * N^n * D' := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, mul_one, hDD]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      calc
        _ = D * (N^n * ((D' * D) * (N * D'))) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hDD', Matrix.one_mul]; simp only [Matrix.mul_assoc]
  rw [hN, hpow]
  symm
  calc
    _ = B * ((D * D') * (C * ((D' * D) * (N^n * ((D' * D) * W))))) := by
      simp only [C', Matrix.mul_assoc]
    _ = _ := by
      rw [hDD, hDD', Matrix.one_mul, Matrix.one_mul, Matrix.one_mul]
      simp only [N, Matrix.mul_assoc]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
