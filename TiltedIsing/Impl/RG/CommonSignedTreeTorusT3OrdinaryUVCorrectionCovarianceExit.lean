-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionSectionExit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionWeightedPowerLimit
public import Mathlib.Analysis.Matrix.Normed
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedResolvent

/-! # First exits of the internal correction covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Transfer Weak51
open scoped Matrix Matrix.Norms.Operator

private theorem matrixPower_add_firstExits {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (v exit : ℕ → Fin m → ℂ) (h : ∀ n, v (n+1) = M *ᵥ v n + exit n) (n : ℕ) :
    (M ^ n) *ᵥ v 0 + (∑ k : Fin n, (M ^ k.val) *ᵥ exit (n - (k.val + 1))) = v n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h, ← ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ',
      Matrix.mulVec_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_sub_cancel, pow_zero, Matrix.one_mulVec]
    have ht : (∑ k : Fin n, M *ᵥ ((M ^ k.val) *ᵥ exit (n - (k.val + 1)))) =
        ∑ k : Fin n, (M ^ k.succ.val) *ᵥ exit (n + 1 - (k.succ.val + 1)) := by
      apply Finset.sum_congr rfl
      intro k _
      have hk : n + 1 - (k.succ.val + 1) = n - (k.val + 1) := by
        simp only [Fin.val_succ]
        omega
      rw [hk, Matrix.mulVec_mulVec, Fin.val_succ, pow_succ']
    rw [ht, add_assoc, add_comm (exit n)]

/-- At a fixed black start and a fixed white endpoint the order-\(n\)
internal section covariance and its first exits sum to the full plane
order. The omitted step has a summable row under the shell control.
The same entry can be used on a selected Wick line or in the residual
matrix, with the original interpolation coefficient. -/
theorem physicalT3_uvSectionCovariance_add_firstExits_eq_planePower
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) (n : ℕ) (i j : Fin m) :
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let M := physicalT3NeumannInsertion C J true
    let A := physicalT3UVPlaneInsertion P O true
    let loc := physicalT3CorrectionSectionCoord ix
    let g := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)
    let full := physicalT3PlanePowers A (fun y => g.value y (loc j))
    let exit r := physicalT3UVSectionExit P O ix true (full r)
    (∀ r a, Summable (fun y : {y : JetLeg × Pt // y.2 ∉ V} =>
      ‖A (loc a) y.val * full r y.val‖)) ∧
    (C * (-(J.transpose * C)) ^ n) i j +
      (∑ k : Fin n, (((M ^ k.val) *ᵥ exit (n - (k.val + 1))) i)) = full n (loc i) := by
  intro C J M A loc g full exit
  obtain ⟨D, hD, hrow⟩ := physicalT3_uvPlaneInsertion_rowBound P O hC true
  let B := (∑ a : JetLeg, Real.sqrt (Cgram*s) * s ^ a.2.order) *
    (Real.sqrt (Cgram*s) * s ^ (loc j).1.2.order)
  have hB : 0 ≤ B := by unfold B; positivity [hC.scale_pos]
  have htest (y : JetLeg × Pt) : ‖g.value y (loc j)‖ ≤ B := by
    let shellNormedGroup := hC.normedGroup
    let shellInnerSpace := hC.innerSpace
    change ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value y (loc j)‖ ≤ B
    rw [hC.gram]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ (hC.right_bound _) (norm_nonneg _) ?_)
    · exact (hC.left_bound y).trans
        (Finset.single_le_sum (f := fun a : JetLeg => Real.sqrt (Cgram*s) * s ^ a.2.order)
          (fun _ _ => by positivity [hC.scale_pos]) (Finset.mem_univ y.1))
    · positivity [hC.scale_pos]
  have hW (y : JetLeg × Pt) : ∀ᶠ W : Finset (JetLeg × Pt) in Filter.atTop, y ∈ W := by
    filter_upwards [Filter.eventually_ge_atTop ({y} : Finset (JetLeg × Pt))] with W hy
    exact hy (Finset.mem_singleton_self _)
  have hn : ∀ r y, ‖full r y‖ ≤ B * D ^ r := by
    have hbound := (physicalT3_weightedPowers_of_rowMass id hW A
      (fun y => g.value y (loc j)) (fun _ => 1) hD hB (fun _ => zero_le_one)
      (by simpa only [mul_one] using htest)
      (by simpa only [mul_one] using fun x => (hrow x).1)
      (by simpa only [mul_one] using fun x => (hrow x).2)).1
    simpa only [full, mul_one] using hbound
  have hs (r : ℕ) (a : Fin m) : Summable (fun y => ‖A (loc a) y * full r y‖) :=
    (((hrow (loc a)).1).mul_right (B * D ^ r)).of_nonneg_of_le (fun _ => norm_nonneg _) fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hn r y) (norm_nonneg _)
  refine ⟨fun r a => (hs r a).subtype _, ?_⟩
  let W : Finset (JetLeg × Pt) := Finset.univ.product V
  let e : Fin m ≃ W := ix.trans
    { toFun := fun p => ⟨(p.1,p.2.val), Finset.mem_product.mpr ⟨Finset.mem_univ _,p.2.property⟩⟩
      invFun := fun p => (p.val.1,⟨p.val.2,(Finset.mem_product.mp p.property).2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsplit (r : ℕ) : full (r+1) ∘ loc = M *ᵥ (full r ∘ loc) + exit r := by
    funext a
    let f (y : JetLeg × Pt) := A (loc a) y * full r y
    have hmem (y : JetLeg × Pt) : y ∉ W ↔ y.2 ∉ V := by simp [W]
    have he : (∑' y : {y : JetLeg × Pt // y ∉ W}, f y.val) = exit r a :=
      (Equiv.subtypeEquivRight hmem).tsum_eq (fun y => f y.val)
    have hm : (M *ᵥ (full r ∘ loc)) a = ∑ y ∈ W, f y := by
      simp only [Matrix.mulVec, dotProduct, M, C, J, physicalT3_sectionNeumannInsertion_eq_plane]
      calc
        _ = ∑ y : W, f y.val := e.sum_comp (fun y => f y.val)
        _ = ∑ y ∈ W, f y := Finset.sum_coe_sort W f
    change (∑' y, f y) = (M *ᵥ (full r ∘ loc)) a + exit r a
    rw [hm, ← he, (hs r a).of_norm.sum_add_tsum_subtype_compl W]
  have hCcol : full 0 ∘ loc = fun a => C a j := rfl
  have hmul : M ^ n * C = C * (-(J.transpose * C)) ^ n := by
    have hstep : M * C = C * -(J.transpose * C) := by
      simp only [M, physicalT3NeumannInsertion, ite_true, Matrix.neg_mul, Matrix.mul_neg, mul_assoc]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' M, mul_assoc, ih, ← mul_assoc, hstep, mul_assoc, ← pow_succ']
  have hcore := congrFun (matrixPower_add_firstExits M (fun r => full r ∘ loc) exit hsplit n) i
  simp only [Pi.add_apply, Finset.sum_apply, Function.comp_apply] at hcore
  rw [hCcol, show ((M ^ n) *ᵥ (fun a => C a j)) i = (M ^ n * C) i j from rfl, hmul] at hcore
  exact hcore

/-- The coefficient of the tagged plane section covariance at a fixed
pair, plus its first exits, equals the whole-plane power. The derivative
factorial is used once, before the entry is put into a Wick row. -/
theorem physicalT3_uvTaggedSectionCovariance_coeff_add_firstExits_eq_planePower
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) (n : ℕ) (i j : Fin m) :
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let M := physicalT3NeumannInsertion C J true
    let A := physicalT3UVPlaneInsertion P O true
    let loc := physicalT3CorrectionSectionCoord ix
    let g := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)
    let full := physicalT3PlanePowers A (fun y => g.value y (loc j))
    let exit r := physicalT3UVSectionExit P O ix true (full r)
    (n.factorial : ℂ)⁻¹ *
      (iteratedDeriv n (fun z : ℂ => C * (1 + (z • J).transpose * C)⁻¹) 0) i j +
      (∑ k : Fin n, (((M ^ k.val) *ᵥ exit (n - (k.val + 1))) i)) = full n (loc i) := by
  intro C J M A loc g full exit
  have hc := physicalT3_liftedCorrection_iteratedDeriv (q := m) C J 1 1 n
  simp only [Matrix.transpose_one, one_mul, mul_one, physicalT3LiftedCorrectionOrder] at hc
  have hij : (iteratedDeriv n (fun z : ℂ => C * (1 + (z • J).transpose * C)⁻¹) 0) i j =
      (n.factorial : ℂ) * (C * (-(J.transpose * C)) ^ n) i j := by
    rw [hc, Matrix.smul_apply, smul_eq_mul]
  rw [hij, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]
  exact (physicalT3_uvSectionCovariance_add_firstExits_eq_planePower P O hC ix n i j).2

/-- Push the signed order-by-order covariance splitting through the original
black and white site lifts. This is the correction matrix used before
the selected product and residual cofactor expansions. -/
theorem physicalT3_uvLiftedSectionCorrection_coeff_add_firstExits_eq_planePower
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {V : Finset Pt} {m q : ℕ} (ix : Fin m ≃ JetLeg × V)
    (B W : Matrix (Fin q) (Fin m) ℂ) (n : ℕ) :
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let M := physicalT3NeumannInsertion C J true
    let A := physicalT3UVPlaneInsertion P O true
    let loc := physicalT3CorrectionSectionCoord ix
    let g := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)
    let full (j : Fin m) := physicalT3PlanePowers A (fun y => g.value y (loc j))
    let exit (j : Fin m) r := physicalT3UVSectionExit P O ix true (full j r)
    let F : Matrix (Fin m) (Fin m) ℂ := fun i j => full j n (loc i)
    let E : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      ∑ k : Fin n, (((M ^ k.val) *ᵥ exit j (n - (k.val + 1))) i)
    (n.factorial : ℂ)⁻¹ •
      iteratedDeriv n (fun z : ℂ => B * C * (1 + (z • J).transpose * C)⁻¹ * W.transpose) 0 +
      B * E * W.transpose = B * F * W.transpose := by
  intro C J M A loc g full exit F E
  have hmatrix : C * (-(J.transpose * C)) ^ n + E = F := by
    ext i j
    exact (physicalT3_uvSectionCovariance_add_firstExits_eq_planePower P O hC ix n i j).2
  rw [physicalT3_liftedCorrection_iteratedDeriv, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]
  change B * C * (-(J.transpose * C)) ^ n * W.transpose + B * E * W.transpose =
    B * F * W.transpose
  rw [Matrix.mul_assoc B C, ← Matrix.add_mul, ← Matrix.mul_add, hmatrix]

end TiltedIsing.Impl.RG.Packet3
