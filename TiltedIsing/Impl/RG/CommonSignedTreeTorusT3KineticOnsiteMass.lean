-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3KineticPlaneComparison
import Mathlib.Tactic

/-! # Signed regrouping and pinned mass of the native kinetic insertion -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann PhysicalT3Successor

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

private theorem chargeOrthogonality {T : RGTorusShape} (u v : AddChar Q[T] ℂ) :
    (∑ x : Q[T], u x * (v x)⁻¹) =
      if u = v then (Fintype.card Q[T] : ℂ) else 0 := by
  have h : u / v = 0 ↔ u = v := div_eq_one
  calc
    _ = ∑ x : Q[T], (u / v) x :=
      Finset.sum_congr rfl fun x _ => by rw [AddChar.div_apply, AddChar.map_neg_eq_inv]
    _ = _ := by rw [AddChar.sum_eq_ite, if_congr h rfl rfl]

/-- Sum the local bilinear over its original common site. With one
white derivative the result is the exact diagonal Fourier word,
including the single derivative multiplier and the black volume factor. -/
theorem physicalT3_onsiteKineticPair_sum {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (f b : Fin 2) :
    let pairAt (x : Q[T]) :=
      ExteriorAlgebra.ι ℂ (physicalT3SiteGenerator G A ((jetBlackLabel f, JetMultiIndex.zero), x)) *
      ExteriorAlgebra.ι ℂ (physicalT3SiteGenerator G A ((jetWhiteLabel f, JetMultiIndex.unit b), x))
    (∑ x, pairAt x) = ∑ χ : AddChar Q[T] ℂ,
      let i := G.grid.symm (f, χ)
      jetLegMultiplier (jetWhiteLabel f) (JetMultiIndex.unit b) (momentum G A i) • pair i i := by
  intro pairAt
  let I := AddChar Q[T] ℂ
  let index (χ : I) := G.grid.symm (f, χ)
  let m (χ : I) := jetLegMultiplier (jetWhiteLabel f) (JetMultiIndex.unit b) (momentum G A (index χ))
  let N : ℂ := Fintype.card Q[T]
  have hn : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hbf : infraredLabelFlavor (jetBlackLabel f) = f := by
    apply Fin.ext
    simp [infraredLabelFlavor, jetBlackLabel]
  have hwf : infraredLabelFlavor (jetWhiteLabel f) = f := by
    apply Fin.ext
    simp [infraredLabelFlavor, jetWhiteLabel]
    omega
  have hw : ¬ (jetWhiteLabel f).val % 2 = 0 := by simp [jetWhiteLabel]
  have hb : (jetBlackLabel f).val % 2 = 0 := by simp [jetBlackLabel]
  have hblack (x : Q[T]) :
      physicalT3SiteGenerator G A ((jetBlackLabel f, JetMultiIndex.zero), x) =
        ∑ χ : I, (N⁻¹ * χ x) • blackVector (index χ) := by
    simp [physicalT3SiteGenerator, finiteVolumeBBFSiteField, finiteVolumeBBFGridField,
      finiteVolumeBBFCharge, hbf, hb, index, N, smul_smul, mul_comm]
    rfl
  have hwhite (x : Q[T]) :
      physicalT3SiteGenerator G A ((jetWhiteLabel f, JetMultiIndex.unit b), x) =
        ∑ χ : I, (m χ * (χ x)⁻¹) • whiteVector (index χ) := by
    simp [physicalT3SiteGenerator, finiteVolumeBBFSiteField, finiteVolumeBBFGridField,
      finiteVolumeBBFCharge, hwf, hw, AddChar.inv_apply, AddChar.map_neg_eq_inv, m, index, momentum]
    rfl
  let d (u v : I) (x : Q[T]) : ℂ := (N⁻¹ * u x) * (m v * (v x)⁻¹)
  have hrow (x : Q[T]) : pairAt x = ∑ u : I, ∑ v : I, d u v x • pair (index u) (index v) := by
    simp only [pairAt, hblack, hwhite, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul, d, pair, psiB, psiW]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    rw [mul_comm (m v * (v x)⁻¹)]
    rfl
  have hsum (u v : I) : (∑ x : Q[T], d u v x) = if u = v then m v else 0 := by
    have hd (x : Q[T]) : d u v x = (N⁻¹ * m v) * (u x * (v x)⁻¹) := by dsimp [d]; ring
    simp_rw [hd]
    rw [← Finset.mul_sum, chargeOrthogonality]
    by_cases h : u = v
    · simp only [h, ite_true]
      rw [show (Fintype.card Q[T] : ℂ) = N from rfl, mul_right_comm,
        inv_mul_cancel₀ hn, one_mul]
    · simp [h]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hsum, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rfl

/-- The two axis coefficients of the native kinetic insertion after
field conversion, in the original white-derivative convention. -/
@[expose] noncomputable def physicalT3KineticOnsiteCoefficient
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (k : ℕ) (f b : Fin 2) : ℂ :=
  let z := KernelChart.z (PhysicalT2BulkHistory.state A V k).1
  show ℂ from -(1 + z)⁻¹ * z * (Complex.I * A.shell.differential f (if b = 0 then (1, 0) else (0, 1)))

/-- After summing the native Fourier rows with their original signs,
the prepared kinetic insertion is supported on coincident original
sites, with exactly the two first-order jet choices per flavour. -/
theorem physicalT3_preparedKinetic_eq_onsiteSum {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (k : ℕ) :
    (∑ j, preparedKineticDiagonal G A V k j • pair j j) =
      ∑ f : Fin 2, ∑ b : Fin 2, physicalT3KineticOnsiteCoefficient A V k f b •
        ∑ x : Q[T],
          ExteriorAlgebra.ι ℂ (physicalT3SiteGenerator G A ((jetBlackLabel f, JetMultiIndex.zero), x)) *
          ExteriorAlgebra.ι ℂ (physicalT3SiteGenerator G A ((jetWhiteLabel f, JetMultiIndex.unit b), x)) := by
  rw [← G.grid.symm.sum_comp (fun j => preparedKineticDiagonal G A V k j • pair j j),
    Fintype.sum_prod_type]
  simp_rw [physicalT3_onsiteKineticPair_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ _
  let j := G.grid.symm (f, χ)
  let q := momentum G A j
  let z := KernelChart.z (PhysicalT2BulkHistory.state A V k).1
  change preparedKineticDiagonal G A V k j • pair j j =
    ∑ b, physicalT3KineticOnsiteCoefficient A V k f b •
      (jetLegMultiplier (jetWhiteLabel f) (JetMultiIndex.unit b) q • pair j j)
  simp only [smul_smul, ← Finset.sum_smul]
  apply congrArg (fun a : ℂ => a • pair j j)
  rw [physicalT3_preparedKineticDiagonal_eq_planeSymbol, physicalT2_kineticSymbol]
  have hf : (G.grid j).1 = f := congrArg Prod.fst (G.grid.apply_symm_apply (f, χ))
  rw [hf]
  change -(1 + z)⁻¹ * (z * A.shell.differential f q) =
    ∑ b, physicalT3KineticOnsiteCoefficient A V k f b *
      jetLegMultiplier (jetWhiteLabel f) (JetMultiIndex.unit b) q
  have haxis (b : Fin 2) :
      physicalT3KineticOnsiteCoefficient A V k f b *
        jetLegMultiplier (jetWhiteLabel f) (JetMultiIndex.unit b) q =
      (-(1 + z)⁻¹ * z) * ((jetMomentumCoordinate q b : ℂ) *
        A.shell.differential f (if b = 0 then (1, 0) else (0, 1))) := by
    rw [jetLegMultiplier_white_unit]
    unfold physicalT3KineticOnsiteCoefficient
    change (-(1 + z)⁻¹ * z * (Complex.I * _)) * (-Complex.I * _) = _
    have hI : Complex.I * -Complex.I = 1 := by linear_combination -Complex.I_sq
    calc
      _ = (Complex.I * -Complex.I) * ((-(1 + z)⁻¹ * z) *
          ((jetMomentumCoordinate q b : ℂ) * A.shell.differential f
            (if b = 0 then (1, 0) else (0, 1)))) := by ring
      _ = _ := by rw [hI, one_mul]
  simp_rw [haxis]
  rw [← Finset.mul_sum, ← mul_assoc]
  apply congrArg ((-(1 + z)⁻¹ * z) * ·)
  have hq : A.shell.differential f q =
      (q.1 : ℂ) * A.shell.differential f (1, 0) +
        (q.2 : ℂ) * A.shell.differential f (0, 1) := by
    have hvec : q = q.1 • ((1, 0) : ℝ × ℝ) + q.2 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    have hcomp := congrArg (A.shell.differential f) hvec
    simpa only [map_add, map_smul, Complex.real_smul] using hcomp
  simpa [Fin.sum_univ_two, jetMomentumCoordinate] using hq

/-- At one pinned original site, the absolute jet coefficient mass is
bounded by the four local slope coefficients. There is no remaining
receiving-position or Fourier-mode factor in this mass. -/
theorem physicalT3_kineticOnsite_pinnedMass_le
    (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (k : ℕ) :
    let z := KernelChart.z (PhysicalT2BulkHistory.state A V k).1
    (∑ f : Fin 2, ∑ b : Fin 2, ‖physicalT3KineticOnsiteCoefficient A V k f b‖) ≤
      2 * (‖(1 + z)⁻¹‖ * ‖z‖) * ∑ f : Fin 2, ‖A.shell.differential f‖ := by
  intro z
  have hb (f b : Fin 2) : ‖physicalT3KineticOnsiteCoefficient A V k f b‖ ≤
      (‖(1 + z)⁻¹‖ * ‖z‖) * ‖A.shell.differential f‖ := by
    have hs : ‖(if b = 0 then (1, 0) else (0, 1) : ℝ × ℝ)‖ = 1 := by
      split_ifs <;> simp
    change ‖-(1 + z)⁻¹ * z *
      (Complex.I * A.shell.differential f (if b = 0 then (1, 0) else (0, 1)))‖ ≤ _
    simp only [norm_mul, norm_neg, Complex.norm_I, one_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [hs, mul_one] using
      (A.shell.differential f).le_opNorm (if b = 0 then (1, 0) else (0, 1))
  calc
    _ ≤ ∑ f : Fin 2, ∑ _ : Fin 2, (‖(1 + z)⁻¹‖ * ‖z‖) * ‖A.shell.differential f‖ :=
      Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun b _ => hb f b
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
        Finset.mul_sum, mul_assoc]

end TiltedIsing.Impl.RG.Packet3

