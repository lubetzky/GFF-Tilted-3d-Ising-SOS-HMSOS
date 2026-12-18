-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3KineticFibreRegression
import TiltedIsing.Impl.RG.JetKernelLocalSupport
import Mathlib.Tactic

/-! # Raw jet and shifted-grid coordinates of the signed kinetic insertion -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann PhysicalT3Successor

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- The degree-two field conversion and sign in the native torus
diagonal agree with those of the plane symbol at the same momentum. -/
theorem physicalT3_preparedKineticDiagonal_eq_planeSymbol
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (k : ℕ) (j : Fin G.modes) :
    let z := KernelChart.z (PhysicalT2BulkHistory.state A V k).1
    preparedKineticDiagonal G A V k j = -(1 + z)⁻¹ *
      ((physicalKernelChart A false).kin k z).symbol 1
        (jetQuadraticLabels (G.grid j).1) (fun _ => momentum G A j) := by
  intro z
  have hpow : ((1 + z) ^ (-(1/2 : ℂ))) ^ (2 : ℕ) = (1 + z)⁻¹ := by
    rw [← Complex.cpow_nat_mul, show (↑(2 : ℕ) : ℂ) * (-(1/2 : ℂ)) = -1 by norm_num,
      Complex.cpow_neg_one]
  unfold preparedKineticDiagonal kineticSubtraction
  rw [Matrix.diagonal_apply_eq, physicalT2_kineticSymbol]
  change ((1 + z) ^ (-(1/2 : ℂ))) ^ (2 : ℕ) *
      (-z * linearDispersion A.shell (G.grid j).1 (momentum G A j)) = _
  rw [hpow]
  ring

/-- The plane Taylor kinetic insertion has no undifferentiated raw
quadratic coefficient, at any pair of positions. -/
theorem physicalT3_planeKinetic_value_eq_zero_of_zeroJets
    (A : AdaptedInfraredCutoffData) (k : ℕ) (z : ℂ)
    (a : Fin 2 → JetLeg) (x : Fin 2 → Pt) (ha : ∀ i, (a i).2 = JetMultiIndex.zero) :
    (((physicalKernelChart A false).kin k z).smul (-1)).value 2 a x = 0 := by
  have hword (w b : Fin 2) (c : ℂ) :
      (jetLocalQuadratic A.shell.p w (JetMultiIndex.unit b) c).value 2 a x = 0 := by
    by_contra h
    obtain ⟨_, π, hπ⟩ := JetKernel.onsite_nonzero_word A.shell.p 2 _ _ _ _ _ c 2 a x h
    have hwhite := congrArg (fun v : Fin 2 → JetLeg => (v 1).2) hπ
    have hz : JetMultiIndex.zero = JetMultiIndex.unit b := by
      simpa [ha, jetQuadraticWord] using hwhite
    have hbad := congrArg (fun m : JetMultiIndex => m.val b) hz
    simp [JetMultiIndex.zero, JetMultiIndex.unit] at hbad
  simp only [KernelChart.kin, KernelChart.embed, physicalKernelChart, JetKernel.localize,
    JetKernel.smul, JetKernel.add, JetKernel.finSum, mul_zero, hword, Finset.sum_const_zero,
    add_zero]
  simp [jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite]

private theorem kineticCharacter_sum {T : RGTorusShape} (χ η : AddChar Q[T] ℂ) :
    (∑ y : Q[T], χ y * η (-y)) = if χ = η then (Fintype.card Q[T] : ℂ) else 0 := by
  calc
    _ = ∑ y : Q[T], (χ / η) y := by
      simp only [AddChar.div_apply, AddChar.map_neg_eq_inv]
    _ = _ := by
      rw [AddChar.sum_eq_ite]
      have h : χ / η = 0 ↔ χ = η := by
        change χ / η = 1 ↔ χ = η
        exact div_eq_one
      simp only [h]

/-- With the black receiving site pinned at zero, inverse Fourier
testing of the exact raw torus fibre recovers the diagonal entry. The
factor `2!` is the native ordered normalization. -/
theorem physicalT3_preparedKineticFibre_fourier
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (f : Fin 2) (η : AddChar Q[T] ℂ) (D : Fin G.modes → ℂ) :
    let i := G.grid.symm (f, η)
    let v (y : Q[T]) : QuotientWord T := ⟨2, physicalT3KineticSiteWord G i i ![0, y]⟩
    (∑ y : Q[T], preparedDiagonalSiteCoefficient G D [] (v y) * η (-y)) =
      (Nat.factorial 2 : ℂ) * D i := by
  intro i v
  let N : ℂ := Fintype.card Q[T]
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hweight (χ : AddChar Q[T] ℂ) (y : Q[T]) :
      preparedDiagonalSiteWeight G D (G.grid.symm (f, χ)) ![0, y] =
        ((Nat.factorial 2 : ℂ) * D (G.grid.symm (f, χ)) * N⁻¹) * χ y := by
    have hw : ¬ (jetWhiteLabel f).val % 2 = 0 := by simp [jetWhiteLabel]
    simp [preparedDiagonalSiteWeight, physicalT3AssignedSlotSiteCoefficient,
      Fin.prod_univ_two, physicalT3KineticModeWord, N, finiteVolumeBBFCharge,
      jetBlackLabel, hw, AddChar.map_neg_eq_inv, mul_assoc]
  simp_rw [v, i, physicalT3PreparedKineticFibre_sum_eq_characterSum, hweight, Finset.sum_mul,
    mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, kineticCharacter_sum, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change (Nat.factorial 2 : ℂ) * (D i * (N⁻¹ * N)) = (Nat.factorial 2 : ℂ) * D i
  rw [inv_mul_cancel₀ hN, mul_one]

/-- A nonzero native diagonal cannot agree with the raw undifferentiated
plane branch at every receiving assignment, even after summing the modes.
The plane positions can be any lifts because the raw coefficient vanishes
at all positions. -/
theorem physicalT3_preparedKinetic_raw_ne_of_diagonal_ne_zero
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (k : ℕ)
    (f : Fin 2) (η : AddChar Q[T] ℂ)
    (h : preparedKineticDiagonal G A V k (G.grid.symm (f, η)) ≠ 0) :
    let i := G.grid.symm (f, η)
    let z := KernelChart.z (PhysicalT2BulkHistory.state A V k).1
    let v (y : Q[T]) : QuotientWord T := ⟨2, physicalT3KineticSiteWord G i i ![0, y]⟩
    ∃ y : Q[T], ∀ x : Fin 2 → Pt,
      preparedDiagonalSiteCoefficient G (preparedKineticDiagonal G A V k) [] (v y) ≠
        (1 + z)⁻¹ * (((physicalKernelChart A false).kin k z).smul (-1)).value 2
          (Prod.fst ∘ physicalT3KineticSiteWord G i i ![0, y]) x := by
  intro i z v
  have hn : (∑ y : Q[T], preparedDiagonalSiteCoefficient G (preparedKineticDiagonal G A V k) []
      (v y) * η (-y)) ≠ 0 := by
    rw [physicalT3_preparedKineticFibre_fourier G f η (preparedKineticDiagonal G A V k)]
    exact mul_ne_zero (by norm_num) h
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  refine ⟨y, fun x => ?_⟩
  rw [physicalT3_planeKinetic_value_eq_zero_of_zeroJets A k z _ x (fun _ => rfl), mul_zero]
  exact (mul_ne_zero_iff.mp hy).1

end TiltedIsing.Impl.RG.Packet3

