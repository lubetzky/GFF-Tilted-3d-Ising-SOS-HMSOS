-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalGraphEnergy
public import TiltedIsing.Impl.Transfer.PhysicalHmsosQuotientEquiv
public import TiltedIsing.Impl.Sos.PeriodicFiberOuterEnergy

/-! # Physical weights in the retained RG fiber
§6.2.3 [`sec:hmsos-rooting`]. All energies below are the
original physical-cell energies; no cardinality surrogate is used. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
open scoped Classical BigOperators

/-- The two constructions of the physical sorting quotient agree. -/
theorem physicalHmsos_quotient_eq (n Θ₁ Θ₂ : ℕ+) :
    periodicHmsosFiberQuotient n Θ₁ Θ₂ = periodicFootprintQuotient n Θ₁ Θ₂ := by
  rfl

/-- The reference has precisely the minimal physical area, §6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalHmsosReference_energy {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    (TiltedIsing.isingEnergy n φ.spin : ℤ) =
      ((n : ℕ) : ℤ)^2 + (n : ℕ) * ((Θ₁ : ℕ)+(Θ₂ : ℕ)) := by
  let H := fun x => TiltedIsing.columnHeight φ.spin x
  have ha := physicalHmsos_monotoneSurface_of_monotone3 _ φ.monotone
  have hg : ∀ x z, φ.spin (x.1,x.2,z) = decide (z < H x) :=
    TiltedIsing.Impl.Interface.graphConfiguration_of_verticalAntitone _ (φ.ends 2) ha.2.2
  have hstep (x : Square) : H (x.1+1,x.2) ≤ H x ∧ H (x.1,x.2+1) ≤ H x := by
    have h₁ := ha.1 (x.1,x.2,H x)
    have h₂ := ha.2.1 (x.1,x.2,H x)
    change φ.spin (x.1+1,x.2,H x) ≤ φ.spin (x.1,x.2,H x) at h₁
    change φ.spin (x.1,x.2+1,H x) ≤ φ.spin (x.1,x.2,H x) at h₂
    rw [hg (x.1+1,x.2) (H x),hg x (H x)] at h₁
    rw [hg (x.1,x.2+1) (H x),hg x (H x)] at h₂
    simp only [Bool.le_iff_imp,decide_eq_true_eq] at h₁ h₂
    constructor <;> omega
  have hshift (a : HexCoord) (x : Square) :
      H (x.1+(physicalPeriods n Θ₁ Θ₂ a).1,
        x.2+(physicalPeriods n Θ₁ Θ₂ a).2.1) =
      H x + (physicalPeriods n Θ₁ Θ₂ a).2.2 := by
    let γ := physicalPeriods n Θ₁ Θ₂ a
    have he (z : ℤ) : z+γ.2.2 < H (x.1+γ.1,x.2+γ.2.1) ↔ z < H x := by
      have hp := φ.periodic (x.1,x.2,z) γ ⟨a,rfl⟩
      change φ.spin (x.1+γ.1,x.2+γ.2.1,z+γ.2.2) = φ.spin (x.1,x.2,z) at hp
      rw [hg (x.1+γ.1,x.2+γ.2.1) (z+γ.2.2),hg x z] at hp
      exact decide_eq_decide.mp hp
    have hlo := he (H x)
    have hhi := he (H (x.1+γ.1,x.2+γ.2.1) - γ.2.2)
    dsimp [γ] at *
    omega
  have hm : H ∈ physicalHmsosRootingClass n Θ₁ Θ₂ := by
    constructor
    · intro x
      have h₁ := hshift (1,0) x
      have h₂ := hshift (0,1) x
      exact ⟨by simpa [physicalPeriods,sub_eq_add_neg] using h₁,
        by simpa [physicalPeriods,sub_eq_add_neg] using h₂⟩
    · intro x
      exact (hstep x).2
  have hz : physicalHmsosExcessEnergy n Θ₁ Θ₂ H = 0 := by
    rw [physicalHmsosExcessEnergy_eq_twice_positive n Θ₁ Θ₂ H hm]
    have ht (i j : ℕ) : physicalHmsosPositivePart (physicalHmsosGradient H 0 (i,j)) = 0 := by
      have hn : physicalHmsosGradient H 0 (i,j) ≤ 0 := by
        change H ((i : ℤ)+1,j) - H (i,j) ≤ 0
        exact sub_nonpos.mpr (hstep (i,j)).1
      exact max_eq_right hn
    simp only [ht,Finset.sum_const_zero,mul_zero]
  have he : φ.spin = occupiedCubeConfiguration H := by
    funext c
    exact hg (c.1,c.2.1) c.2.2
  rw [he,physicalGraph_isingEnergy]
  have hb := physicalHmsosExcessEnergy_add_base n Θ₁ Θ₂ H
  rw [hz,zero_add] at hb
  rw [← hb]

/-- The RG quotient excess of a complete physical preimage is its original
physical HMSOS excess energy, §6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalHmsosReferenceFiber_excess {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (H : PhysicalHmsosReferenceFiber φ) :
    (quotientFiberExcess (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight
      (physicalHmsosReferenceFiber_toQuotient φ H).1 : ℤ) =
      physicalHmsosExcessEnergy n Θ₁ Θ₂ H.1.1 := by
  let q := (physicalHmsosReferenceFiber_toQuotient φ H).1
  let D := quotientFiberDefectSupport (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight q
  have hm : IsQuotientModification (periodicFootprintQuotient n Θ₁ Θ₂)
      q.1 φ.quotientHeight D := by
    refine ⟨q.2.1,q.2.2.1,q.2.2.2,?_⟩
    simpa only [D,quotientFiberDefectSupportFinset,Set.Finite.coe_toFinset] using
      quotientFiberDefectSupport_lift _ _ q
  have he : quotientPreimageExcessOn (periodicFootprintQuotient n Θ₁ Θ₂) q.1 D =
      innerGasOrbitEnergy n Θ₁ q.1 -
        innerGasOrbitEnergy n Θ₁ (sosSpin φ.quotientHeight.1) := by
    exact periodicFiber_excess_eq_outerOrbit n Θ₁ Θ₂ _ _ _ hm
  obtain ⟨K,hK⟩ := SosSorting.physicalSosSlab n Θ₁ Θ₂ H.1.1 H.1.2.1
  have hφK : φ.spin ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ K := by
    rw [← H.2]
    exact (sorting_periodic n Θ₁ Θ₂ K _ hK 0).2.1
  have hs : sosSpin φ.quotientHeight.1 = axisRotatedConfig 0 φ.spin := φ.quotientHeight_spin
  rw [hs,← periodicFiber_energy_eq_outerOrbit n Θ₁ Θ₂ K φ.spin hφK] at he
  have henergyH : innerGasOrbitEnergy n Θ₁ q.1 =
      TiltedIsing.isingEnergy n (occupiedCubeConfiguration H.1.1) :=
    (periodicFiber_energy_eq_outerOrbit n Θ₁ Θ₂ K _ hK).symm
  rw [henergyH] at he
  have hle : TiltedIsing.isingEnergy n φ.spin ≤
      TiltedIsing.isingEnergy n (occupiedCubeConfiguration H.1.1) := by
    calc
      TiltedIsing.isingEnergy n φ.spin = TiltedIsing.isingEnergy n (rootingT1Config H.1.1) :=
        congrArg (TiltedIsing.isingEnergy n) H.2.symm
      _ ≤ _ := isingEnergy_tetris_le n Θ₁ Θ₂ K _ hK 0
  change (quotientPreimageExcessOn _ q.1 D : ℤ) = _
  rw [he,Int.natCast_sub hle,physicalGraph_isingEnergy,physicalHmsosReference_energy]
  have hb := physicalHmsosExcessEnergy_add_base n Θ₁ Θ₂ H.1.1
  omega

/-- Weight preservation of the actual complete-fiber equivalence,
§6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalHmsosReferenceFiber_weight (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (H : PhysicalHmsosReferenceFiber φ) :
    quotientFiberBoltzmannWeight β _ φ.quotientHeight
      (physicalHmsosReferenceFiberEquiv φ H).1 = physicalHmsosHeightClassWeight β n Θ₁ Θ₂ H.1 := by
  unfold quotientFiberBoltzmannWeight physicalHmsosHeightClassWeight
  congr 2
  exact_mod_cast physicalHmsosReferenceFiber_excess φ H

end
end TiltedIsing.Impl.Transfer
