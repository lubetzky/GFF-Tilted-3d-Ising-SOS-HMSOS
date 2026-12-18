-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusPeriodization
public import TiltedIsing.Impl.RG.DefsAnalytic
import Mathlib.Tactic

/-! # Euclidean torus distance on the integer lattice quotient

The distance in Corollary 5.35 [`cor:infrared-torus`], is the minimum
Euclidean radius of an actual lift of the quotient class.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- Squared Euclidean radius of an integer lattice point. -/
@[expose] def infraredLatticeRadiusSq (x : ℤ × ℤ) : ℕ :=
  x.1.natAbs ^ 2 + x.2.natAbs ^ 2

theorem infraredLatticeRadiusSq_cast (x : ℤ × ℤ) :
    (infraredLatticeRadiusSq x : ℝ) = (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 := by
  simp [infraredLatticeRadiusSq, Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- Every quotient class has a lift of minimal Euclidean radius. The
minimum is taken over squared integer radii, so no compactness or arbitrary
fundamental parallelogram is substituted for torus distance. -/
theorem infraredTorus_minimal_lift (Γ : AddSubgroup (ℤ × ℤ)) (q : (ℤ × ℤ) ⧸ Γ) :
    ∃ x : ℤ × ℤ, (x : (ℤ × ℤ) ⧸ Γ) = q ∧
      ∀ y : ℤ × ℤ, (y : (ℤ × ℤ) ⧸ Γ) = q →
        momentumNorm (x.1, x.2) ≤ momentumNorm (y.1, y.2) := by
  have hex : ∃ r : ℕ, ∃ x : ℤ × ℤ,
      (x : (ℤ × ℤ) ⧸ Γ) = q ∧ infraredLatticeRadiusSq x = r :=
    ⟨_, q.out, Quotient.out_eq q, rfl⟩
  obtain ⟨x, hx, hrad⟩ := Nat.find_spec hex
  refine ⟨x, hx, ?_⟩
  intro y hy
  have hmin : infraredLatticeRadiusSq x ≤ infraredLatticeRadiusSq y := by
    rw [hrad]
    exact Nat.find_min' hex ⟨y, hy, rfl⟩
  have hcast : (infraredLatticeRadiusSq x : ℝ) ≤ infraredLatticeRadiusSq y := by exact_mod_cast hmin
  rw [infraredLatticeRadiusSq_cast, infraredLatticeRadiusSq_cast] at hcast
  exact Real.sqrt_le_sqrt hcast

/-- The minimum Euclidean distance of a torus class from zero. -/
@[expose] noncomputable def infraredTorusDistance
    (Γ : AddSubgroup (ℤ × ℤ)) (q : (ℤ × ℤ) ⧸ Γ) : ℝ :=
  sInf {r : ℝ | ∃ x : ℤ × ℤ, (x : (ℤ × ℤ) ⧸ Γ) = q ∧ r = momentumNorm (x.1, x.2)}

theorem infraredTorusDistance_nonneg (Γ : AddSubgroup (ℤ × ℤ)) (q : (ℤ × ℤ) ⧸ Γ) :
    0 ≤ infraredTorusDistance Γ q := by
  apply Real.sInf_nonneg
  rintro r ⟨x, _, rfl⟩
  exact momentumNorm_nonneg _

/-- Torus distance is no greater than the radius of any actual lift. -/
theorem infraredTorusDistance_le_lift (Γ : AddSubgroup (ℤ × ℤ)) (x : ℤ × ℤ) :
    infraredTorusDistance Γ (x : (ℤ × ℤ) ⧸ Γ) ≤ momentumNorm (x.1, x.2) := by
  apply csInf_le
  · exact ⟨0, by rintro r ⟨y, _, rfl⟩; exact momentumNorm_nonneg _⟩
  · exact ⟨x, rfl, rfl⟩

/-- The infimum in the source torus distance is attained by a lift. -/
theorem infraredTorusDistance_attained (Γ : AddSubgroup (ℤ × ℤ)) (q : (ℤ × ℤ) ⧸ Γ) :
    ∃ x : ℤ × ℤ, (x : (ℤ × ℤ) ⧸ Γ) = q ∧ infraredTorusDistance Γ q = momentumNorm (x.1, x.2) := by
  obtain ⟨x, hx, hmin⟩ := infraredTorus_minimal_lift Γ q
  refine ⟨x, hx, le_antisymm ?_ ?_⟩
  · rw [← hx]
    exact infraredTorusDistance_le_lift Γ x
  · apply le_csInf
    · exact ⟨_, x, hx, rfl⟩
    · rintro r ⟨y, hy, rfl⟩
      exact hmin y hy

/-- The image enumeration used for periodization enumerates exactly the
specified quotient class. -/
theorem infraredTorusImageEquiv_quotient (Γ : AddSubgroup (ℤ × ℤ))
    (q : (ℤ × ℤ) ⧸ Γ) (γ : Γ) :
    (infraredTorusImageEquiv Γ (q, γ) : (ℤ × ℤ) ⧸ Γ) = q := by
  have hf (x : ℤ × ℤ) : (Γ.addGroupEquivQuotientProdAddSubgroup x).1 =
      (x : (ℤ × ℤ) ⧸ Γ) := rfl
  have hh := congrArg Prod.fst (Γ.addGroupEquivQuotientProdAddSubgroup.apply_symm_apply (q, γ))
  rw [hf] at hh
  exact hh

/-- The actual torus-distance weighted ℓ¹ bound in the proof of Corollary 5.35 [`cor:infrared-torus`].
It is uniform in every unitary character and needs no lattice shape or
scale lower bound; those enter only the supremum and Gram estimates.
-/
theorem infraredTwistedPeriodization_distance_weighted_l1_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (phase : Γ → ℂ) (hphase : ∀ γ, ‖phase γ‖ = 1)
    (s c : ℝ) (hs : 0 ≤ s) (hc : 0 ≤ c) (f : ℤ × ℤ → ℂ)
    (hf : Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
      (s * momentumNorm (x.1, x.2))) * ‖f x‖)) :
    (∑ q : (ℤ × ℤ) ⧸ Γ, Real.exp ((c / 2) * Real.sqrt (s * infraredTorusDistance Γ q)) *
      ‖infraredTwistedPeriodization Γ phase f q‖) ≤
      ∑' x : ℤ × ℤ, Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) * ‖f x‖ := by
  have habs : Summable (fun x => ‖f x‖) := hf.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun x => by
      have he : 1 ≤ Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) :=
        Real.one_le_exp (by positivity)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right he (norm_nonneg (f x)))
  apply infraredTwistedPeriodization_weighted_l1_le Γ phase hphase f habs _ _
    (fun _ => (Real.exp_pos _).le) _ hf
  intro q γ
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ hs
  have hh := infraredTorusDistance_le_lift Γ (infraredTorusImageEquiv Γ (q, γ))
  rw [infraredTorusImageEquiv_quotient] at hh
  exact hh

end TiltedIsing.Impl.RG
