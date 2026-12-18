-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedTestedMass
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceInitialEnvelope

/-! # The fixed marked slot in an unweighted complete occurrence test -/

public section

namespace TiltedIsing.Impl.RG

/-- An absolutely summable marked slot may be restricted to the degree
read by its occurrence family. At zero spatial exponent the disc weight
at that degree is independent of all field positions. -/
theorem sourceRGRawSector_zeroRateDiscMass_of_positionMass
    (U : SourceRGRawKernel) (n : ℕ) {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (h : Summable (fun y : Fin n → JetLeg × (ℤ × ℤ) =>
      ‖U n (Prod.fst ∘ y) (Prod.snd ∘ y)‖)) :
    Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight 0 ρ s 0 z *
        ‖sourceRGRawSector (U n) z.1 z.2.1 z.2.2‖) := by
  let f (z : HmsosSampledSourceCoefficient) := hmsosSampledSourceDiscWeight 0 ρ s 0 z *
    ‖sourceRGRawSector (U n) z.1 z.2.1 z.2.2‖
  have hZero {k : ℕ} (hk : k ≠ n)
      (z : (Fin k → JetLeg) × (Fin k → ℤ × ℤ)) : f ⟨k,z⟩ = 0 := by
    simp only [f, sourceRGRawSector, dite_eq_right hk, norm_zero, mul_zero]
  have hn : Summable (fun v : (Fin n → JetLeg) × (Fin n → ℤ × ℤ) => f ⟨n,v⟩) := by
    have hpos (v : (Fin n → JetLeg) × (Fin n → ℤ × ℤ)) : 0 ≤ f ⟨n,v⟩ := by
      unfold f hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
      positivity
    apply (summable_prod_of_nonneg hpos).mpr
    refine ⟨fun a => ?_, Summable.of_finite⟩
    let pack (x : Fin n → ℤ × ℤ) : Fin n → JetLeg × (ℤ × ℤ) := fun i => (a i, x i)
    have hp : Function.Injective pack := by
      intro x y hx
      exact funext fun i => congrArg Prod.snd (congrFun hx i)
    have hx := (h.comp_injective hp).mul_left
      (((ρ * Real.sqrt s) ^ n / n.factorial) * s ^ jetWordOrder a * (s ^ 2)⁻¹)
    refine hx.congr ?_
    intro x
    simp only [Function.comp_apply, pack, f, hmsosSampledSourceDiscWeight, sourceRGRawSector,
      dite_true, sourceAnchoredAreaWeight, jetPositionWeight, zero_mul, Real.exp_zero, mul_one]
    rfl
  apply (summable_sigma_of_nonneg (f := f) (fun z => by
    unfold f hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity)).mpr
  refine ⟨fun k => ?_, ?_⟩
  · by_cases hk : k = n
    · subst k
      exact hn
    · simp only [hZero hk, summable_zero]
  · refine summable_of_ne_finset_zero (s := {n}) ?_
    intro k hk
    have hkn : k ≠ n := by simpa only [Finset.mem_singleton] using hk
    simp only [hZero hkn, tsum_zero]

end TiltedIsing.Impl.RG
