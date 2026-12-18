-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedOrdinaryWords
public import TiltedIsing.Impl.RG.SelectedPlaneContractWithDensityDisc
public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeSeedMeasurePrice

/-! # Bare ordinary UV orders in the physical prepared fibre -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private def ordinarySeedFibreEquiv (k : ℕ)
    (α : Fin (2*(k+1)) → Bool × Bool) :
    let q : SectorWord 0 := ⟨2*(k+1), (fun l => (α l, JetMultiIndex.zero)), Fin.elim0⟩
    (ℕ ⊕ {w : ℤˣ // auxiliaryCompensatedSectorWord (.inr w) = q}) ≃
      {p : AuxiliaryCompensatedWord // auxiliaryCompensatedSectorWord p = q} := by
  intro q
  refine
    { toFun := Sum.elim (fun r => ⟨.inl ⟨k,r,α⟩, rfl⟩) (fun w => ⟨.inr w.val, w.property⟩)
      invFun := ?_
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨p,hp⟩
    cases p with
    | inl v => exact .inl v.2.1
    | inr w => exact .inr ⟨w,hp⟩
  · rintro (r | w) <;> rfl
  · rintro ⟨p,hp⟩
    cases p with
    | inr _ => rfl
    | inl v =>
      obtain ⟨j,r,β⟩ := v
      have h := congrArg (fun q : SectorWord 0 => q.1) hp
      change 2*(j+1) = 2*(k+1) at h
      obtain rfl : j = k := by omega
      have hc := Sigma.mk.inj_iff.mp hp
      have hβ : β = α := by
        have hpair := eq_of_heq hc.2
        exact congrArg (fun t => Prod.fst ∘ t.1) hpair
      subst β
      rfl

/-- The compensated ordinary seed fibre splits into the restored bare
UV orders and its signed kinetic rows. A kinetic row can contribute
only in the quadratic fibre with its original field ordering. -/
theorem routeB_preparedOrdinarySeed_add_kinetic_of_orderSums
    (D : AdaptedInfraredCutoffData) (g : ℝ) (v : SelectedPlaneWords)
    (k : ℕ) (α : Fin (2*(k+1)) → Bool × Bool)
    (A : ℕ → VM (2*(k+1)) 0)
    (K : ℤˣ → VM 2 0)
    (U : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ → VM f 0) :
    let f := 2*(k+1)
    let q : SectorWord 0 := ⟨f, (fun i => (α i, JetMultiIndex.zero)), Fin.elim0⟩
    let z := nativeStepRatio D (g : ℂ) 0
    let γ := (g : ℂ) / (packet7C3Parameters D).discriminant
    let row := nativeSeedOnAuxiliaryWords (nativeCenteredZeroMeasure z γ U K)
    (∀ r, A r = U f (by omega) α (r+1)) →
    (∀ E, MeasurableSet E → HasSum (fun r : ℕ => γ^(r+1) * A r E)
      (v f 0 q.2.1 Fin.elim0 E)) →
    ∀ (Y : VM f 0),
      (∀ E, MeasurableSet E →
        HasSum (fun p : {p // auxiliaryCompensatedSectorWord p = q} =>
          (cast (congrArg (fun q : SectorWord 0 => VM q.1 0) p.property) (row p.val)) E)
          (Y E)) →
      ∀ E, MeasurableSet E → Y E = prepared D g 0 v f 0 q.2.1 Fin.elim0 E +
        ∑' w : {w : ℤˣ // auxiliaryCompensatedSectorWord (.inr w) = q},
          (cast (congrArg (fun q : SectorWord 0 => VM q.1 0) w.property) (row (.inr w.val))) E := by
  intro f q z γ row hA hv Y hY E hE
  let e := ordinarySeedFibreEquiv k α
  let F (p : {p // auxiliaryCompensatedSectorWord p = q}) :=
    (cast (congrArg (fun q : SectorWord 0 => VM q.1 0) p.property) (row p.val)) E
  have hGrouped : HasSum F (Y E) := hY E hE
  have hy := e.hasSum_iff.mpr hGrouped
  have hp := (hv E hE).mul_left ((1+z)⁻¹ ^ (f/2))
  have hTerm (r : ℕ) : F (e (.inl r)) = (1+z)⁻¹ ^ (f/2) * (γ^(r+1) * A r E) := by
    rw [hA]
    change (((1+z)⁻¹ ^ (f/2) * γ^(r+1)) • U f (by dsimp [f]; omega) α (r+1)) E = _
    simp only [_root_.smul_apply, smul_eq_mul, mul_assoc]
  have hBare := (hp.congr_fun hTerm).tsum_eq
  have hPrepared : (1+z)⁻¹ ^ (f/2) * (v f 0 q.2.1 Fin.elim0) E =
      prepared D g 0 v f 0 q.2.1 Fin.elim0 E := by
    cases k with
    | zero =>
      simp [z, f, q, prepared, selectedPlaneDirections, JetMultiIndex.zero,
        _root_.smul_apply, smul_eq_mul]
    | succ k =>
      change _ = (((1+z)⁻¹ ^ (f/2) : ℂ) • v f 0 q.2.1 Fin.elim0 - 0) E
      simp only [sub_zero, _root_.smul_apply, smul_eq_mul]
  rw [← hy.tsum_eq, Summable.tsum_sum (f := F ∘ e)
    (hy.summable.comp_injective Sum.inl_injective)
    (hy.summable.comp_injective Sum.inr_injective)]
  change (∑' r, F (e (.inl r))) + _ = _
  rw [hBare, hPrepared]
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
