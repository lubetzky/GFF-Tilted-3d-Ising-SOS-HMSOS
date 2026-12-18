-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalSosAverageInvariance

/-! # Observable common-strip comparison for the SOS law

The same multiplicities apply to a translation-invariant
observable as to the Boltzmann weight.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
noncomputable section
open scoped Classical BigOperators

/-- Invariant signed weights have the same sum on the vertical strip and
on physically rooted heights. -/
theorem physicalSosVerticalWindow_invariantSum (n Θ₁ Θ₂ : ℕ+)
    (w : PhysicalSosHeightClass n Θ₁ Θ₂ → ℝ)
    (hw : ∀ v S, w (physicalSosHeightAction v S) = w S)
    (hs : Summable (fun S : PhysicalSosRoot n Θ₁ Θ₂ => w ⟨S.1,S.2.2⟩)) :
    Summable (fun S : ChargeWindow
      (fun S : PhysicalSosHeightClass n Θ₁ Θ₂ => physicalHmsosVolume n S.1)
      (((n : ℕ) : ℤ)^2) => w S.1) ∧
    (∑' S : ChargeWindow
      (fun S : PhysicalSosHeightClass n Θ₁ Θ₂ => physicalHmsosVolume n S.1)
      (((n : ℕ) : ℤ)^2), w S.1) = ∑' S : PhysicalSosRoot n Θ₁ Θ₂, w ⟨S.1,S.2.2⟩ := by
  let e := physicalSosVerticalWindowEquiv n Θ₁ Θ₂
  have he (S) : w ⟨(e S).1,(e S).2.2⟩ = w S.1 :=
    hw (0,0,-S.1.1 0) S.1
  refine ⟨(hs.comp_injective e.injective).congr he, ?_⟩
  rw [← e.tsum_eq (fun S : PhysicalSosRoot n Θ₁ Θ₂ => w ⟨S.1,S.2.2⟩)]
  exact tsum_congr (fun S => (he S).symm)

/-- The common-strip ratio for every absolutely summable invariant signed
weight. -/
theorem physicalSosInvariant_windowRatio (n Θ₁ Θ₂ : ℕ+)
    (w : PhysicalSosHeightClass n Θ₁ Θ₂ → ℝ)
    (hw : ∀ v S, w (physicalSosHeightAction v S) = w S)
    (hs : Summable (fun S : PhysicalSosRoot n Θ₁ Θ₂ => w ⟨S.1,S.2.2⟩))
    (hsd : Summable (fun S : PhysicalSosDiagonalStrip n Θ₁ Θ₂ => w S.1)) :
    (∑' S : PhysicalSosRoot n Θ₁ Θ₂, w ⟨S.1,S.2.2⟩) =
      (((n : ℕ) : ℝ)^2 / ((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ)) *
        ∑' S : PhysicalSosDiagonalStrip n Θ₁ Θ₂, w S.1 := by
  let V := fun S : PhysicalSosHeightClass n Θ₁ Θ₂ => physicalHmsosVolume n S.1
  let v : ℕ := (n : ℕ)^2
  let d : ℕ := (n : ℕ)*((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ))
  have hv : (0 : ℤ) < (v : ℤ) := by dsimp [v]; positivity
  have hd : (0 : ℤ) < (d : ℤ) := by dsimp [d]; positivity
  let av := fun k : ℤ => physicalSosHeightAction (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) (0,0,k)
  let ad := fun k : ℤ => physicalSosHeightAction (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) (k,k,k)
  have hVv (k S) : V (av k S) = V S + (v : ℤ)*k := by
    have h := physicalSosVolume_translate n Θ₁ Θ₂ S.1 S.2 (0,0,k)
    dsimp [V,av,physicalSosHeightAction,v]
    simp only [mul_zero,zero_add] at h
    push_cast
    linarith
  have hVd (k S) : V (ad k S) = V S + (d : ℤ)*k := by
    have h := physicalSosVolume_translate n Θ₁ Θ₂ S.1 S.2 (k,k,k)
    dsimp [V,ad,physicalSosHeightAction,d]
    push_cast
    nlinarith
  have hav (k l S) : av k (av l S) = av (k+l) S := by
    simpa [av] using physicalSosHeightAction_comp (0,0,k) (0,0,l) S
  have had (k l S) : ad k (ad l S) = ad (k+l) S := by
    simpa [ad] using physicalSosHeightAction_comp (k,k,k) (l,l,l) S
  have hsv : Summable (fun S : ChargeWindow V (v : ℤ) => w S.1) := by
    rw [show (v : ℤ) = ((n : ℕ) : ℤ)^2 from Nat.cast_pow _ _]
    exact (physicalSosVerticalWindow_invariantSum n Θ₁ Θ₂ w hw hs).1
  have hsumv : (∑' S : ChargeWindow V (v : ℤ), w S.1) =
      ∑' S : PhysicalSosRoot n Θ₁ Θ₂, w ⟨S.1,S.2.2⟩ := by
    rw [show (v : ℤ) = ((n : ℕ) : ℤ)^2 from Nat.cast_pow _ _]
    exact (physicalSosVerticalWindow_invariantSum n Θ₁ Θ₂ w hw hs).2
  have hh := chargeWindow_compare V av ad v d hv hd hVv hVd hav had
    (fun S => physicalSosHeightAction_zero S) (fun S => physicalSosHeightAction_zero S)
    w (fun k S => hw (0,0,k) S) (fun k S => hw (k,k,k) S) hsv hsd
  rw [hsumv] at hh
  simpa only [v,d,Nat.cast_pow,PhysicalSosDiagonalStrip,Nat.cast_mul,Nat.cast_add,V] using hh

end
end TiltedIsing.Impl.Transfer
