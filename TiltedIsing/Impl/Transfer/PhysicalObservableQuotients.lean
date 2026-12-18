-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalObservableStrip

/-! # Observable comparison of the two rooting quotients
§6.2.3 [`sec:hmsos-rooting`]. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
noncomputable section
open scoped Classical BigOperators

/-- The vertical quotient is precisely the physically rooted height class,
§6.2.3 [`sec:hmsos-rooting`]. -/
def physicalHmsosVerticalRootEquiv (n Θ₁ Θ₂ : ℕ+) :
    PhysicalHmsosVerticalOrbit n Θ₁ Θ₂ ≃ PhysicalHmsosRoot n Θ₁ Θ₂ where
  toFun := Quotient.lift physicalHmsosRootOfHeight (by
    intro H K h
    obtain ⟨k,rfl⟩ := h
    apply Subtype.ext
    funext x
    simp [physicalHmsosRootOfHeight,physicalHmsosVerticalAction,physicalHmsosTranslate]
    rfl)
  invFun H := Quotient.mk _ ⟨H.1,H.2.1⟩
  left_inv q := by
    induction q using Quotient.inductionOn with | h H => ?_
    apply Quotient.sound
    refine ⟨H.1 0,?_⟩
    apply Subtype.ext
    funext x
    simp [physicalHmsosRootOfHeight,physicalHmsosVerticalAction,physicalHmsosTranslate]
  right_inv H := by
    apply Subtype.ext
    funext x
    change H.1 x - H.1 0 = H.1 x
    have hh : H.1 0 = 0 := H.2.2
    omega

/-- A common-translation-invariant, summable real observable has the same
volume-weighted quotient ratio as the partition function, §6.2.3 [`sec:hmsos-rooting`].
The invariance and summability premises are proof ingredients for this helper. -/
theorem physicalHmsosObservable_quotientRatio_of_invariant
    (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+)
    (G : PhysicalHmsosHeightClass n Θ₁ Θ₂ → ℝ)
    (hG : ∀ H v, G ⟨physicalHmsosTranslate v H.1,
      physicalHmsosTranslate_mem n Θ₁ Θ₂ H.1 H.2 v⟩ = G H)
    (hsV : Summable (fun H : PhysicalHmsosRoot n Θ₁ Θ₂ => G ⟨H.1,H.2.1⟩))
    (hsD : Summable (fun p : RootingVolumeExactPreimageSum n Θ₁ Θ₂ => G p.2.1)) :
    (∑' H : PhysicalHmsosRoot n Θ₁ Θ₂, G ⟨H.1,H.2.1⟩) =
      ((physicalHmsosVerticalVolumePeriod n : ℝ) /
        (physicalHmsosDiagonalVolumePeriod n Θ₁ Θ₂ : ℝ)) *
        ∑' p : RootingVolumeExactPreimageSum n Θ₁ Θ₂, G p.2.1 := by
  obtain ⟨eD,heD,_,_,_⟩ := (rooting_volume_charge_and_bijection n Θ₁ Θ₂).2.2.2.1
  let eV := physicalHmsosVerticalRootEquiv n Θ₁ Θ₂
  let gD := fun q => G (eD q).2.1
  let gV := fun q => G ⟨(eV q).1,(eV q).2.1⟩
  have hD (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) :
      gD (Quotient.mk _ H) = G H := by
    have hh := Quotient.exact (heD (Quotient.mk _ H))
    obtain ⟨k,hk⟩ := hh
    have he : H = ⟨physicalHmsosTranslate (k,k,k) (eD (Quotient.mk _ H)).2.1.1,
        physicalHmsosTranslate_mem n Θ₁ Θ₂ _ (eD (Quotient.mk _ H)).2.1.2 (k,k,k)⟩ :=
      Subtype.ext hk
    conv_rhs => rw [he]
    exact (hG _ _).symm
  have hV (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) :
      gV (Quotient.mk _ H) = G H := by
    change G ⟨(physicalHmsosRootOfHeight H).1,(physicalHmsosRootOfHeight H).2.1⟩ = G H
    convert hG H (0,0,-H.1 0) using 1
    congr 1
    apply Subtype.ext
    funext x
    simp [physicalHmsosRootOfHeight,physicalHmsosTranslate,sub_eq_add_neg]
  have hsD' : Summable gD := hsD.comp_injective eD.injective
  have hsV' : Summable gV := hsV.comp_injective eV.injective
  let N := physicalHmsosDiagonalVolumePeriod n Θ₁ Θ₂
  let V := physicalHmsosVerticalVolumePeriod n
  have hN : 0 < N := by dsimp [N,physicalHmsosDiagonalVolumePeriod]; positivity
  have hVpos : 0 < V := by dsimp [V,physicalHmsosVerticalVolumePeriod]; positivity
  obtain ⟨hDF,hVF,_,_⟩ := (physicalHmsos_strip_counting β hβ n Θ₁ Θ₂).2.2.1
    (N*V) (Nat.mul_pos hN hVpos) (dvd_mul_right N V) (dvd_mul_left V N)
  have hdc := finiteFiber_tsum
    (fun H : PhysicalHmsosVolumeStrip n Θ₁ Θ₂ (N*V) => Quotient.mk _ H.1)
    ((N*V)/N) hDF gD hsD'
  have hvc := finiteFiber_tsum
    (fun H : PhysicalHmsosVolumeStrip n Θ₁ Θ₂ (N*V) => Quotient.mk _ H.1)
    ((N*V)/V) hVF gV hsV'
  have he : (N : ℝ) * (∑' q, gV q) = (V : ℝ) * ∑' q, gD q := by
    have hd := hdc.2
    have hv := hvc.2
    simp only [Nat.mul_div_cancel_left _ hN,Nat.mul_div_cancel _ hVpos] at hd hv
    have hsum : (∑' H : PhysicalHmsosVolumeStrip n Θ₁ Θ₂ (N*V),
        gD (Quotient.mk _ H.1)) = ∑' H : PhysicalHmsosVolumeStrip n Θ₁ Θ₂ (N*V),
          gV (Quotient.mk _ H.1) := by
      apply tsum_congr
      intro H
      rw [hD,hV]
    rw [hd,hv] at hsum
    exact hsum.symm
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hratio : (∑' q, gV q) = (V : ℝ)/(N : ℝ) * ∑' q, gD q := by
    apply (mul_left_cancel₀ hNne)
    rw [he]
    field_simp
  rw [eV.tsum_eq (fun H => G ⟨H.1,H.2.1⟩),
    eD.tsum_eq (fun p => G p.2.1)] at hratio
  exact hratio

end
end TiltedIsing.Impl.Transfer
