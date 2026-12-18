-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalSosStrip

/-! # The SOS common-volume-strip ratio.
The diagonal strip is defined on
all periodic SOS heights, before disintegration into matching fibers.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
noncomputable section
open scoped Classical BigOperators

/-- Unrooted periodic SOS heights. -/
abbrev PhysicalSosHeightClass (n Θ₁ Θ₂ : ℕ+) := {S // S ∈ fGamma n Θ₁ Θ₂}

/-- Boltzmann weight on the unrooted period class. -/
def physicalSosHeightWeight (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosHeightClass n Θ₁ Θ₂) : ℝ :=
  Real.exp (-β * (physicalHmsosExcessEnergy n Θ₁ Θ₂ S.1 : ℝ))

/-- All SOS heights in the canonical diagonal volume strip. -/
abbrev PhysicalSosDiagonalStrip (n Θ₁ Θ₂ : ℕ+) :=
  ChargeWindow (fun S : PhysicalSosHeightClass n Θ₁ Θ₂ => physicalHmsosVolume n S.1)
    (((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ) : ℤ)

/-- The complete diagonal SOS weight before disintegration. -/
def physicalSosDiagonalPartition (β : ℝ) (n Θ₁ Θ₂ : ℕ+) : ℝ :=
  ∑' S : PhysicalSosDiagonalStrip n Θ₁ Θ₂, physicalSosHeightWeight β S.1

/-- Common translation on the unrestricted SOS carrier. -/
def physicalSosHeightAction {n Θ₁ Θ₂ : ℕ+} (v : ℤ × ℤ × ℤ)
    (S : PhysicalSosHeightClass n Θ₁ Θ₂) : PhysicalSosHeightClass n Θ₁ Θ₂ :=
  ⟨physicalHmsosTranslate v S.1, physicalSosTranslate_mem n Θ₁ Θ₂ S.1 S.2 v⟩

/-- Composition of common translations. -/
theorem physicalSosHeightAction_comp {n Θ₁ Θ₂ : ℕ+} (v w : ℤ × ℤ × ℤ)
    (S : PhysicalSosHeightClass n Θ₁ Θ₂) :
    physicalSosHeightAction v (physicalSosHeightAction w S) =
      physicalSosHeightAction (v+w) S := by
  apply Subtype.ext
  funext x
  change S.1 (x.1-v.1-w.1,x.2-v.2.1-w.2.1)+w.2.2+v.2.2 =
    S.1 (x.1-(v+w).1,x.2-(v+w).2.1)+(v+w).2.2
  have hx : (x.1-v.1-w.1,x.2-v.2.1-w.2.1) =
      (x.1-(v+w).1,x.2-(v+w).2.1) := by
    ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring
  rw [hx]
  simp only [Prod.snd_add]
  ring

@[simp] theorem physicalSosHeightAction_zero {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosHeightClass n Θ₁ Θ₂) : physicalSosHeightAction 0 S = S := by
  apply Subtype.ext
  funext x
  simp [physicalSosHeightAction,physicalHmsosTranslate]

/-- Actual Boltzmann weights are invariant under all common translations. -/
theorem physicalSosHeightWeight_action (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (v : ℤ × ℤ × ℤ) (S : PhysicalSosHeightClass n Θ₁ Θ₂) :
    physicalSosHeightWeight β (physicalSosHeightAction v S) =
      physicalSosHeightWeight β S := by
  unfold physicalSosHeightWeight
  rw [show (physicalSosHeightAction v S).1 = physicalHmsosTranslate v S.1 from rfl,
    physicalSosExcessEnergy_translate n Θ₁ Θ₂ S.1 S.2 v]

/-- The vertical fundamental volume strip is in bijection with physical roots. -/
def physicalSosVerticalWindowEquiv (n Θ₁ Θ₂ : ℕ+) :
    ChargeWindow (fun S : PhysicalSosHeightClass n Θ₁ Θ₂ => physicalHmsosVolume n S.1)
      (((n : ℕ) : ℤ)^2) ≃ PhysicalSosRoot n Θ₁ Θ₂ := by
  let d : ℤ := ((n : ℕ) : ℤ)^2
  have hd : 0 < d := by dsimp [d]; positivity
  let a := fun k : ℤ => physicalSosHeightAction (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) (0,0,k)
  let V := fun S : PhysicalSosHeightClass n Θ₁ Θ₂ => physicalHmsosVolume n S.1
  have hv (k : ℤ) (S : PhysicalSosHeightClass n Θ₁ Θ₂) : V (a k S) = V S + d*k := by
    have h := physicalSosVolume_translate n Θ₁ Θ₂ S.1 S.2 (0,0,k)
    change physicalHmsosVolume n (physicalHmsosTranslate (0,0,k) S.1) - _ = _ at h
    dsimp [V,a,physicalSosHeightAction,d]
    simp only [mul_zero,zero_add] at h
    linarith
  let root : PhysicalSosHeightClass n Θ₁ Θ₂ → PhysicalSosRoot n Θ₁ Θ₂ := fun S =>
    ⟨(a (-S.1 0) S).1, by
      change S.1 ((0 : ℤ × ℤ).1 - 0, (0 : ℤ × ℤ).2 - 0) + -S.1 0 = 0
      change S.1 (0,0) + -S.1 (0,0) = 0
      omega,
      (a (-S.1 0) S).2⟩
  let lift : PhysicalSosRoot n Θ₁ Θ₂ → PhysicalSosHeightClass n Θ₁ Θ₂ :=
    fun S => ⟨S.1, S.2.2⟩
  have hlift (S : PhysicalSosRoot n Θ₁ Θ₂) : (lift S).1 = S.1 := rfl
  have hcomp (k l S) : a k (a l S) = a (k+l) S := by
    simpa [a] using physicalSosHeightAction_comp (0,0,k) (0,0,l) S
  have hzero (S) : a 0 S = S := physicalSosHeightAction_zero S
  refine {
    toFun := fun S => root S.1
    invFun := fun S => ⟨a (-(V (lift S) / d)) (lift S), ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · change 0 ≤ V (a _ (lift S)) ∧ V (a _ (lift S)) < d
    rw [hv]
    have h := Int.emod_add_mul_ediv (V (lift S)) d
    have h0 := Int.emod_nonneg (V (lift S)) hd.ne'
    have h1 := Int.emod_lt_of_pos (V (lift S)) hd
    constructor <;> nlinarith
  · intro S
    apply Subtype.ext
    change a (-(V (lift (root S.1)) / d)) (lift (root S.1)) = S.1
    have hr : lift (root S.1) = a (-S.1.1 0) S.1 := rfl
    rw [hr,hv]
    have hdiv : (V S.1 + d*(-S.1.1 0))/d = -S.1.1 0 := by
      rw [Int.add_mul_ediv_left _ _ hd.ne', Int.ediv_eq_zero_of_lt S.2.1 S.2.2]
      omega
    rw [hdiv,neg_neg,hcomp,add_neg_cancel,hzero]
  · intro S
    apply Subtype.ext
    funext x
    change S.1 (x.1-0-0,x.2-0-0) + _ + -(S.1 (0-0,0-0) + _) = S.1 x
    have hz : S.1 (0,0) = 0 := S.2.1
    simp [hz]

/-- Summability and weight identity on the fundamental vertical strip. -/
theorem physicalSosVerticalWindow_weightSum (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    Summable (fun S : ChargeWindow
      (fun S : PhysicalSosHeightClass n Θ₁ Θ₂ => physicalHmsosVolume n S.1)
      (((n : ℕ) : ℤ)^2) => physicalSosHeightWeight β S.1) ∧
    (∑' S : ChargeWindow
      (fun S : PhysicalSosHeightClass n Θ₁ Θ₂ => physicalHmsosVolume n S.1)
      (((n : ℕ) : ℤ)^2), physicalSosHeightWeight β S.1) = physicalSosAtomPartition β n Θ₁ Θ₂ := by
  let V := fun S : PhysicalSosHeightClass n Θ₁ Θ₂ => physicalHmsosVolume n S.1
  let w := fun S : PhysicalSosHeightClass n Θ₁ Θ₂ => physicalSosHeightWeight β S
  let e := physicalSosVerticalWindowEquiv n Θ₁ Θ₂
  have hew (S : ChargeWindow V (((n : ℕ) : ℤ)^2)) :
      physicalSosAtomWeight β n Θ₁ Θ₂ (e S) = w S.1 := by
    change Real.exp (-β * (physicalHmsosExcessEnergy n Θ₁ Θ₂
      (fun x => S.1.1 x-S.1.1 0) : ℝ)) = _
    have he : (fun x => S.1.1 x-S.1.1 0) =
        physicalHmsosTranslate (0,0,-S.1.1 0) S.1.1 := by
      funext x; simp [physicalHmsosTranslate,sub_eq_add_neg]
    rw [he,physicalSosExcessEnergy_translate n Θ₁ Θ₂ S.1.1 S.1.2]
    rfl
  have hsv : Summable (fun S : ChargeWindow V (((n : ℕ) : ℤ)^2) => w S.1) :=
    ((physicalSos_partition_summable β hβ n Θ₁ Θ₂).comp_injective e.injective).congr hew
  have hsumv : (∑' S : ChargeWindow V (((n : ℕ) : ℤ)^2), w S.1) =
      physicalSosAtomPartition β n Θ₁ Θ₂ := by
    unfold physicalSosAtomPartition
    rw [← e.tsum_eq (physicalSosAtomWeight β n Θ₁ Θ₂)]
    exact tsum_congr (fun S => (hew S).symm)
  exact ⟨hsv,hsumv⟩

/-- The strip comparison for the actual SOS partition: the ratio is `n²/N₀`.
This is the common-strip part; the matching-fiber
identification is provided separately. -/
theorem physicalSos_strip_ratio (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    Summable (fun S : PhysicalSosDiagonalStrip n Θ₁ Θ₂ => physicalSosHeightWeight β S.1) ∧
    physicalSosAtomPartition β n Θ₁ Θ₂ =
      (((n : ℕ) : ℝ)^2 / ((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ)) *
        physicalSosDiagonalPartition β n Θ₁ Θ₂ := by
  let V := fun S : PhysicalSosHeightClass n Θ₁ Θ₂ => physicalHmsosVolume n S.1
  let w := fun S : PhysicalSosHeightClass n Θ₁ Θ₂ => physicalSosHeightWeight β S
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
  have h0v (S) : av 0 S = S := physicalSosHeightAction_zero S
  have h0d (S) : ad 0 S = S := physicalSosHeightAction_zero S
  have hwv (k S) : w (av k S) = w S := physicalSosHeightWeight_action β _ S
  have hwd (k S) : w (ad k S) = w S := physicalSosHeightWeight_action β _ S
  have hpos (S) : 0 ≤ w S := (Real.exp_pos _).le
  have hsv : Summable (fun S : ChargeWindow V (v : ℤ) => w S.1) := by
    rw [show (v : ℤ) = ((n : ℕ) : ℤ)^2 from Nat.cast_pow _ _]
    exact (physicalSosVerticalWindow_weightSum β hβ n Θ₁ Θ₂).1
  have hsumv : (∑' S : ChargeWindow V (v : ℤ), w S.1) = physicalSosAtomPartition β n Θ₁ Θ₂ := by
    rw [show (v : ℤ) = ((n : ℕ) : ℤ)^2 from Nat.cast_pow _ _]
    exact (physicalSosVerticalWindow_weightSum β hβ n Θ₁ Θ₂).2
  have hsd := chargeWindow_summable_other V av v d hv hd hVv hav h0v w hwv hpos hsv
  have hratio := chargeWindow_compare V av ad v d hv hd hVv hVd hav had h0v h0d w hwv hwd hsv hsd
  refine ⟨hsd, ?_⟩
  rw [hsumv] at hratio
  simpa only [v,d,Nat.cast_pow,physicalSosDiagonalPartition,
    PhysicalSosDiagonalStrip,Nat.cast_mul,Nat.cast_add,V,w] using hratio

end
end TiltedIsing.Impl.Transfer
