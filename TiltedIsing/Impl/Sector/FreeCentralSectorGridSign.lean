-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorSignedGrid

/-! # Real signs of the four free Fourier products -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical ComplexConjugate

noncomputable section

private theorem prod_eq_prod_norm_of_conj_involution {ι : Type*} (s : Finset ι)
    (f : ι → ℂ) (g : ι → ι) (hg : Function.Involutive g) (hmem : ∀ x ∈ s, g x ∈ s)
    (hconj : ∀ x ∈ s, f (g x) = conj (f x))
    (hfixed : ∀ x ∈ s, g x = x → f x = (‖f x‖ : ℂ)) :
    (∏ x ∈ s, f x) = ((∏ x ∈ s, ‖f x‖) : ℂ) := by
  by_cases hz : ∃ x ∈ s, f x = 0
  · obtain ⟨x, hx, hzero⟩ := hz
    rw [Finset.prod_eq_zero hx hzero,
      Finset.prod_eq_zero (f := fun i => (‖f i‖ : ℂ)) hx (by simp [hzero])]
  have hne (x : ι) (hx : x ∈ s) : (‖f x‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr (fun h => hz ⟨x, hx, h⟩)
  let q (x : ι) := f x / (‖f x‖ : ℂ)
  have hq : ∏ x ∈ s, q x = 1 := by
    apply Finset.prod_involution (fun x _ => g x)
    · intro x hx
      dsimp [q]
      rw [hconj x hx, Complex.norm_conj, div_mul_div_comm, Complex.mul_conj',
        ← pow_two, div_self (pow_ne_zero _ (hne x hx))]
    · intro x hx hn hf
      exact hn (by dsimp [q]; nth_rw 1 [hfixed x hx hf]; exact div_self (hne x hx))
    · exact hmem
    · exact fun x _ => hg x
  calc
    _ = ∏ x ∈ s, q x * (‖f x‖ : ℂ) := by
      refine Finset.prod_congr rfl fun x hx => ?_
      exact (div_mul_cancel₀ _ (hne x hx)).symm
    _ = _ := by rw [Finset.prod_mul_distrib, hq, one_mul]

/-- An inversion-fixed circle character has value one or minus one. -/
theorem freeSectorCircle_inv_eq_self_cases (z : Circle) (hz : z⁻¹ = z) :
    z = 1 ∨ z = -1 := by
  have hs : z ^ 2 = 1 := by
    calc
      z ^ 2 = z * z⁻¹ := by rw [hz, pow_two]
      _ = 1 := mul_inv_cancel z
  have hc : (z : ℂ) ^ 2 = 1 := by simpa only [Circle.coe_pow, Circle.coe_one] using congrArg (fun y : Circle => (y : ℂ)) hs
  rcases sq_eq_one_iff.mp hc with h | h
  · exact Or.inl (Circle.coe_eq_one.mp h)
  · exact Or.inr (Circle.coe_injective (by simpa using h))

/-- The period twist containing the real momentum `(-1,-1)`. In the
strict liquid region it is the only parity character with a nonpositive
signed determinant, with equality allowed at the singular phase. -/
def freeSectorNegativeTwist (T : RGTorusShape) : Circle × Circle :=
  freeSectorPeriodCharacter T ((-1 : Circle), (-1 : Circle))

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. At every order-two boundary
character, the sign of the Fourier product is given by its membership
test for the real mode `(-1,-1)`. The two nonconstant weights are
positive and satisfy the strict liquid triangle with constant weight
one. Conjugate nonreal modes make nonnegative contributions. The
identity also holds when the product vanishes. -/
theorem freeSectorParityGridProduct_eq_sign_mul_norm (T : RGTorusShape)
    (θ : Circle × Circle) (hθ : θ⁻¹ = θ) {b c : ℝ}
    (hb : 0 < b) (hc : 0 < c) (ha_lt : 1 < b + c)
    (hb_lt : b < 1 + c) (hc_lt : c < 1 + b) :
    let P := ∏ z ∈ freeSectorCharacterGrid T θ,
      freeSectorWeightedGridSymbol ![1, (b : ℂ), (c : ℂ)] z
    P = (if θ = freeSectorNegativeTwist T then -1 else 1) * (‖P‖ : ℂ) := by
  let u : Circle × Circle := (-1, -1)
  let f := freeSectorWeightedGridSymbol ![1, (b : ℂ), (c : ℂ)]
  let S := freeSectorCharacterGrid T θ
  have hu : u⁻¹ = u := by
    apply Prod.ext <;> apply Circle.coe_injective <;>
      change (((-1 : Circle)⁻¹ : Circle) : ℂ) = ((-1 : Circle) : ℂ) <;> simp
  have hS (z : Circle × Circle) (hz : z ∈ S) : z⁻¹ ∈ S := by
    have h := mem_freeSectorCharacterGrid.mp hz
    rw [← freeSectorPeriodHom_apply] at h
    exact mem_freeSectorCharacterGrid.mpr (by rw [← freeSectorPeriodHom_apply, map_inv, h, hθ])
  have hconj (z : Circle × Circle) : f z⁻¹ = conj (f z) := by
    change (1 : ℂ) + b * ((z.1⁻¹ : Circle) : ℂ) + c * ((z.2⁻¹ : Circle) : ℂ) =
      conj (1 + b * (z.1 : ℂ) + c * (z.2 : ℂ))
    simp only [Circle.coe_inv_eq_conj, map_add, map_one, map_mul, Complex.conj_ofReal]
  have hfixed (z : Circle × Circle) (hz : z⁻¹ = z) (hne : z ≠ u) :
      f z = (‖f z‖ : ℂ) := by
    rcases z with ⟨zx, zy⟩
    have hx : zx⁻¹ = zx := congrArg Prod.fst hz
    have hy : zy⁻¹ = zy := congrArg Prod.snd hz
    rcases freeSectorCircle_inv_eq_self_cases zx hx with rfl | rfl <;>
      rcases freeSectorCircle_inv_eq_self_cases zy hy with rfl | rfl
    · have hpos : 0 ≤ 1 + b + c := by linarith
      have hf : f (1, 1) = ((1 + b + c : ℝ) : ℂ) := by
        simp [f, freeSectorWeightedGridSymbol]
      rw [hf, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
    · have hpos : 0 ≤ 1 + b - c := by linarith
      have hf : f (1, -1) = ((1 + b - c : ℝ) : ℂ) := by
        simp [f, freeSectorWeightedGridSymbol, sub_eq_add_neg]
      rw [hf, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
    · have hpos : 0 ≤ 1 - b + c := by linarith
      have hf : f (-1, 1) = ((1 - b + c : ℝ) : ℂ) := by
        simp [f, freeSectorWeightedGridSymbol, sub_eq_add_neg]
      rw [hf, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
    · exact (hne rfl).elim
  have hbad : f u = -(‖f u‖ : ℂ) := by
    have hneg : 1 - b - c < 0 := by linarith
    have hf : f u = ((1 - b - c : ℝ) : ℂ) := by
      simp [f, u, freeSectorWeightedGridSymbol, sub_eq_add_neg]
    rw [hf, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg, Complex.ofReal_neg, neg_neg]
  have hu_mem : u ∈ S ↔ θ = freeSectorNegativeTwist T :=
    mem_freeSectorCharacterGrid.trans eq_comm
  change (∏ z ∈ S, f z) = (if θ = freeSectorNegativeTwist T then -1 else 1) *
    (‖∏ z ∈ S, f z‖ : ℂ)
  by_cases hneg : u ∈ S
  · have herase (z : Circle × Circle) (hz : z ∈ S.erase u) : z⁻¹ ∈ S.erase u := by
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hz
      refine Finset.mem_erase.mpr ⟨?_, hS z hm⟩
      intro h
      exact hne (by rw [← inv_inv z, h, hu])
    have hprod := prod_eq_prod_norm_of_conj_involution (S.erase u) f Inv.inv inv_inv
      herase (fun z _ => hconj z)
      (fun z hz h => hfixed z h (Finset.mem_erase.mp hz).1)
    rw [ite_eq_left (hu_mem.mp hneg), norm_prod, ← Finset.prod_erase_mul S f hneg,
      ← Finset.prod_erase_mul S (fun z => ‖f z‖) hneg, hprod, hbad, Complex.ofReal_mul]
    simp only [Complex.ofReal_prod, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg (f u))]
    ring
  · have hprod := prod_eq_prod_norm_of_conj_involution S f Inv.inv inv_inv hS
      (fun z _ => hconj z) (fun z hz h => hfixed z h (fun he => hneg (he ▸ hz)))
    rw [ite_eq_right (fun h => hneg (hu_mem.mpr h)), one_mul, norm_prod, hprod, Complex.ofReal_prod]

end

end TiltedIsing.Impl.RG

end
