-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusProbe
import all TiltedIsing.Impl.Reference.SelectedCenteredPairArea
import TiltedIsing.Impl.RG.ReferenceUVRetainedAlternation
import Mathlib.Tactic

/-! # Translation characters of the finite retained coordinates -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The finite translation character of each native retained generator. -/
@[expose] noncomputable def nativeCenteredRetainedTranslation (c L T : ℝ)
    (z : ℝ × ℝ) (i : Fin (4*irDim c L)) : ℂ :=
  if h : i.val / 2 < irDim c L then
    let k := ((irEquiv c L).symm ⟨i.val / 2,h⟩).1.val
    Complex.exp (referenceDensityTorusRawFourierPhase T k (if i.val % 2 = 0 then z else -z))
  else 1

private theorem nativeCenteredRetainedTranslation_phiIdx (c L T : ℝ)
    (z : ℝ × ℝ) (i : Fin (irDim c L)) (p : Bool) :
    nativeCenteredRetainedTranslation c L T z (phiIdx i p) =
      Complex.exp (referenceDensityTorusRawFourierPhase T ((irEquiv c L).symm i).1.val
        (if p then -z else z)) := by
  have hd : (phiIdx i p).val / 2 = i.val := by
    cases p <;> simp [phiIdx] <;> omega
  have hm : ((phiIdx i p).val % 2 = 0) ↔ p = false := by
    cases p <;> simp [phiIdx] <;> omega
  unfold nativeCenteredRetainedTranslation
  have hp : (phiIdx i p).val / 2 < irDim c L := hd.trans_lt i.isLt
  have hi : (⟨(phiIdx i p).val / 2, hp⟩ : Fin (irDim c L)) = i := Fin.ext hd
  rw [dite_eq_left hp, hi]
  cases p <;> simp [hm]

private theorem diagGen_single_scale {m : ℕ} (character : Fin (4*m) → ℂ) (i : Fin (4*m)) :
    diagGen character (Pi.single i 1) = character i • Pi.single i (1 : ℂ) := by
  let v : Gen m := Pi.single i 1
  funext j
  change character j * v j = character i * v j
  by_cases hj : j = i <;> simp [v, hj, Pi.single_apply]

/-- Translating all restored probes multiplies the exterior coordinate
by the product of its own finite field characters. -/
theorem nativeCenteredRetainedRead_coord_translate (c L T : ℝ) (a : ℂ)
    (u : Finset (Fin (4*irDim c L))) (n : ℕ) (β : Fin n → Bool × Bool)
    (y : Fin n → ℝ × ℝ) (z : ℝ × ℝ) :
    let test := nativeCenteredRetainedRead c L T a ((basis _).coord u) n β
    test (fun l => y l + z) =
      (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) * test y := by
  classical
  intro test
  let character := nativeCenteredRetainedTranslation c L T z
  have hprobe (b : Bool × Bool) (x : ℝ × ℝ) :
      packet7C3RetainedPositionProbe c L T a b (x+z) =
        diagGen character (packet7C3RetainedPositionProbe c L T a b x) := by
    unfold packet7C3RetainedPositionProbe
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [map_smul, diagGen_single_scale, smul_smul, character,
      nativeCenteredRetainedTranslation_phiIdx, Equiv.symm_apply_apply]
    by_cases hb : decide (p.2 = 1) = b.1
    · simp only [ite_eq_left hb]
      have hsign : (if b.2 then x+z else -(x+z)) =
          (if b.2 then x else -x) + (if !b.2 then -z else z) := by
        cases h : b.2 <;> simp [h, add_comm]
      have hphase (x y : ℝ × ℝ) :
          referenceDensityTorusRawFourierPhase T p.1.val (x+y) =
            referenceDensityTorusRawFourierPhase T p.1.val x +
              referenceDensityTorusRawFourierPhase T p.1.val y := by
        simp only [referenceDensityTorusRawFourierPhase, Prod.fst_add, Prod.snd_add]
        push_cast
        ring
      rw [hsign, hphase, Complex.exp_add]
      exact congrArg (fun v : ℂ => v • (Pi.single (phiIdx (irEquiv c L p) (!b.2)) 1 : Gen _))
        (by ring)
    · simp only [ite_eq_right hb, zero_mul]
  unfold test nativeCenteredRetainedRead
  simp_rw [hprobe]
  rw [show ExteriorAlgebra.ιMulti ℂ n (fun l =>
      diagGen character (packet7C3RetainedPositionProbe c L T a (β l) (y l))) =
      torus character (ExteriorAlgebra.ιMulti ℂ n (fun l =>
        packet7C3RetainedPositionProbe c L T a (β l) (y l))) by
    rw [torus, ExteriorAlgebra.map_apply_ιMulti]
    rfl]
  exact repr_torus character _ u

/-- Every momentum-neutral exterior coordinate defines a translation
invariant readout of the retained word. -/
theorem nativeCenteredRetainedRead_coord_translate_of_neutral (c L T : ℝ) (a : ℂ)
    (u : Finset (Fin (4*irDim c L)))
    (hu : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    (n : ℕ) (β : Fin n → Bool × Bool) (y : Fin n → ℝ × ℝ) (z : ℝ × ℝ) :
    let test := nativeCenteredRetainedRead c L T a ((basis _).coord u) n β
    test (fun l => y l + z) = test y := by
  intro test
  exact (nativeCenteredRetainedRead_coord_translate c L T a u n β y z).trans
    (by rw [hu z, one_mul])

private theorem retainedTestMatrix_det_norm_le {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (B : ℝ) (hM : ∀ i j, ‖M i j‖ ≤ B) :
    ‖M.det‖ ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * B ^ n := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), B ^ n := by
      refine Finset.sum_le_sum fun σ _ => ?_
      have hσ : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
        rcases Int.isUnit_iff.mp (Equiv.Perm.sign σ).isUnit with h | h <;> simp [h]
      simp only [norm_mul, hσ, norm_prod, one_mul]
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        Finset.prod_le_prod₀ (s := Finset.univ)
          (fun i _ => norm_nonneg (M (σ i) i)) (fun i _ => hM (σ i) i)
    _ = _ := by simp [nsmul_eq_mul]

private theorem retainedProbe_norm_apply_le (c L T : ℝ) (a : ℂ) (β : Bool × Bool)
    (y : ℝ × ℝ) (k : Fin (4*irDim c L)) :
    ‖packet7C3RetainedPositionProbe c L T a β y k‖ ≤ ‖a⁻¹‖ * ((T^2)⁻¹) := by
  by_cases hk : k.val < 2*irDim c L
  · let p : Fin (irDim c L) := ⟨k.val/2, by omega⟩
    let q : Bool := decide (k.val % 2 = 1)
    have he : phiIdx p q = k := by
      apply Fin.ext
      by_cases h : k.val % 2 = 1 <;> simp [phiIdx, q, p, h] <;> omega
    rw [← he]
    exact retainedProbe_coordinate_norm_le c L T a β y p q
  · have hz (p : IRPair c L) : phiIdx (irEquiv c L p) (!β.2) ≠ k := by
      intro he
      have h := congrArg (fun i : Fin (4*irDim c L) => i.val) he
      have hlt := (irEquiv c L p).isLt
      simp only [phiIdx] at h
      split_ifs at h <;> omega
    have hr : packet7C3RetainedPositionProbe c L T a β y k = 0 := by
      simp only [packet7C3RetainedPositionProbe, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_eq_of_ne (Ne.symm (hz _)), mul_zero, Finset.sum_const_zero]
    rw [hr, norm_zero]
    positivity

private theorem retainedProbe_coord_eq_det {l d : ℕ} (hl : 2*d = l)
    (u : Finset (Fin l)) (Z : Matrix (Fin u.card) (Fin u.card) ℂ) :
    ((Pi.basisFun ℂ (Fin l)).ExteriorAlgebra.coord u)
      (ExteriorAlgebra.ιMulti ℂ u.card (fun i => ∑ j,
        Z i j • (Pi.basisFun ℂ (Fin l)) (u.orderEmbOfFin rfl j))) = Z.det := by
  subst l
  exact referenceUV_retainedProbe_coord_eq_det u Z

/-- The natural area scaling of an exterior coordinate of a retained
word has the expected degree bound, uniform in the finite period and
the chosen mesh modes. -/
theorem nativeCenteredRetainedRead_coord_area_le
    (c L T : ℝ) (hT : 0 < T) (a : ℂ) (u : Finset (Fin (4*irDim c L)))
    (β : Fin u.card → Bool × Bool) (y : Fin u.card → ℝ × ℝ) :
    (T^2)^u.card * ‖nativeCenteredRetainedRead c L T a ((basis _).coord u) u.card β y‖ ≤
      (u.card.factorial : ℝ) * ‖a⁻¹‖^u.card := by
  classical
  let m := irDim c L
  let b := Pi.basisFun ℂ (Fin (4*m))
  let W l := packet7C3RetainedPositionProbe c L T a (β l) (y l)
  let Z : Matrix (Fin u.card) (Fin u.card) ℂ := Matrix.of fun i j => W i (u.orderEmbOfFin rfl j)
  let f (l : Fin (4*m)) : ℂ := if l ∈ u then 1 else 0
  have htorus (Y : Alg m) : (basis m).coord u (torus f Y) = (basis m).coord u Y := by
    change (basis m).repr (torus f Y) u = _
    rw [repr_torus, Finset.prod_eq_one (fun l hl => ite_eq_left hl), one_mul, Module.Basis.coord_apply]
  have hmask (v : Gen m) :
      diagGen f v = ∑ j : Fin u.card, v (u.orderEmbOfFin rfl j) • b (u.orderEmbOfFin rfl j) := by
    have hdiag (i : Fin (4*m)) : diagGen f (b i) = f i • b i := by
      simpa only [b, Pi.basisFun_apply] using diagGen_single_scale f i
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, hdiag, smul_smul]
    have hsum : ∑ i, ((b.repr v) i * f i) • b i = ∑ i ∈ u, v i • b i := by
      simp only [f, b, Pi.basisFun_repr, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rfl
    rw [hsum, ← Finset.sum_coe_sort u]
    exact Fintype.sum_equiv (u.orderIsoOfFin rfl).toEquiv _ _ (fun _ => rfl) |>.symm
  have hdet : nativeCenteredRetainedRead c L T a ((basis m).coord u) u.card β y = Z.det := by
    rw [nativeCenteredRetainedRead, ← htorus, torus, ExteriorAlgebra.map_apply_ιMulti]
    change ((Pi.basisFun ℂ (Fin (4*m))).ExteriorAlgebra.coord u)
      (ExteriorAlgebra.ιMulti ℂ u.card (fun l => diagGen f (W l))) = _
    simp_rw [hmask]
    exact retainedProbe_coord_eq_det (d := 2*m) (by omega) u Z
  let B := ‖a⁻¹‖ * (T^2)⁻¹
  have hZ (i j : Fin u.card) : ‖Z i j‖ ≤ B :=
    retainedProbe_norm_apply_le c L T a (β i) (y i) (u.orderEmbOfFin rfl j)
  rw [hdet]
  refine (mul_le_mul_of_nonneg_left (retainedTestMatrix_det_norm_le Z B hZ) (by positivity)).trans_eq ?_
  rw [Fintype.card_perm, Fintype.card_fin]
  dsimp only [B]
  rw [mul_pow]
  calc
    _ = (u.card.factorial : ℝ) * ‖a⁻¹‖^u.card * ((T^2)^u.card * ((T^2)⁻¹)^u.card) := by ring
    _ = _ := by rw [← mul_pow, mul_inv_cancel₀ (by positivity : T^2 ≠ 0), one_pow, mul_one]

end TiltedIsing.Impl.Reference.Packet7R1
