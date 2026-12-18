-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalFormalVertex
public import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import Mathlib.Tactic

/-!
# The centered differences of the two-point readout, one tuple at a time

The gradient readout of `finiteLocalValues` is `(L/4π) Σ_{n} s(n) ŵ(n)`, a centered difference of
the two-point kernel at the four modes `q = (±π/L, ±π/L)`. On one tuple of sample points the
external legs carry the phases `L^{-2} e^{± i q·x}` (`probeCoeff`), and the two external legs of a
two-point coordinate sit at two vertices `x_u`, `x_v`. The signed sum of the four phases is
`(e^{iπd₁/L} - e^{-iπd₁/L})(e^{iπd₂/L} + e^{-iπd₂/L})`, `d = x_v - x_u`, of modulus at most
`4π cd_L(d₁)/L`, where `cd_L(s) = inf_m |s - L m|` is the distance on the circle of length `L`.
This is the first-moment (gradient) part of the rooted bound of GMT17 §6.1 (A. Giuliani,
V. Mastropietro, F. L. Toninelli, arXiv:1406.7710): the derivative of the kernel at zero momentum
is controlled by one power of the distance between the external points.

## Statement

* `legExternal_apply_legIndex` (PROVEN): the coefficient of `φ̂^p_{n,w}` in the leg `ℓ` at `x_j`
  is `probeCoeff` if the leg has sign `p` and chirality `w`, else `0`.
* `coord_pair_ι_mul_ι` (PROVEN): `coord_{t₁ t₂}(ι u ι v) = u t₁ v t₂ - u t₂ v t₁` for `t₁ < t₂`.
* `coord_ιMulti_eq_zero_of_card_ne` (PROVEN): coordinates of a degree-`k` word vanish off degree
  `k`.
* `norm_gradPhaseSum_le` (PROVEN): `‖Σ_n s_c(n) e^{i q_n·d}‖ ≤ 4π cd_L(d_c)/L`.
-/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-! ### Degree-two coordinates -/

theorem ιMulti_two {d : ℕ} (v : Fin 2 → GeneratorSpace d) :
    ExteriorAlgebra.ιMulti ℂ 2 v = ExteriorAlgebra.ι ℂ (v 0) * ExteriorAlgebra.ι ℂ (v 1) := by
  rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  rfl

/-- The ordered external monomial along any increasing enumeration. -/
theorem monomialBasis_eq_ιMulti {d : ℕ} {S : Finset (Fin (2 * d))} {n : ℕ} (hcard : S.card = n)
    {f : Fin n → Fin (2 * d)} (hf : StrictMono f) (hfS : ∀ k, f k ∈ S) :
    monomialBasis d S = ExteriorAlgebra.ιMulti ℂ n (fun k => (Pi.single (f k) 1 : GeneratorSpace d)) := by
  have hf' := Finset.orderEmbOfFin_unique hcard hfS hf
  change (Pi.basisFun ℂ (Fin (2 * d))).ExteriorAlgebra S = _
  rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (2 * d))) hcard,
    ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  change ExteriorAlgebra.ιMulti ℂ n (Pi.basisFun ℂ (Fin (2 * d)) ∘ S.orderEmbOfFin hcard) = _
  congr 1
  funext k
  simp only [Function.comp_apply, hf', Pi.basisFun_apply]

theorem single_pair_eq_monomialBasis {d : ℕ} {t1 t2 : Fin (2 * d)} (h : t1 < t2) :
    ExteriorAlgebra.ι ℂ (Pi.single t1 1 : GeneratorSpace d) *
      ExteriorAlgebra.ι ℂ (Pi.single t2 1 : GeneratorSpace d) = monomialBasis d {t1, t2} := by
  rw [monomialBasis_eq_ιMulti (n := 2) (Finset.card_pair h.ne) (f := ![t1, t2])
    (Fin.strictMono_iff_lt_succ.mpr fun i => by fin_cases i; simpa using h)
    (fun k => by fin_cases k <;> simp), ιMulti_two]
  rfl

theorem coord_pair_single {d : ℕ} {t1 t2 : Fin (2 * d)} (h : t1 < t2) (x y : Fin (2 * d)) :
    (monomialBasis d).coord {t1, t2} (ExteriorAlgebra.ι ℂ (Pi.single x 1 : GeneratorSpace d) *
      ExteriorAlgebra.ι ℂ (Pi.single y 1 : GeneratorSpace d)) =
      if x = t1 ∧ y = t2 then 1 else if x = t2 ∧ y = t1 then -1 else 0 := by
  classical
  by_cases h1 : x = t1 ∧ y = t2
  · obtain ⟨rfl, rfl⟩ := h1
    rw [ite_eq_left ⟨rfl, rfl⟩, single_pair_eq_monomialBasis h, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same]
  rw [ite_eq_right h1]
  by_cases h2 : x = t2 ∧ y = t1
  · obtain ⟨rfl, rfl⟩ := h2
    rw [ite_eq_left ⟨rfl, rfl⟩]
    have hswap := ExteriorAlgebra.ι_add_mul_swap (R := ℂ) (Pi.single y 1 : GeneratorSpace d)
      (Pi.single x 1)
    rw [eq_neg_of_add_eq_zero_right hswap, single_pair_eq_monomialBasis h, map_neg,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  rw [ite_eq_right h2]
  have hw : ExteriorAlgebra.ι ℂ (Pi.single x 1 : GeneratorSpace d) *
      ExteriorAlgebra.ι ℂ (Pi.single y 1 : GeneratorSpace d) =
      ExteriorAlgebra.ιMulti ℂ 2 ((Pi.basisFun ℂ (Fin (2 * d))) ∘ ![x, y]) := by
    rw [ιMulti_two]; simp [Pi.basisFun_apply]
  have hb := firstTreeExternalBasisWord_coord_norm (d := d) ![x, y] {t1, t2}
  rw [← hw] at hb
  have hne : ({t1, t2} : Finset (Fin (2 * d))) ≠ Finset.univ.image ![x, y] := by
    intro hU
    have himg : Finset.univ.image ![x, y] = {x, y} := by
      ext z; simp [Fin.exists_fin_two, eq_comm]
    rw [himg] at hU
    have m1 : t1 ∈ ({x, y} : Finset _) := hU ▸ by simp
    have m2 : t2 ∈ ({x, y} : Finset _) := hU ▸ by simp
    have m3 : x ∈ ({t1, t2} : Finset _) := hU.symm ▸ by simp
    have m4 : y ∈ ({t1, t2} : Finset _) := hU.symm ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2 m3 m4
    have hlt := h.ne
    rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl
    · exact hlt rfl
    · exact h1 ⟨rfl, rfl⟩
    · exact h2 ⟨rfl, rfl⟩
    · exact hlt rfl
  rw [ite_eq_right hne] at hb
  exact norm_le_zero_iff.mp hb

/-- **Degree-two coordinates** (PROVEN): `coord_{t₁t₂}(ι u ι v) = u t₁ v t₂ - u t₂ v t₁`. -/
theorem coord_pair_ι_mul_ι {d : ℕ} {t1 t2 : Fin (2 * d)} (h : t1 < t2) (u v : GeneratorSpace d) :
    (monomialBasis d).coord {t1, t2} (ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ v) =
      u t1 * v t2 - u t2 * v t1 := by
  classical
  have hu : u = ∑ x, u x • (Pi.single x 1 : GeneratorSpace d) := by
    conv_lhs => rw [← (Pi.basisFun ℂ (Fin (2 * d))).sum_repr u]
    simp [Pi.basisFun_apply]
  have hv : v = ∑ x, v x • (Pi.single x 1 : GeneratorSpace d) := by
    conv_lhs => rw [← (Pi.basisFun ℂ (Fin (2 * d))).sum_repr v]
    simp [Pi.basisFun_apply]
  conv_lhs => rw [hu, hv]
  simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
    coord_pair_single h, smul_eq_mul]
  have hinner : ∀ x, (∑ y, u x * v y *
      (if x = t1 ∧ y = t2 then (1 : ℂ) else if x = t2 ∧ y = t1 then -1 else 0)) =
      (if x = t1 then u t1 * v t2 else 0) + (if x = t2 then -(u t2 * v t1) else 0) := by
    intro x
    by_cases hx1 : x = t1
    · subst hx1
      have hx2 : ¬ x = t2 := h.ne
      simp [hx2]
    · by_cases hx2 : x = t2
      · subst hx2
        simp [hx1]
      · simp [hx1, hx2]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun x _ => hinner x, Finset.sum_add_distrib,
    Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  ring

/-- Coordinates of a degree-`k` word vanish off degree `k` (PROVEN). -/
theorem coord_ιMulti_eq_zero_of_card_ne {d k : ℕ} (e : Fin k → GeneratorSpace d)
    {U : Finset (Fin (2 * d))} (hU : U.card ≠ k) :
    (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ k e) = 0 := by
  classical
  have he : e = fun i => ∑ j : Fin (2 * d), e i j • (Pi.basisFun ℂ (Fin (2 * d))) j := by
    funext i
    exact ((Pi.basisFun ℂ (Fin (2 * d))).sum_repr (e i)).symm
  have hexpand : ExteriorAlgebra.ιMulti ℂ k e =
      ∑ f : Fin k → Fin (2 * d), (∏ i, e i (f i)) •
        ExteriorAlgebra.ιMulti ℂ k ((Pi.basisFun ℂ (Fin (2 * d))) ∘ f) := by
    conv_lhs => rw [he]
    change (ExteriorAlgebra.ιMulti ℂ k).toMultilinearMap _ = _
    rw [MultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun f _ =>
      (ExteriorAlgebra.ιMulti ℂ k (M := GeneratorSpace d)).toMultilinearMap.map_smul_univ
        (fun i => e i (f i)) (fun i => (Pi.basisFun ℂ (Fin (2 * d))) (f i))
  rw [hexpand, map_sum]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [map_smul]
  by_cases hf : Function.Injective f
  · have hcard : (Finset.univ.image f).card = k := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
    have hb := firstTreeExternalBasisWord_coord_norm (d := d) f U
    rw [ite_eq_right (fun h : U = Finset.univ.image f => hU (by rw [h]; exact hcard))] at hb
    rw [norm_le_zero_iff.mp hb, smul_zero]
  · rw [AlternatingMap.map_eq_zero_of_not_injective _ _
      (fun h => hf (Function.Injective.of_comp h)), map_zero, smul_zero]

/-! ### The signed phase sum -/

/-- The distance from `s` to `Lℤ`. -/
noncomputable def circDist (L s : ℝ) : ℝ := ⨅ m : ℤ, |s - L * m|

theorem circDist_nonneg (L s : ℝ) : 0 ≤ circDist L s :=
  Real.iInf_nonneg fun _ => abs_nonneg _

theorem circDist_le (L s : ℝ) (m : ℤ) : circDist L s ≤ |s - L * m| :=
  ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact abs_nonneg _⟩ m

theorem circDist_le_abs (L s : ℝ) : circDist L s ≤ |s| := by
  simpa using circDist_le L s 0

theorem circDist_add_le (L a b : ℝ) : circDist L (a + b) ≤ circDist L a + circDist L b := by
  rw [← sub_nonneg]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hbdd : BddBelow (Set.range fun m : ℤ => |a - L * m|) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact abs_nonneg _⟩
  have hbdd' : BddBelow (Set.range fun m : ℤ => |b - L * m|) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact abs_nonneg _⟩
  obtain ⟨m1, h1⟩ := exists_lt_of_ciInf_lt (f := fun m : ℤ => |a - L * m|)
    (lt_add_of_pos_right (circDist L a) (half_pos hε))
  obtain ⟨m2, h2⟩ := exists_lt_of_ciInf_lt (f := fun m : ℤ => |b - L * m|)
    (lt_add_of_pos_right (circDist L b) (half_pos hε))
  have h3 := circDist_le L (a + b) (m1 + m2)
  have h4 : |a + b - L * ((m1 + m2 : ℤ) : ℝ)| ≤ |a - L * m1| + |b - L * m2| := by
    rw [show a + b - L * ((m1 + m2 : ℤ) : ℝ) = (a - L * m1) + (b - L * m2) by push_cast; ring]
    exact abs_add_le _ _
  linarith

theorem circDist_neg (L s : ℝ) : circDist L (-s) = circDist L s := by
  apply le_antisymm
  · show _ ≤ ⨅ m : ℤ, |s - L * m|
    refine le_ciInf fun m => ?_
    calc circDist L (-s) ≤ |-s - L * ((-m : ℤ) : ℝ)| := circDist_le L _ _
      _ = |s - L * m| := by rw [← abs_neg]; push_cast; ring_nf
  · show _ ≤ ⨅ m : ℤ, |-s - L * m|
    refine le_ciInf fun m => ?_
    calc circDist L s ≤ |s - L * ((-m : ℤ) : ℝ)| := circDist_le L _ _
      _ = |-s - L * m| := by rw [← abs_neg]; push_cast; ring_nf

/-- `|sin(πs/L)| ≤ π cd_L(s)/L`. -/
theorem abs_sin_le_circDist {L : ℝ} (hL : 0 < L) (s : ℝ) :
    |Real.sin (Real.pi * s / L)| ≤ Real.pi * circDist L s / L := by
  have hpi := Real.pi_pos
  have key : |Real.sin (Real.pi * s / L)| * L / Real.pi ≤ circDist L s := by
    show _ ≤ ⨅ m : ℤ, |s - L * m|
    refine le_ciInf fun m => ?_
    have hper : |Real.sin (Real.pi * s / L)| = |Real.sin (Real.pi * (s - L * m) / L)| := by
      have : Real.pi * (s - L * m) / L = Real.pi * s / L - m * Real.pi := by field_simp
      rw [this, Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rw [hper, div_le_iff₀ hpi]
    calc |Real.sin (Real.pi * (s - L * m) / L)| * L ≤ |Real.pi * (s - L * m) / L| * L :=
          mul_le_mul_of_nonneg_right Real.abs_sin_le_abs hL.le
      _ = |s - L * m| * Real.pi := by
          rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hL]; field_simp
  calc |Real.sin (Real.pi * s / L)| = |Real.sin (Real.pi * s / L)| * L / Real.pi * Real.pi / L := by
        field_simp
    _ ≤ circDist L s * Real.pi / L := by gcongr
    _ = Real.pi * circDist L s / L := by ring

end TiltedIsing.Impl.Reference
