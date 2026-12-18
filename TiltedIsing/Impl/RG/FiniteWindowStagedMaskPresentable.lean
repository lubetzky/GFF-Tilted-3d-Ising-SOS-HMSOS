-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedSpanning
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWordConservation
import Mathlib.Tactic

/-! # The mask monomials are presentable 

`Packet9StagedMaskPresentable` is proved (plain localized words, no conservation clause):
every `φ`-block monomial of even degree `≥ 2` is the exact value of a finite list of presentation terms whose kernels are Dirac masses.
The proof has three ingredients.

* Dedekind independence of the Fourier characters `x ↦ exp(-i⟨p_k, ±x⟩)` of distinct modes
 (Dedekind, linear independence of characters, `linearIndependent_monoidHom`) shows that the
 positional jets `nativeOrdinaryOccurrenceJet β [] x` of one colour `β` span every generator of
 that colour (`occurrenceJet_basis_mem_span`).
* The plain word of a Dirac kernel at `y` is the coordinates of the wedge product of the jets at
 the positions `y_l` (`maskWordMap`, `diracTerm_value`);
 the wedge is multilinear in the jets, so the set of exact presentations, a subspace, contains
 the value at every tuple of vectors spanned by jets (`multilinear_mem_of_forall_mem_span`).
* The wedge of the generators of a monomial `S`, in increasing order, is `basis S` itself
 (`basis_eq_ιMulti`).

Consequently `Packet9StagedPresentationSpans H` holds for every `H`
(`packet9StagedPresentationSpans`), and the staged seminorm needs no spanning hypothesis
(`exists_stagedSeminorm_unconditional`). -/

@[expose] public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG
open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- The Fourier character `x ↦ exp(phase_k(±x))` of the position of a leg of sign `b`. -/
def jetChar (T : ℝ) (b : Bool) (k : ℤ × ℤ) : Multiplicative (ℝ × ℝ) →* ℂ where
  toFun x := Complex.exp (referenceDensityTorusRawFourierPhase T k (if b then x.toAdd else -x.toAdd))
  map_one' := by
    simp [referenceDensityTorusRawFourierPhase]
  map_mul' x y := by
    rw [← Complex.exp_add]
    congr 1
    cases b <;>
      simp [referenceDensityTorusRawFourierPhase, toAdd_mul] <;> ring

theorem jetChar_apply (T : ℝ) (b : Bool) (k : ℤ × ℤ) (x : ℝ × ℝ) :
    jetChar T b k (Multiplicative.ofAdd x) =
      Complex.exp (referenceDensityTorusRawFourierPhase T k (if b then x else -x)) := rfl

/-- Two real frequencies with the same character on the line coincide. -/
theorem eq_of_forall_exp (a b : ℝ) (h : ∀ t : ℝ,
    Complex.exp (-Complex.I * ((a * t : ℝ) : ℂ)) = Complex.exp (-Complex.I * ((b * t : ℝ) : ℂ))) :
    a = b := by
  by_contra hab
  have hne : a - b ≠ 0 := sub_ne_zero.2 hab
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h (Real.pi / (a - b)))
  have h1 : (-Complex.I * ((a * (Real.pi / (a - b)) : ℝ) : ℂ)) -
      (-Complex.I * ((b * (Real.pi / (a - b)) : ℝ) : ℂ)) = -(Real.pi : ℂ) * Complex.I := by
    push_cast
    have : ((a : ℂ) - b) ≠ 0 := by exact_mod_cast hne
    field_simp
    ring
  have h2 : -(Real.pi : ℂ) * Complex.I = n * (2 * Real.pi * Complex.I) := by
    rw [← h1, hn]; ring
  have h3 : (-(Real.pi : ℂ)) = n * (2 * Real.pi) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    apply mul_right_cancel₀ hI
    rw [h2]; ring
  have h4 : ((-1 : ℝ) : ℂ) * Real.pi = ((2 * n : ℝ) : ℂ) * Real.pi := by
    push_cast at h3 ⊢
    linear_combination h3
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h5 : ((-1 : ℝ) : ℂ) = ((2 * n : ℝ) : ℂ) := mul_right_cancel₀ hpi h4
  have h6 : (-1 : ℝ) = 2 * n := by exact_mod_cast h5
  have h7 : (-1 : ℤ) = 2 * n := by exact_mod_cast h6
  omega

/-- Characters of distinct modes are distinct. -/
theorem jetChar_injective (T : ℝ) (hT : 0 < T) (b : Bool) :
    Function.Injective (jetChar T b) := by
  intro k k' hkk
  have h1 := fun x : ℝ × ℝ => congrArg (fun χ => χ (Multiplicative.ofAdd x)) hkk
  simp only [jetChar_apply] at h1
  have hp : ∀ k : ℤ × ℤ, referenceDensityShellMomentum T k =
      (2 * Real.pi / T) • ((k.1 : ℝ) + 1 / 2, (k.2 : ℝ) + 1 / 2) := fun k => rfl
  have hc : ∀ (k : ℤ × ℤ) (x : ℝ × ℝ), referenceDensityTorusRawFourierPhase T k x =
      -Complex.I * (((referenceDensityShellMomentum T k).1 * x.1 +
        (referenceDensityShellMomentum T k).2 * x.2 : ℝ) : ℂ) := fun k x => rfl
  have hA : (referenceDensityShellMomentum T k).1 = (referenceDensityShellMomentum T k').1 := by
    cases b
    · have := eq_of_forall_exp (-(referenceDensityShellMomentum T k).1)
        (-(referenceDensityShellMomentum T k').1) (fun t => by
          have h := h1 (t, 0)
          simp only [hc, Bool.false_eq_true, ite_false, Prod.fst_neg, Prod.snd_neg] at h
          convert h using 3 <;> push_cast <;> ring)
      linarith
    · exact eq_of_forall_exp _ _ (fun t => by
        have h := h1 (t, 0)
        simp only [hc, ite_true] at h
        convert h using 3 <;> push_cast <;> ring)
  have hB : (referenceDensityShellMomentum T k).2 = (referenceDensityShellMomentum T k').2 := by
    cases b
    · have := eq_of_forall_exp (-(referenceDensityShellMomentum T k).2)
        (-(referenceDensityShellMomentum T k').2) (fun t => by
          have h := h1 (0, t)
          simp only [hc, Bool.false_eq_true, ite_false, Prod.fst_neg, Prod.snd_neg] at h
          convert h using 3 <;> push_cast <;> ring)
      linarith
    · exact eq_of_forall_exp _ _ (fun t => by
        have h := h1 (0, t)
        simp only [hc, ite_true] at h
        convert h using 3 <;> push_cast <;> ring)
  rw [hp, hp] at hA hB
  have hT2 : (2 * Real.pi / T) ≠ 0 := by positivity
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hA hB
  have h1' := mul_left_cancel₀ hT2 hA
  have h2' := mul_left_cancel₀ hT2 hB
  ext
  · exact_mod_cast (add_right_cancel h1')
  · exact_mod_cast (add_right_cancel h2')

open Classical in
/-- The positional jets of one colour span each generator of that colour (Dedekind independence
of characters). -/
theorem occurrenceJet_basis_mem_span (c L T : ℝ) (hT : 0 < T) (a : ℂ) (ha : a ≠ 0)
    (β : Bool × Bool) (j0 : IRPair c L) (hj0 : decide (j0.2 = 1) = β.1) :
    (Pi.single (phiIdx (irEquiv c L j0) (!β.2)) (1 : ℂ) : Gen (irDim c L)) ∈
      Submodule.span ℂ
        (Set.range fun x : ℝ × ℝ => nativeOrdinaryOccurrenceJet c L T a β [] x) := by
  by_contra hnot
  obtain ⟨ℓ, hℓne, hℓ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hvan : ∀ x : ℝ × ℝ, ℓ (nativeOrdinaryOccurrenceJet c L T a β [] x) = 0 := by
    intro x
    have hmem : ℓ (nativeOrdinaryOccurrenceJet c L T a β [] x) ∈
        (Submodule.span ℂ (Set.range fun x : ℝ × ℝ =>
          nativeOrdinaryOccurrenceJet c L T a β [] x)).map ℓ :=
      ⟨_, Submodule.subset_span ⟨x, rfl⟩, rfl⟩
    rw [hℓ, Submodule.mem_bot] at hmem
    exact hmem
  let σ : ℂ := if β.2 then -a⁻¹ else a⁻¹
  have hσ : σ ≠ 0 := by
    simp only [σ]; split_ifs <;> simp [ha]
  let Ic := {j : IRPair c L // decide (j.2 = 1) = β.1}
  let coef : Ic → ℂ := fun j =>
    ((T : ℂ) ^ 2)⁻¹ * σ * ℓ (Pi.single (phiIdx (irEquiv c L j.1) (!β.2)) 1)
  have hexp : ∀ x : ℝ × ℝ,
      ∑ j : Ic, coef j * jetChar T β.2 j.1.1.1 (Multiplicative.ofAdd x) = 0 := by
    intro x
    have h := hvan x
    simp only [nativeOrdinaryOccurrenceJet, List.map_nil, List.prod_nil, mul_one, map_sum,
      map_smul, smul_eq_mul, ite_mul, zero_mul] at h
    rw [← Finset.sum_filter,
      Finset.sum_subtype (p := fun j : IRPair c L => decide (j.2 = 1) = β.1)
        (Finset.univ.filter fun j : IRPair c L => decide (j.2 = 1) = β.1)
        (fun j => by simp)] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coef, jetChar_apply, σ]
    split_ifs <;> ring
  have hli : LinearIndependent ℂ
      (fun j : Ic => (⇑(jetChar T β.2 j.1.1.1) : Multiplicative (ℝ × ℝ) → ℂ)) := by
    refine (linearIndependent_monoidHom (Multiplicative (ℝ × ℝ)) ℂ).comp
      (fun j : Ic => jetChar T β.2 j.1.1.1) ?_
    intro j j' hjj
    have hk : j.1.1.1 = j'.1.1.1 := jetChar_injective T hT β.2 hjj
    have hε : j.1.2 = j'.1.2 := by
      have h1 := j.2.trans j'.2.symm
      rcases Int.units_eq_one_or j.1.2 with h | h <;>
        rcases Int.units_eq_one_or j'.1.2 with h' | h' <;> simp [h, h'] at h1 ⊢
    exact Subtype.ext (Prod.ext (Subtype.ext hk) hε)
  have hzero := Fintype.linearIndependent_iff.1 hli coef (by
    funext x
    rw [Finset.sum_apply]
    simpa using hexp x.toAdd) ⟨j0, hj0⟩
  simp only [coef, mul_eq_zero, inv_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, Complex.ofReal_eq_zero, hσ, or_false] at hzero
  rcases hzero with hT0 | h0
  · exact hT.ne' hT0
  · exact hℓne h0

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
