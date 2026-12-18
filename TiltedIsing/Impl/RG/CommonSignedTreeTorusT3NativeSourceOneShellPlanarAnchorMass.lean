-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPlanarColorMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellChildShift

/-! # Absolute anchor mass of the selected sourced child -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- Phases have unit modulus and the selection merely reorders the complete
word. Its absolute mass in anchor coordinates is the planar colour slice
times the incoming factorial. -/
theorem JetKernelOneStepColorDatum.liftedSourcedInput_anchor_hasSum_of_norm
    {r m : ℕ} (d : JetKernelOneStepColorDatum r) (i : Fin r)
    (e : Fin m → ℤ × ℤ) (K : PlanarSourcedJetRows)
    (χ : JetLeg → AddChar (ℤ × ℤ) ℂ) (hχ : ∀ a y, ‖χ a y‖ = 1)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : planarSourcedJetRowNorm e K 2 κ ρ s < ⊤)
    (heven : Even (d.degree i + 2)) (pin : Fin (d.family.words i).length) :
    HasSum (fun p : {y : Fin (d.family.words i).length → JetLeg × (ℤ × ℤ) //
      (y pin).2 = 0} × (ℤ × ℤ) =>
      (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * planarTupleDiameter
        (Sum.elim e (fun j => (p.1.val j).2 + p.2)))) *
      ‖d.liftedSourcedInput K χ ρ s i (fun j => (p.1.val j).1)
        (fun j => (p.1.val j).2 + p.2)‖)
      ((d.degree i + 2).factorial *
        (∑' a, ∑' x, ENNReal.ofReal (planarSourcedJetColorTerm e K κ ρ s (d.color i) a x)).toReal) := by
  let c := finCongr (d.length i)
  let E := (sourcedUnpinEquiv (L := JetLeg) (X := ℤ × ℤ) pin).symm.trans
    (Equiv.piCongrLeft (fun _ => JetLeg × (ℤ × ℤ)) c)
  have hmass := (planarSourcedJetColorTerm_hasSum e K κ ρ s hρ.le hs.le hK (d.color i)).mul_left
    ((d.degree i + 2).factorial : ℝ)
  refine (E.hasSum_iff.mpr hmass).congr_fun (fun p => ?_)
  let α (j : Fin (d.family.words i).length) := (p.1.val j).1
  let x (j : Fin (d.family.words i).length) := (p.1.val j).2 + p.2
  let a := α ∘ c.symm
  let y := x ∘ c.symm
  have hdiam : planarTupleDiameter (Sum.elim e x) = planarTupleDiameter (Sum.elim e y) := by
    rw [planarTupleDiameter_sum_elim_eq_diam, planarTupleDiameter_sum_elim_eq_diam]
    have hr : Set.range (fun j => rgIntegerDisplacement (y j)) =
        Set.range (fun j => rgIntegerDisplacement (x j)) :=
      c.symm.surjective.range_comp (fun j => rgIntegerDisplacement (x j))
    rw [hr]
  symm
  change ((d.degree i + 2).factorial : ℝ) * planarSourcedJetColorTerm e K κ ρ s (d.color i) a y =
    (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * planarTupleDiameter (Sum.elim e x))) *
      ‖d.liftedSourcedInput K χ ρ s i α x‖
  unfold planarSourcedJetColorTerm JetKernelOneStepColorDatum.liftedSourcedInput
  change _ = _ * ‖if jetKernelOneStepWordColorMask (d.color i) a then _ else 0‖
  by_cases hb : jetKernelOneStepWordColorMask (d.color i) a
  · simp only [if_pos hb, hdiam, norm_mul, norm_prod, hχ, Finset.prod_const_one, one_mul]
    have hprod : (∏ j, ‖(s : ℂ) ^ (a j).2.order‖) = s ^ jetWordOrder a := by
      simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      rw [jetWordOrder, Finset.prod_pow_eq_pow_sum]
    change _ = (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * planarTupleDiameter (Sum.elim e y))) *
      ((‖((ρ ^ (d.degree i + 2) * (Real.sqrt s) ^ (d.degree i + 2) : ℝ) : ℂ)‖ *
        ∏ j, ‖(s : ℂ) ^ (a j).2.order‖) * ‖K (d.degree i) a y‖)
    rw [hprod]
    have hpow := jetKernelOneStep_input_engineering _ heven ρ s hρ hs
    have hn : ((d.degree i + 2 : ℕ) : ℝ) = (d.degree i : ℝ) + 2 := by push_cast; rfl
    rw [hn] at hpow
    rw [← hpow]
    have hf : ((d.degree i + 2).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hf]
    <;> ring
  · simp [hb]

end TiltedIsing.Impl.RG
