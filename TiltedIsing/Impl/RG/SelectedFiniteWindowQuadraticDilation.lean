-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrderedDilation
public import TiltedIsing.Impl.RG.SelectedFiniteWindowWrappedDilation
import TiltedIsing.Impl.Reference.NativeUVInputC3TopAnchorMass
import TiltedIsing.Impl.RG.ReferenceUVTorusFamilyReanchor
import all TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure

/-! # Dilation of the projected finite-window quadratic coefficient -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference

/-- In canonical units the signed, projected quadratic window coefficient
is the corresponding canonical pinned coefficient with its explicit scalar. -/
theorem finiteWindow_quadraticTorus_map_smul (w : Window) (r : ℕ) (hr : 0 < r)
    (β : Fin 2 → Bool × Bool) (a : Slots 2 0)
    (k : ℤ) (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (hL : 1 ≤ w.L) (hSide : 1 ≤ (packet7InitialRadius w.D / 2) * w.L)
    (hN : (w.M : ℤ) = (M : ℤ) + k + 1)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius w.D / 2)
    (htop : ∀ n, (packet7C3Parameters w.D).uvCutoff w.L (w.M : ℤ) n =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D / 2) * w.L) top M n) :
    let s := packet7InitialRadius w.D / 2
    let T := s * w.L
    let hs := Packet7R1.packet7InitialRadius_half_pos w.D
    letI : Fact (0 < T) := ⟨mul_pos hs w.pos⟩
    let c : ℝ := -(s / (packet7C3Parameters w.D).sqrtDisc)
    let J := (s ^ 2) ^ r * (s⁻¹ ^ 2) ^ (2*r-1)
    (lift w r Fin.elim0 β a).torus.map (fun x => s • x) =
      (c ^ ((4*r-2)/2) * J) • nativeUVC3TopCoefficient T s (mul_pos hs w.pos) hs
        top 0 M r Fin.elim0 β a := by
  classical
  intro s T hs c J
  let hT : Fact (0 < T) := ⟨mul_pos hs w.pos⟩
  let : Fact (0 < w.L) := ⟨w.pos⟩
  let : Nonempty (Fin (r+0)) := ⟨⟨0, hr⟩⟩
  let v := nativeUVTorusPotential T s (mul_pos hs w.pos) hs
  let d : ℝ := c ^ ((4*r-2)/2) * J
  let W (η : Fin 0 → Bool) (γ : Fin 2 → Bool × Bool) (b : Slots 2 0) :=
    referenceUV_wrappedCoefficientReanchor w.L b (ordered w r η γ b)
  let K := nativeUVC3TopOrderedCoefficient (r := r) (f := 2) (m := 0) T (mul_pos hs w.pos) v top 0 M
  let W' (η : Fin 0 → Bool) (γ : Fin 2 → Bool × Bool) (b : Slots 2 0) :=
    referenceUV_wrappedCoefficientReanchor T b (K η γ b)
  let e (x : Pos 2 0) := s • x
  have he : Measurable e := measurable_const_smul _
  have hW (η : Fin 0 → Bool) (γ : Fin 2 → Bool × Bool) (b : Slots 2 0) :
      (W η γ b).map e = d • W' η γ b := by
    have hη : η = Fin.elim0 := Subsingleton.elim _ _
    subst η
    unfold W W'
    rw [finiteWindow_wrappedCoefficient_map_smul w.L s hs,
      finiteWindow_orderedQuadratic_map_smul w r γ b k top M hM hL hSide hN hk htop,
      vreal_smul_eq, referenceUV_wrappedCoefficientReanchor_smul, ← vreal_smul_eq]
  have hSym :
      (referenceUV_symmetrizeCoefficient W Fin.elim0 β a).map e =
        d • referenceUV_symmetrizeCoefficient W' Fin.elim0 β a := by
    unfold referenceUV_symmetrizeCoefficient
    simp only [VectorMeasure.map_smul, vmap_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun t _ => ?_
    have hp : Measurable (fun x : Pos 2 0 => x ∘ p.sumCongr t) :=
      Measurable.of_eval fun i => measurable_pi_apply (p.sumCongr t i)
    rw [vmap_map _ hp he,
      show e ∘ (fun x : Pos 2 0 => x ∘ p.sumCongr t) =
        (fun x : Pos 2 0 => x ∘ p.sumCongr t) ∘ e from rfl,
      ← vmap_map _ he hp, hW, VectorMeasure.map_smul]
    simp only [smul_comm d]
  obtain ⟨A, B, D, _, _, _, hv⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hvc : Continuous v := (hv T hT.out hSide).continuous
  have hwrap :
      referenceUV_symmetrizeCoefficient W' Fin.elim0 β a =
        referenceUV_wrappedCoefficientReanchor T a
          (nativeUVC3TopCoefficient T s (mul_pos hs w.pos) hs top 0 M r Fin.elim0 β a) := by
    unfold nativeUVC3TopCoefficient referenceUV_symmetrizeCoefficient
    simp only [referenceUV_wrappedCoefficientReanchor_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [W', K, v, Nat.cast_zero, VectorMeasure.map_smul,
      referenceUV_wrappedMeasure_map_permutations]
  change (referenceUV_symmetrizeCoefficient W Fin.elim0 β a).map e = _
  rw [hSym, hwrap, ← nativeUVC3TopCoefficient_wrapReanchor T s _ hs top 0 M hvc
    (show Even 2 from ⟨1, rfl⟩) Fin.elim0 β a a]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
