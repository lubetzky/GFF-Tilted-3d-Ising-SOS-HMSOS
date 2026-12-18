-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryDepthOneWords
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedSeries
import all TiltedIsing.Impl.Reference.SelectedCenteredConnected
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import Mathlib.Tactic

/-! # Field support of the prepared first successor and its signed words -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem coord_phiEmbed_eq_zero_of_not_all_phi {m : ℕ}
    (Y : Grassmann.Algebra m) (u : Finset (Fin (4*m)))
    (hu : ¬ ∀ l ∈ u, InPhiBlock l) : (basis m).coord u (phiEmbed Y) = 0 := by
  rw [← (monomialBasis m).sum_repr Y, map_sum, map_sum]
  refine Finset.sum_eq_zero fun S _ => ?_
  have hne : S.map (phiEmb m) ≠ u := by
    intro h
    apply hu
    rw [← h]
    intro l hl
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hl
    exact k.isLt
  simp [phiEmbed_monomialBasis, Ne.symm hne]

private theorem coord_nativeCenteredPairedWord_eq_zero_of_not_all_phi
    {f : ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (β : Fin f → Bool × Bool)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (u : Finset (Fin (4*irDim c L))) (hu : ¬ ∀ l ∈ u, InPhiBlock l) :
    (basis _).coord u (nativeCenteredPairedWord c L T a β U) = 0 := by
  rw [nativeCenteredPairedWord_coord]
  split_ifs with hf
  · subst f
    simp only [cast_eq, packet7C3WardRetainedTest, Fin.prod_univ_zero, one_mul]
    have hzero (y : (Fin u.card ⊕ Fin 0) → ℝ × ℝ) :
        (basis _).coord u (ExteriorAlgebra.ιMulti ℂ u.card
          (fun l => packet7C3RetainedPositionProbe c L T a (β l) (y (.inl l)))) = 0 := by
      let v l := packet7C3RetainedPositionProbe c L T a (β l) (y (.inl l))
      have hfun : (⇑phiEmbedGen ∘ fun l => phiGen (v l)) = v :=
        funext fun l => nativeCentered_phiEmbedGen_retainedProbe c L T a (β l) (y (.inl l))
      have he : phiEmbed (ExteriorAlgebra.ιMulti ℂ u.card (fun l => phiGen (v l))) =
          ExteriorAlgebra.ιMulti ℂ u.card v := by
        rw [phiEmbed, ExteriorAlgebra.map_apply_ιMulti, hfun]
      rw [← he]
      exact coord_phiEmbed_eq_zero_of_not_all_phi _ u hu
    simp only [hzero, VectorMeasure.integral_zero]
  · rfl

private theorem coord_nativeCenteredPositionInput_one_eq_zero_of_not_all_phi
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L)))
    (hu : ¬ ∀ l ∈ u, InPhiBlock l) :
    (basis _).coord u (nativeCenteredPositionInput D g L 1) = 0 := by
  classical
  let c := packet7InitialRadius D
  let Q := packet7C3Parameters D
  let F : Alg (irDim c L) →ₐ[ℂ] Alg (irDim c L) :=
    torus fun l => if InPhiBlock l then 1 else 0
  have hprod : ∏ l ∈ u, (if InPhiBlock l then (1 : ℂ) else 0) = 0 := by
    push Not at hu
    obtain ⟨l, hl, h⟩ := hu
    exact Finset.prod_eq_zero hl (ite_eq_right h)
  have hcoord (Y : Alg (irDim c L)) : (basis _).coord u (F Y) = 0 := by
    simp only [F, Module.Basis.coord_apply, repr_torus, hprod, zero_mul]
  apply Eq.trans _ (hcoord (nativeCenteredPositionInput D g L 1))
  congr 1
  symm
  have hf (Y : Grassmann.Algebra (irDim c L)) : F (phiEmbed Y) = phiEmbed Y := by
    rw [← (monomialBasis _).sum_repr Y, map_sum, map_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [map_smul, phiEmbed_monomialBasis, F, torus_basis]
    rw [Finset.prod_eq_one, one_smul]
    intro l hl
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hl
    exact ite_eq_left k.isLt
  let Y := partialWick (nativeReceivingCovariance D g L 0) (nativeReceivingWeight D g L 0)
  have hW : F Y = Y := by
    dsimp only [Y]
    rw [partialWick_eq_external]
    exact hf _
  have hlog (Z : Alg (irDim c L)) (hZ : F Z = Z) : F (logNormalized Z) = logNormalized Z := by
    simp only [logNormalized, map_sum, map_smul, map_pow, map_sub, map_one, hZ]
  have hV : F (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g 1 L) =
      gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g 1 L := by
    exact hlog Y hW
  have hK : F (nativeCenteredKinetic Q c L 1 (nativeStepRatio D g 1)) =
      nativeCenteredKinetic Q c L 1 (nativeStepRatio D g 1) := by
    have hm (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) : F (phiMode c L p n w) = phiMode c L p n w := by
      unfold phiMode
      split_ifs
      · have hp (a : Fin (irDim c L)) : InPhiBlock (phiIdx a p) := by
          have ha := a.isLt
          cases p <;> simp only [InPhiBlock,phiIdx,Bool.false_eq_true,ite_false,ite_true] <;> omega
        simp only [F, phi, torus_gen, hp, ite_true, one_smul]
      · exact map_zero F
    simp only [nativeCenteredKinetic, map_sum, map_smul, map_mul, hm]
  let z := nativeStepRatio D g 1
  let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g 1 L
  let K := nativeCenteredKinetic Q c L 1 z
  change F (rescaleEven (1+z)⁻¹ (V-K)) = rescaleEven (1+z)⁻¹ (V-K)
  have hRes (a : ℂ) (B : Alg (irDim c L)) : F (rescaleEven a B) = rescaleEven a (F B) :=
    torus_rescale _ _ _
  rw [hRes,map_sub,show F V = V from hV,show F K = K from hK]

private theorem coord_nativeCenteredPositionInput_one_eq_zero_of_not_positive_even
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)
    (hVac : nativeReceivingVacuum D g L 0 ≠ 0)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L)))
    (hu : ¬ (u.Nonempty ∧ Even u.card)) :
    (basis _).coord u (nativeCenteredPositionInput D g L 1) = 0 := by
  by_cases he : Even u.card
  · have hu₀ : u = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun h => hu ⟨h,he⟩)
    rw [hu₀]
    change scalarPart (nativeCenteredPositionInput D g L 1) = 0
    have hv : scalarPart (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian g 1 L) = 0 := scalarPart_logNormalized hVac
    simp only [nativeCenteredPositionInput, scalarPart_rescaleEven, map_sub, hv,
      nativeCenteredKinetic, map_smul, map_sum, scalarPart_mul, scalarPart_phiMode, zero_mul,
      smul_zero, Finset.sum_const_zero, sub_zero]
  · exact coord_eq_zero_of_parity_of_odd (Nat.not_even_iff_odd.mp he)
      (nativeCenteredPositionInput_even D g L 1)

end TiltedIsing.Impl.Reference.Packet7R1
